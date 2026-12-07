//! WASAPI loopback capture and spectrum analysis.
//!
//! The capture thread opens the default render device in loopback mode, which
//! gives us exactly what is playing through the speakers without any virtual
//! cable. Samples are mixed to mono, run through an FFT and folded into
//! logarithmically spaced bands.

use std::collections::HashSet;
use std::mem::size_of;
use std::sync::atomic::{AtomicU32, AtomicU8, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use rustfft::num_complex::Complex;
use rustfft::{Fft, FftPlanner};
use windows::core::{Interface, Ref, GUID, HRESULT, HSTRING, PCWSTR};
use windows::Win32::Foundation::{CloseHandle, HANDLE, WAIT_OBJECT_0, WAIT_TIMEOUT};
use windows::Win32::Media::Audio::Endpoints::IAudioMeterInformation;
use windows::Win32::Media::Audio::{
    eConsole, eRender, ActivateAudioInterfaceAsync, IActivateAudioInterfaceAsyncOperation,
    IActivateAudioInterfaceCompletionHandler, IActivateAudioInterfaceCompletionHandler_Impl,
    IAudioCaptureClient, IAudioClient, IAudioSessionControl2, IAudioSessionManager2, IMMDevice,
    IMMDeviceEnumerator, MMDeviceEnumerator, AUDCLNT_BUFFERFLAGS_SILENT, AUDCLNT_SHAREMODE_SHARED,
    AUDCLNT_STREAMFLAGS_EVENTCALLBACK, AUDCLNT_STREAMFLAGS_LOOPBACK, AUDIOCLIENT_ACTIVATION_PARAMS,
    AUDIOCLIENT_ACTIVATION_PARAMS_0, AUDIOCLIENT_ACTIVATION_TYPE_PROCESS_LOOPBACK,
    AUDIOCLIENT_PROCESS_LOOPBACK_PARAMS, DEVICE_STATE_ACTIVE,
    PROCESS_LOOPBACK_MODE_INCLUDE_TARGET_PROCESS_TREE, VIRTUAL_AUDIO_DEVICE_PROCESS_LOOPBACK,
    WAVEFORMATEX, WAVEFORMATEXTENSIBLE,
};
use windows::Win32::System::Com::StructuredStorage::PROPVARIANT;
use windows::Win32::System::Com::{
    CoCreateInstance, CoInitializeEx, CoTaskMemFree, CLSCTX_ALL, COINIT_MULTITHREADED,
};
use windows::Win32::System::Diagnostics::ToolHelp::{
    CreateToolhelp32Snapshot, Process32FirstW, Process32NextW, PROCESSENTRY32W, TH32CS_SNAPPROCESS,
};
use windows::Win32::System::Registry::{RegGetValueW, HKEY_LOCAL_MACHINE, RRF_RT_REG_SZ};
use windows::Win32::System::Threading::{
    CreateEventW, OpenProcess, QueryFullProcessImageNameW, SetEvent, WaitForSingleObject,
    PROCESS_NAME_WIN32, PROCESS_QUERY_LIMITED_INFORMATION,
};
use windows::Win32::UI::WindowsAndMessaging::{
    EnumWindows, GetWindowTextLengthW, GetWindowThreadProcessId, IsWindowVisible,
};

/// Number of frequency bands handed to the renderer.
pub const BANDS: usize = 96;
/// Samples of the raw waveform handed to the renderer.
pub const WAVEFORM_SAMPLES: usize = 1024;

const FFT_SIZE: usize = 2048;
const HOP: usize = 1024;
const MIN_HZ: f32 = 40.0;
const MAX_HZ: f32 = 16_000.0;

// Format tags, spelled out so we do not depend on the shape of the bindings.
const WAVE_FORMAT_IEEE_FLOAT: u16 = 3;
const WAVE_FORMAT_EXTENSIBLE: u16 = 0xFFFE;

const SUBTYPE_IEEE_FLOAT: GUID = GUID::from_u128(0x0000_0003_0000_0010_8000_00aa_0038_9b71);

pub const STATUS_STARTING: u8 = 0;
pub const STATUS_RUNNING: u8 = 1;
pub const STATUS_RETRYING: u8 = 2;

#[derive(Clone, Debug)]
pub struct AppSource {
    pub exe: String,
    pub pid: Option<u32>,
}

#[derive(Clone)]
struct Selection {
    device: Option<String>,
    app: Option<AppSource>,
    generation: u64,
}

impl Default for Selection {
    fn default() -> Self {
        Self {
            device: None,
            app: None,
            generation: 0,
        }
    }
}

pub struct Spectrum {
    bands: Mutex<Vec<f32>>,
    waveform: Mutex<Vec<f32>>,
    status: AtomicU8,
    sample_rate: AtomicU32,
    selection: Mutex<Selection>,
}

impl Spectrum {
    fn new(device: Option<String>, app: Option<AppSource>) -> Self {
        Self {
            bands: Mutex::new(vec![0.0; BANDS]),
            waveform: Mutex::new(vec![0.0; WAVEFORM_SAMPLES]),
            status: AtomicU8::new(STATUS_STARTING),
            sample_rate: AtomicU32::new(0),
            selection: Mutex::new(Selection {
                device,
                app,
                generation: 0,
            }),
        }
    }

    pub fn bands(&self) -> Vec<f32> {
        match self.bands.lock() {
            Ok(guard) => guard.clone(),
            Err(poisoned) => poisoned.into_inner().clone(),
        }
    }

    pub fn waveform(&self) -> Vec<f32> {
        match self.waveform.lock() {
            Ok(guard) => guard.clone(),
            Err(poisoned) => poisoned.into_inner().clone(),
        }
    }

    pub fn status(&self) -> u8 {
        self.status.load(Ordering::Relaxed)
    }

    pub fn sample_rate(&self) -> u32 {
        self.sample_rate.load(Ordering::Relaxed)
    }

    /// Switches the desktop output device. The running capture session notices
    /// the generation change and reconnects.
    pub fn set_device(&self, device: Option<String>) {
        let mut guard = match self.selection.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        guard.device = device;
        guard.generation = guard.generation.wrapping_add(1);
    }

    /// Switches between the desktop mix and a single application.
    pub fn set_app(&self, app: Option<AppSource>) {
        let mut guard = match self.selection.lock() {
            Ok(guard) => guard,
            Err(poisoned) => poisoned.into_inner(),
        };
        guard.app = app;
        guard.generation = guard.generation.wrapping_add(1);
    }

    fn selection(&self) -> Selection {
        match self.selection.lock() {
            Ok(guard) => guard.clone(),
            Err(poisoned) => poisoned.into_inner().clone(),
        }
    }

    fn publish(&self, bands: &[f32], sample_rate: u32, waveform: &[f32]) {
        if let Ok(mut guard) = self.bands.lock() {
            let count = guard.len().min(bands.len());
            guard[..count].copy_from_slice(&bands[..count]);
        }
        if let Ok(mut guard) = self.waveform.lock() {
            let count = guard.len().min(waveform.len());
            guard[..count].copy_from_slice(&waveform[..count]);
        }
        self.sample_rate.store(sample_rate, Ordering::Relaxed);
    }

    fn set_status(&self, status: u8) {
        self.status.store(status, Ordering::Relaxed);
    }
}

/// Starts the capture/analysis thread. The thread keeps retrying if the audio
/// device goes away (headphones unplugged, output changed, ...).
pub fn spawn(device: Option<String>, app: Option<AppSource>) -> Arc<Spectrum> {
    let spectrum = Arc::new(Spectrum::new(device, app));
    let shared = Arc::clone(&spectrum);

    std::thread::Builder::new()
        .name("wasapi-loopback".to_string())
        .spawn(move || {
            unsafe {
                let _ = CoInitializeEx(None, COINIT_MULTITHREADED);
            }
            loop {
                match unsafe { capture_session(&shared) } {
                    // A clean return means the user picked another source.
                    Ok(()) => shared.set_status(STATUS_STARTING),
                    Err(error) => {
                        shared.set_status(STATUS_RETRYING);
                        crate::log(&format!("audio: {error:#}"));
                        std::thread::sleep(Duration::from_secs(2));
                    }
                }
            }
        })
        .expect("failed to spawn audio thread");

    spectrum
}

unsafe fn select_device(enumerator: &IMMDeviceEnumerator, id: Option<&str>) -> Result<IMMDevice> {
    if let Some(id) = id {
        let id = HSTRING::from(id);
        match enumerator.GetDevice(PCWSTR(id.as_ptr())) {
            Ok(device) => return Ok(device),
            Err(error) => crate::log(&format!(
                "audio: selected output is unavailable ({error:?}); using the default device"
            )),
        }
    }
    enumerator
        .GetDefaultAudioEndpoint(eRender, eConsole)
        .context("no default audio output device")
}

unsafe fn capture_session(shared: &Spectrum) -> Result<()> {
    let selection = shared.selection();
    let enumerator: IMMDeviceEnumerator = CoCreateInstance(&MMDeviceEnumerator, None, CLSCTX_ALL)
        .context("no audio device enumerator")?;
    let device = select_device(&enumerator, selection.device.as_deref())?;

    let (client, buffer_duration, app_mode) = match &selection.app {
        Some(app) => {
            let pid = app.pid.or_else(|| resolve_app_pid(&app.exe));
            match pid {
                Some(pid) => match activate_process_loopback(pid) {
                    Ok(client) => {
                        crate::log(&format!("audio: capturing app {} (pid {pid})", app.exe));
                        (client, 200_000, true)
                    }
                    Err(error) => {
                        crate::log(&format!(
                            "audio: app capture failed ({error:#}); falling back to the desktop"
                        ));
                        (
                            device
                                .Activate(CLSCTX_ALL, None)
                                .context("could not open the audio device")?,
                            0,
                            false,
                        )
                    }
                },
                None => {
                    crate::log(&format!(
                        "audio: app {} is not running; falling back to the desktop",
                        app.exe
                    ));
                    (
                        device
                            .Activate(CLSCTX_ALL, None)
                            .context("could not open the audio device")?,
                        0,
                        false,
                    )
                }
            }
        }
        None => {
            match &selection.device {
                Some(id) => crate::log(&format!("audio: opening selected device {id}")),
                None => crate::log("audio: opening the default output device"),
            }
            (
                device
                    .Activate(CLSCTX_ALL, None)
                    .context("could not open the audio device")?,
                0,
                false,
            )
        }
    };

    // Loopback can silently stop delivering packets, for example after the
    // audio engine idles. The endpoint meter lets us notice the endpoint is
    // still playing and reopen the stream instead of staying blank forever.
    let watchdog = if app_mode {
        None
    } else {
        device
            .Activate::<IAudioMeterInformation>(CLSCTX_ALL, None)
            .ok()
    };
    let mut last_audible = Instant::now();
    let mut stall_checks = 0u8;

    // The process-loopback virtual device does not implement GetMixFormat, so
    // use the documented 48 kHz stereo float format. Desktop loopback uses the
    // device's real mix format.
    let mut fixed_format = WAVEFORMATEX {
        wFormatTag: WAVE_FORMAT_IEEE_FLOAT,
        nChannels: 2,
        nSamplesPerSec: 48_000,
        nAvgBytesPerSec: 48_000 * 2 * 4,
        nBlockAlign: 2 * 4,
        wBitsPerSample: 32,
        cbSize: 0,
    };
    let format_ptr = if app_mode {
        &mut fixed_format as *mut WAVEFORMATEX
    } else {
        client.GetMixFormat().context("could not read mix format")?
    };
    if format_ptr.is_null() {
        anyhow::bail!("audio device returned an empty mix format");
    }

    let (channels, sample_rate, is_float, bits) = {
        let format = &*format_ptr;
        let mut is_float = format.wFormatTag == WAVE_FORMAT_IEEE_FLOAT;
        if format.wFormatTag == WAVE_FORMAT_EXTENSIBLE {
            let ext = format_ptr as *const WAVEFORMATEXTENSIBLE;
            let subformat = std::ptr::read_unaligned(std::ptr::addr_of!((*ext).SubFormat));
            is_float = subformat == SUBTYPE_IEEE_FLOAT;
        }
        (
            format.nChannels as usize,
            format.nSamplesPerSec,
            is_float,
            format.wBitsPerSample,
        )
    };

    if channels == 0 || sample_rate == 0 {
        if !app_mode {
            CoTaskMemFree(Some(format_ptr as *const core::ffi::c_void));
        }
        anyhow::bail!("audio device reported an invalid mix format");
    }
    if !is_float && bits != 16 && bits != 32 {
        if !app_mode {
            CoTaskMemFree(Some(format_ptr as *const core::ffi::c_void));
        }
        anyhow::bail!("unsupported sample format ({bits}-bit, float={is_float})");
    }

    let flags = AUDCLNT_STREAMFLAGS_LOOPBACK | AUDCLNT_STREAMFLAGS_EVENTCALLBACK;
    let init = client.Initialize(
        AUDCLNT_SHAREMODE_SHARED,
        flags,
        buffer_duration,
        0,
        format_ptr,
        None,
    );

    if !app_mode {
        CoTaskMemFree(Some(format_ptr as *const core::ffi::c_void));
    }
    init.context("could not start loopback capture")?;

    let event = CreateEventW(None, false, false, None).context("could not create audio event")?;
    client.SetEventHandle(event)?;

    let capture: IAudioCaptureClient = client.GetService()?;
    let mut analyser = Analyser::new(sample_rate)?;

    client.Start().context("could not start audio client")?;
    shared.set_status(STATUS_RUNNING);
    shared.sample_rate.store(sample_rate, Ordering::Relaxed);
    crate::log(&format!(
        "audio: capturing {sample_rate} Hz, {channels} ch, {}",
        if is_float { "float" } else { "pcm" }
    ));

    let mut mono: Vec<f32> = Vec::with_capacity(FFT_SIZE * 2);
    let mut bands = vec![0.0f32; BANDS];

    loop {
        // The tray may have picked a different output while we were running.
        if shared.selection().generation != selection.generation {
            return Ok(());
        }

        if last_audible.elapsed() >= Duration::from_secs(3)
            && watchdog
                .as_ref()
                .map_or(false, |meter| meter.GetPeakValue().unwrap_or(0.0) > 0.01)
        {
            stall_checks += 1;
            if stall_checks >= 2 {
                anyhow::bail!("audio capture stalled; restarting");
            }
        } else {
            stall_checks = 0;
        }

        // A timeout just means nothing has been played for a while; keep waiting.
        let wait = WaitForSingleObject(event, 500);
        if shared.selection().generation != selection.generation {
            return Ok(());
        }
        if wait == WAIT_TIMEOUT {
            continue;
        }
        if wait != WAIT_OBJECT_0 {
            anyhow::bail!("audio event wait failed");
        }

        loop {
            let mut data: *mut u8 = std::ptr::null_mut();
            let mut frames: u32 = 0;
            let mut flags: u32 = 0;
            capture
                .GetBuffer(&mut data, &mut frames, &mut flags, None, None)
                .context("could not read audio buffer")?;

            if frames == 0 {
                break;
            }

            let silent = data.is_null() || flags & AUDCLNT_BUFFERFLAGS_SILENT.0 as u32 != 0;
            if silent {
                mono.extend(std::iter::repeat(0.0).take(frames as usize));
            } else {
                last_audible = Instant::now();
                let count = frames as usize * channels;
                if is_float {
                    push_float_samples(&mut mono, data as *const f32, count, channels);
                } else if bits == 16 {
                    push_i16_samples(&mut mono, data as *const i16, count, channels);
                } else {
                    push_i32_samples(&mut mono, data as *const i32, count, channels);
                }
            }

            capture.ReleaseBuffer(frames)?;

            while mono.len() >= FFT_SIZE {
                let window = &mono[mono.len() - FFT_SIZE..];
                analyser.analyse(window, &mut bands);
                shared.publish(&bands, sample_rate, &window[FFT_SIZE - WAVEFORM_SAMPLES..]);
                mono.drain(..HOP);
            }
        }
    }
}

unsafe fn push_float_samples(mono: &mut Vec<f32>, data: *const f32, count: usize, channels: usize) {
    if data.is_null() || count == 0 || channels == 0 {
        return;
    }
    let samples = std::slice::from_raw_parts(data, count);
    for frame in samples.chunks_exact(channels) {
        let sum: f32 = frame.iter().copied().sum();
        mono.push(sum / channels as f32);
    }
}

unsafe fn push_i16_samples(mono: &mut Vec<f32>, data: *const i16, count: usize, channels: usize) {
    if data.is_null() || count == 0 || channels == 0 {
        return;
    }
    let samples = std::slice::from_raw_parts(data, count);
    for frame in samples.chunks_exact(channels) {
        let sum: f32 = frame.iter().map(|s| *s as f32 / 32768.0).sum();
        mono.push(sum / channels as f32);
    }
}

unsafe fn push_i32_samples(mono: &mut Vec<f32>, data: *const i32, count: usize, channels: usize) {
    if data.is_null() || count == 0 || channels == 0 {
        return;
    }
    let samples = std::slice::from_raw_parts(data, count);
    for frame in samples.chunks_exact(channels) {
        let sum: f32 = frame.iter().map(|s| *s as f32 / 2_147_483_648.0).sum();
        mono.push(sum / channels as f32);
    }
}

#[derive(Clone, Debug)]
pub struct DeviceInfo {
    pub id: String,
    pub name: String,
    pub is_default: bool,
}

/// Lists the active render endpoints. The UI thread must have COM initialized
/// (the app uses a single-threaded apartment there).
pub fn list_output_devices() -> Vec<DeviceInfo> {
    unsafe {
        let enumerator: IMMDeviceEnumerator =
            match CoCreateInstance(&MMDeviceEnumerator, None, CLSCTX_ALL) {
                Ok(enumerator) => enumerator,
                Err(error) => {
                    crate::log(&format!("audio: could not enumerate devices: {error:?}"));
                    return Vec::new();
                }
            };

        let default_id = enumerator
            .GetDefaultAudioEndpoint(eRender, eConsole)
            .ok()
            .and_then(|device| device_id(&device));

        let collection = match enumerator.EnumAudioEndpoints(eRender, DEVICE_STATE_ACTIVE) {
            Ok(collection) => collection,
            Err(error) => {
                crate::log(&format!("audio: could not list devices: {error:?}"));
                return Vec::new();
            }
        };

        let count = collection.GetCount().unwrap_or(0);
        let mut devices = Vec::with_capacity(count as usize);

        for index in 0..count {
            let Ok(device) = collection.Item(index) else {
                continue;
            };
            let Some(id) = device_id(&device) else {
                continue;
            };
            let name = friendly_name(&id).unwrap_or_else(|| format!("Audio device {}", index + 1));
            devices.push(DeviceInfo {
                is_default: default_id.as_deref() == Some(id.as_str()),
                id,
                name,
            });
        }

        devices
    }
}

unsafe fn device_id(device: &IMMDevice) -> Option<String> {
    let id = device.GetId().ok()?;
    let text = id.to_string().ok();
    CoTaskMemFree(Some(id.0 as *const core::ffi::c_void));
    text
}

fn friendly_name(id: &str) -> Option<String> {
    // Endpoint IDs look like "{0.0.0.00000000}.{guid}"; the MMDevices
    // registry key uses the trailing GUID.
    let guid = id.rsplit_once('{')?.1;
    let guid = format!("{{{guid}");
    if !guid.ends_with('}') {
        return None;
    }

    let subkey = format!(
        "SOFTWARE\\Microsoft\\Windows\\CurrentVersion\\MMDevices\\Audio\\Render\\{guid}\\Properties"
    );
    let subkey: Vec<u16> = subkey.encode_utf16().chain([0]).collect();
    let value: Vec<u16> = "{a45c254e-df1c-4efd-8020-67d146a850e0},2"
        .encode_utf16()
        .chain([0])
        .collect();

    let mut buffer = [0u16; 512];
    let mut size = (buffer.len() * std::mem::size_of::<u16>()) as u32;
    let status = unsafe {
        RegGetValueW(
            HKEY_LOCAL_MACHINE,
            PCWSTR(subkey.as_ptr()),
            PCWSTR(value.as_ptr()),
            RRF_RT_REG_SZ,
            None,
            Some(buffer.as_mut_ptr() as *mut core::ffi::c_void),
            Some(&mut size),
        )
    };
    if status.is_err() {
        return None;
    }

    let mut len = (size as usize / std::mem::size_of::<u16>()).min(buffer.len());
    while len > 0 && buffer[len - 1] == 0 {
        len -= 1;
    }
    let name = String::from_utf16_lossy(&buffer[..len]);
    if name.is_empty() {
        None
    } else {
        Some(name)
    }
}

#[repr(C)]
struct PropVariantBlob {
    vt: u16,
    reserved1: u16,
    reserved2: u16,
    reserved3: u16,
    cb_size: u32,
    p_blob_data: *const u8,
}

const VT_BLOB_VALUE: u16 = 65;

#[windows::core::implement(IActivateAudioInterfaceCompletionHandler)]
struct ActivationHandler {
    event: HANDLE,
}

impl IActivateAudioInterfaceCompletionHandler_Impl for ActivationHandler_Impl {
    fn ActivateCompleted(
        &self,
        _operation: Ref<IActivateAudioInterfaceAsyncOperation>,
    ) -> windows::core::Result<()> {
        unsafe {
            let _ = SetEvent(self.this.event);
        }
        Ok(())
    }
}

unsafe fn activate_process_loopback(pid: u32) -> Result<IAudioClient> {
    let event =
        CreateEventW(None, true, false, None).context("could not create activation event")?;
    let handler: IActivateAudioInterfaceCompletionHandler = ActivationHandler { event }.into();

    let params = AUDIOCLIENT_ACTIVATION_PARAMS {
        ActivationType: AUDIOCLIENT_ACTIVATION_TYPE_PROCESS_LOOPBACK,
        Anonymous: AUDIOCLIENT_ACTIVATION_PARAMS_0 {
            ProcessLoopbackParams: AUDIOCLIENT_PROCESS_LOOPBACK_PARAMS {
                TargetProcessId: pid,
                ProcessLoopbackMode: PROCESS_LOOPBACK_MODE_INCLUDE_TARGET_PROCESS_TREE,
            },
        },
    };
    let prop = PropVariantBlob {
        vt: VT_BLOB_VALUE,
        reserved1: 0,
        reserved2: 0,
        reserved3: 0,
        cb_size: size_of::<AUDIOCLIENT_ACTIVATION_PARAMS>() as u32,
        p_blob_data: &params as *const _ as *const u8,
    };

    // The activation is asynchronous; the handler only signals the event.
    // The result is fetched on this same thread so the COM objects stay in
    // one apartment.
    let operation = ActivateAudioInterfaceAsync(
        VIRTUAL_AUDIO_DEVICE_PROCESS_LOOPBACK,
        &IAudioClient::IID,
        Some(&prop as *const PropVariantBlob as *const PROPVARIANT),
        &handler,
    )
    .context("could not start app audio activation")?;

    let wait = WaitForSingleObject(event, 5000);
    if wait != WAIT_OBJECT_0 {
        anyhow::bail!("app audio activation timed out");
    }
    let _ = CloseHandle(event);

    let mut hr = HRESULT(0);
    let mut unknown: Option<windows::core::IUnknown> = None;
    operation
        .GetActivateResult(&mut hr, &mut unknown)
        .context("could not get the app audio client")?;
    if hr.is_err() {
        anyhow::bail!("app audio activation failed: {hr:?}");
    }
    let unknown = unknown.context("app audio activation returned no client")?;
    let client: IAudioClient = unknown.cast().context("unexpected app audio interface")?;
    Ok(client)
}

#[derive(Clone, Debug)]
pub struct AppInfo {
    pub exe: String,
    pub name: String,
    pub pid: u32,
}

/// Lists applications that currently own an audio session on any active
/// playback device.
pub fn list_app_sources() -> Vec<AppInfo> {
    unsafe {
        let enumerator: IMMDeviceEnumerator =
            match CoCreateInstance(&MMDeviceEnumerator, None, CLSCTX_ALL) {
                Ok(enumerator) => enumerator,
                Err(_) => return Vec::new(),
            };
        let devices = match enumerator.EnumAudioEndpoints(eRender, DEVICE_STATE_ACTIVE) {
            Ok(devices) => devices,
            Err(_) => return Vec::new(),
        };

        let mut seen = HashSet::new();
        let mut apps = Vec::new();
        let device_count = devices.GetCount().unwrap_or(0);

        for device_index in 0..device_count {
            let Ok(device) = devices.Item(device_index) else {
                continue;
            };
            let manager: IAudioSessionManager2 = match device.Activate(CLSCTX_ALL, None) {
                Ok(manager) => manager,
                Err(_) => continue,
            };
            let Ok(sessions) = manager.GetSessionEnumerator() else {
                continue;
            };
            let count = sessions.GetCount().unwrap_or(0);

            for index in 0..count {
                let Ok(session) = sessions.GetSession(index) else {
                    continue;
                };
                let Ok(session) = session.cast::<IAudioSessionControl2>() else {
                    continue;
                };
                let Ok(pid) = session.GetProcessId() else {
                    continue;
                };
                if pid == 0 || pid == 4 || pid == std::process::id() {
                    continue;
                }
                let Some(exe) = process_exe(pid) else {
                    continue;
                };
                if is_system_process(&exe) {
                    continue;
                }
                if !seen.insert(exe.to_ascii_lowercase()) {
                    continue;
                }
                let name = friendly_app_name(&exe);
                apps.push(AppInfo { exe, name, pid });
            }
        }

        apps.sort_by(|a, b| a.name.cmp(&b.name));
        apps
    }
}

/// Finds the process currently owning the app's audio session, falling back to
/// any live process with that executable name.
pub fn resolve_app_pid(app: &str) -> Option<u32> {
    let target = app.trim_end_matches(".exe");
    if let Some(info) = list_app_sources()
        .into_iter()
        .find(|info| info.exe.eq_ignore_ascii_case(target))
    {
        return Some(info.pid);
    }

    let target = target.to_ascii_lowercase();
    let window_pids = window_process_ids();
    let snapshot = unsafe { CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0).ok()? };
    let mut entry = PROCESSENTRY32W {
        dwSize: size_of::<PROCESSENTRY32W>() as u32,
        ..Default::default()
    };
    let mut first = None;
    let mut with_window = None;

    unsafe {
        if Process32FirstW(snapshot, &mut entry).is_ok() {
            loop {
                let name = wide_array_to_string(&entry.szExeFile);
                let name = name.trim_end_matches(".exe").to_ascii_lowercase();
                if name == target {
                    if first.is_none() {
                        first = Some(entry.th32ProcessID);
                    }
                    if window_pids.contains(&entry.th32ProcessID) {
                        with_window = Some(entry.th32ProcessID);
                        break;
                    }
                }
                if Process32NextW(snapshot, &mut entry).is_err() {
                    break;
                }
            }
        }
        let _ = CloseHandle(snapshot);
    }

    with_window.or(first)
}

fn process_exe(pid: u32) -> Option<String> {
    unsafe {
        let process = OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, false, pid).ok()?;
        let mut buffer = [0u16; 1024];
        let mut size = buffer.len() as u32;
        let result = QueryFullProcessImageNameW(
            process,
            PROCESS_NAME_WIN32,
            windows::core::PWSTR(buffer.as_mut_ptr()),
            &mut size,
        );
        let _ = CloseHandle(process);
        if result.is_err() {
            return None;
        }
        let path = String::from_utf16_lossy(&buffer[..size as usize]);
        std::path::Path::new(&path)
            .file_stem()
            .map(|stem| stem.to_string_lossy().to_string())
    }
}

fn window_process_ids() -> HashSet<u32> {
    let mut pids = HashSet::new();
    unsafe {
        let _ = EnumWindows(
            Some(enum_window_pid),
            windows::Win32::Foundation::LPARAM(&mut pids as *mut _ as isize),
        );
    }
    pids
}

unsafe extern "system" fn enum_window_pid(
    hwnd: windows::Win32::Foundation::HWND,
    lparam: windows::Win32::Foundation::LPARAM,
) -> windows::core::BOOL {
    if !IsWindowVisible(hwnd).as_bool() || GetWindowTextLengthW(hwnd) <= 0 {
        return true.into();
    }
    let mut pid = 0u32;
    GetWindowThreadProcessId(hwnd, Some(&mut pid));
    if pid != 0 {
        let pids = &mut *(lparam.0 as *mut HashSet<u32>);
        pids.insert(pid);
    }
    true.into()
}

fn wide_array_to_string(buffer: &[u16]) -> String {
    let len = buffer
        .iter()
        .position(|value| *value == 0)
        .unwrap_or(buffer.len());
    String::from_utf16_lossy(&buffer[..len])
}

fn is_system_process(exe: &str) -> bool {
    matches!(
        exe.to_ascii_lowercase().as_str(),
        "svchost"
            | "audiodg"
            | "dllhost"
            | "system"
            | "registry"
            | "smss"
            | "csrss"
            | "wininit"
            | "services"
            | "lsass"
            | "fontdrvhost"
            | "dwm"
            | "explorer"
    )
}

fn friendly_app_name(exe: &str) -> String {
    let base = exe.trim_end_matches(".exe");
    match base.to_ascii_lowercase().as_str() {
        "chrome" => "Chrome".to_string(),
        "msedge" => "Edge".to_string(),
        "firefox" => "Firefox".to_string(),
        "discord" => "Discord".to_string(),
        "spotify" => "Spotify".to_string(),
        "spotifast" => "Spotifast".to_string(),
        "fortniteclient-win64-shipping" => "Fortnite".to_string(),
        "steam" | "steamwebhelper" => "Steam".to_string(),
        "vlc" => "VLC".to_string(),
        "obs64" => "OBS Studio".to_string(),
        _ => {
            let mut chars = base.chars();
            match chars.next() {
                Some(first) => first.to_uppercase().collect::<String>() + chars.as_str(),
                None => "App".to_string(),
            }
        }
    }
}

struct Analyser {
    fft: Arc<dyn Fft<f32>>,
    window: Vec<f32>,
    bands: Vec<(usize, usize, f32)>,
    buffer: Vec<Complex<f32>>,
}

impl Analyser {
    fn new(sample_rate: u32) -> Result<Self> {
        let mut planner = FftPlanner::new();
        let fft = planner.plan_fft_forward(FFT_SIZE);
        let window = (0..FFT_SIZE)
            .map(|i| 0.5 - 0.5 * (std::f32::consts::TAU * i as f32 / (FFT_SIZE - 1) as f32).cos())
            .collect();

        let bin_hz = sample_rate as f32 / FFT_SIZE as f32;
        let mut bands = Vec::with_capacity(BANDS);
        for index in 0..BANDS {
            let low = MIN_HZ * (MAX_HZ / MIN_HZ).powf(index as f32 / BANDS as f32);
            let high = MIN_HZ * (MAX_HZ / MIN_HZ).powf((index + 1) as f32 / BANDS as f32);
            let mut start = (low / bin_hz).floor() as usize;
            let mut end = (high / bin_hz).ceil() as usize;
            start = start.clamp(1, FFT_SIZE / 2 - 1);
            end = end.clamp(start + 1, FFT_SIZE / 2);
            bands.push((start, end, (low * high).sqrt()));
        }

        Ok(Self {
            fft,
            window,
            bands,
            buffer: vec![Complex::new(0.0, 0.0); FFT_SIZE],
        })
    }

    /// Fills `out` with 0..1 band levels.
    fn analyse(&mut self, samples: &[f32], out: &mut [f32]) {
        for (dst, (sample, window)) in self
            .buffer
            .iter_mut()
            .zip(samples.iter().zip(self.window.iter()))
        {
            *dst = Complex::new(sample * window, 0.0);
        }
        self.fft.process(&mut self.buffer);

        // A full-scale sine produces a magnitude of N/2 at its bin.
        let scale = 2.0 / FFT_SIZE as f32;

        for (index, (start, end, centre_hz)) in self.bands.iter().enumerate() {
            let mut magnitude: f32 = 0.0;
            for bin in *start..*end {
                let value = self.buffer[bin];
                magnitude = magnitude.max(value.norm());
            }

            let normalised = (magnitude * scale).max(1e-9);
            let mut db = 20.0 * normalised.log10();
            // Pink-ish tilt so the high end is not visually dead.
            db += 2.5 * (centre_hz / 1000.0).log2();

            out[index] = ((db + 78.0) / 58.0).clamp(0.0, 1.0);
        }
    }
}
