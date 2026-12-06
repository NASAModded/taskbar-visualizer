#![cfg_attr(not(debug_assertions), windows_subsystem = "windows")]

mod audio;
mod config;
mod crash;
mod overlay;
mod render;
mod update;

use std::mem::size_of;
use std::os::windows::ffi::OsStrExt;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

use anyhow::{bail, Context, Result};
use windows::core::{w, PCWSTR};
use windows::Win32::Foundation::{
    GetLastError, COLORREF, ERROR_ALREADY_EXISTS, ERROR_CLASS_ALREADY_EXISTS, HINSTANCE, HWND,
    LPARAM, LRESULT, POINT, RECT, WPARAM,
};
use windows::Win32::Graphics::Gdi::{
    GetDC, GetDeviceCaps, GetMonitorInfoW, MonitorFromWindow, ReleaseDC, MONITORINFO,
    MONITOR_DEFAULTTONEAREST, VREFRESH,
};
use windows::Win32::System::Com::{CoInitializeEx, CoUninitialize, COINIT_APARTMENTTHREADED};
use windows::Win32::System::LibraryLoader::GetModuleHandleW;
use windows::Win32::System::Registry::{
    RegCloseKey, RegCreateKeyExW, RegDeleteValueW, RegGetValueW, RegSetValueExW, HKEY,
    HKEY_CURRENT_USER, KEY_QUERY_VALUE, KEY_SET_VALUE, REG_OPTION_NON_VOLATILE, REG_SZ,
    RRF_RT_REG_SZ,
};
use windows::Win32::System::Threading::CreateMutexW;
use windows::Win32::UI::Controls::Dialogs::{ChooseColorW, CC_FULLOPEN, CC_RGBINIT, CHOOSECOLORW};
use windows::Win32::UI::HiDpi::{
    SetProcessDpiAwarenessContext, DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2,
};
use windows::Win32::UI::Input::KeyboardAndMouse::{
    RegisterHotKey, UnregisterHotKey, MOD_ALT, MOD_CONTROL,
};
use windows::Win32::UI::Shell::{
    ShellExecuteW, Shell_NotifyIconW, NIF_ICON, NIF_INFO, NIF_MESSAGE, NIF_TIP, NIIF_INFO, NIM_ADD,
    NIM_DELETE, NIM_MODIFY, NOTIFYICONDATAW,
};
use windows::Win32::UI::WindowsAndMessaging::{
    AppendMenuW, CreatePopupMenu, CreateWindowExW, DefWindowProcW, DestroyMenu, DestroyWindow,
    DispatchMessageW, GetClassNameW, GetCursorPos, GetForegroundWindow, GetWindowLongW,
    GetWindowRect, GetWindowTextW, IsIconic, LoadIconW, MessageBoxW, PeekMessageW, PostMessageW,
    PostQuitMessage, RegisterClassExW, RegisterWindowMessageW, SetForegroundWindow, TrackPopupMenu,
    TranslateMessage, CS_HREDRAW, CS_VREDRAW, GWL_EXSTYLE, IDI_APPLICATION, IDYES, MB_ICONERROR,
    MB_ICONQUESTION, MB_OK, MB_YESNO, MF_CHECKED, MF_GRAYED, MF_POPUP, MF_SEPARATOR, MF_STRING,
    MSG, PM_REMOVE, SW_SHOWNORMAL, TPM_RETURNCMD, TPM_RIGHTBUTTON, WM_APP, WM_CONTEXTMENU,
    WM_DESTROY, WM_HOTKEY, WM_LBUTTONDBLCLK, WM_NULL, WM_QUIT, WM_RBUTTONUP, WNDCLASSEXW,
    WS_EX_NOACTIVATE, WS_EX_TOOLWINDOW, WS_POPUP,
};

use crate::config::{Config, Style};
use crate::overlay::Overlay;
use crate::render::VisualSettings;
use crate::update::UpdateStatus;

#[link(name = "winmm")]
extern "system" {
    fn timeBeginPeriod(period: u32) -> u32;
    fn timeEndPeriod(period: u32) -> u32;
}

const CONTROL_CLASS: PCWSTR = w!("TaskbarVisualizerControl");
const HOTKEY_QUIT: i32 = 1;
const HOTKEY_PAUSE: i32 = 2;
const HOTKEY_RELOAD: i32 = 3;
const TRAY_MESSAGE: u32 = WM_APP + 1;
const ID_RELOAD: usize = 1001;
const ID_PAUSE: usize = 1002;
const ID_CONFIG: usize = 1003;
const ID_EXIT: usize = 1004;
const ID_AUDIO_DEFAULT: usize = 2000;
const ID_AUDIO_BASE: usize = 2001;
const ID_COLOR_BASE: usize = 3000;
const ID_COLOR_CUSTOM: usize = 3100;
const ID_CUSTOM_COLOR_BASE: usize = 3200;
const ID_CUSTOM_COLOR_DELETE_BASE: usize = 3300;

const PRESET_HEX: [&str; 7] = [
    "#4CC2FF", "#3B82F6", "#A855F7", "#FF5C8A", "#22C55E", "#F59E0B", "#F5F7FA",
];
const ID_APP_DESKTOP: usize = 4000;
const ID_APP_BASE: usize = 4001;
const ID_FPS_BASE: usize = 5000;
const ID_ICON_AVOID: usize = 5100;
const ID_ICON_BEHIND: usize = 5101;
const ID_ICON_OVER: usize = 5102;
const ID_ICON_OPACITY_BASE: usize = 5200;
const ID_GLOW_BASE: usize = 5300;
const ID_FULLSCREEN: usize = 5400;
const ID_STARTUP: usize = 5401;
const ID_UPDATE_CHECK: usize = 5500;
const ID_UPDATE_RESTART: usize = 5501;
const ID_LINE_WIDTH_BASE: usize = 5600;
const ID_RESET_CONFIG: usize = 5700;

#[derive(Clone)]
enum AudioChoice {
    Default,
    Device(String),
}

#[derive(Clone)]
enum AppChoice {
    Desktop,
    App { exe: String, name: String, pid: u32 },
}

static PAUSED: AtomicBool = AtomicBool::new(false);
static RELOAD: AtomicBool = AtomicBool::new(false);
static CONFIG_PATH: OnceLock<PathBuf> = OnceLock::new();
static TASKBAR_CREATED: OnceLock<u32> = OnceLock::new();
static LOG_LOCK: Mutex<()> = Mutex::new(());
static PENDING_AUDIO: Mutex<Option<AudioChoice>> = Mutex::new(None);
static PENDING_APP: Mutex<Option<AppChoice>> = Mutex::new(None);
static PENDING_COLOR: Mutex<Option<String>> = Mutex::new(None);
static PENDING_DELETE_COLOR: Mutex<Option<String>> = Mutex::new(None);
static SAVE_CUSTOM_COLOR: AtomicBool = AtomicBool::new(false);
static PENDING_FPS: Mutex<Option<u32>> = Mutex::new(None);
static PENDING_AVOID_ICONS: Mutex<Option<bool>> = Mutex::new(None);
static PENDING_COVER_ALL: Mutex<Option<bool>> = Mutex::new(None);
static PENDING_ICON_OPACITY: Mutex<Option<f32>> = Mutex::new(None);
static PENDING_GLOW: Mutex<Option<(bool, f32)>> = Mutex::new(None);
static PENDING_FULLSCREEN: Mutex<Option<bool>> = Mutex::new(None);
static PENDING_STARTUP: Mutex<Option<bool>> = Mutex::new(None);
static PENDING_LINE_WIDTH: Mutex<Option<f32>> = Mutex::new(None);
static STARTUP_ACTIVE: AtomicBool = AtomicBool::new(false);
static RESTART_AFTER_UPDATE: AtomicBool = AtomicBool::new(false);
static CURRENT_AUDIO: Mutex<Option<String>> = Mutex::new(None);
static CURRENT_APP: Mutex<Option<String>> = Mutex::new(None);
static CURRENT_COLOR: Mutex<String> = Mutex::new(String::new());

const RUN_KEY: PCWSTR = w!("Software\\Microsoft\\Windows\\CurrentVersion\\Run");
const RUN_VALUE: PCWSTR = w!("TaskbarVisualizer");

fn main() {
    crash::install();

    // Velopack must run first; it may exit or restart the process to finish an
    // install/update before any of our startup code runs.
    velopack::VelopackApp::build().run();

    if let Err(error) = run() {
        log(&format!("fatal: {error:#}"));
        if !cfg!(debug_assertions) {
            let message: Vec<u16> = format!("Taskbar Visualizer could not start:\n\n{error:#}")
                .encode_utf16()
                .chain([0])
                .collect();
            unsafe {
                MessageBoxW(
                    None,
                    PCWSTR(message.as_ptr()),
                    w!("Taskbar Visualizer"),
                    MB_OK | MB_ICONERROR,
                );
            }
        }
    }
}

fn run() -> Result<()> {
    let mut demo = false;
    let mut config_override: Option<PathBuf> = None;

    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut index = 0;
    while index < args.len() {
        match args[index].as_str() {
            "--demo" => demo = true,
            "--config" => {
                index += 1;
                let value = args
                    .get(index)
                    .context("--config needs a path to a TOML file")?;
                config_override = Some(PathBuf::from(value));
            }
            "--help" | "-h" => {
                println!(
                    "Taskbar Visualizer\n\n\
                     USAGE:\n    taskbar-visualizer [--demo] [--config <path>]\n\n\
                     OPTIONS:\n    --demo             Use a synthetic spectrum (no audio capture)\n    \
                     --config <path>    Use a specific config file\n\n\
                     Hotkeys: Ctrl+Alt+Q quit, Ctrl+Alt+P pause, Ctrl+Alt+R reload config"
                );
                return Ok(());
            }
            "--version" | "-V" => {
                println!("taskbar-visualizer {}", env!("CARGO_PKG_VERSION"));
                return Ok(());
            }
            other => bail!("unknown argument {other:?} (try --help)"),
        }
        index += 1;
    }

    unsafe {
        let _guard = CreateMutexW(None, true, w!("Local\\TaskbarVisualizer.SingleInstance"))
            .context("could not create the single-instance guard")?;
        if GetLastError() == ERROR_ALREADY_EXISTS {
            // Another copy is already drawing the taskbar.
            return Ok(());
        }
    }

    unsafe {
        let _ = SetProcessDpiAwarenessContext(DPI_AWARENESS_CONTEXT_PER_MONITOR_AWARE_V2);
        let _ = CoInitializeEx(None, COINIT_APARTMENTTHREADED);
        timeBeginPeriod(1);
    }

    let path = config_override.unwrap_or_else(config::default_config_path);
    let mut config = match config::load(&path) {
        Ok(config) => config,
        Err(error) => {
            log(&format!("config load failed: {error:#}; using defaults"));
            Config::default()
        }
    };
    if !demo {
        migrate_config(&path);
    }
    update::configure(config.effective_update_url());
    let _ = CONFIG_PATH.set(path.clone());

    let mut accent = config.accent();
    let initial_device = if config.audio_device.trim().is_empty() {
        None
    } else {
        Some(config.audio_device.clone())
    };
    let initial_app = if config.audio_app.trim().is_empty() {
        None
    } else {
        Some(audio::AppSource {
            exe: config.audio_app.clone(),
            pid: None,
        })
    };
    if let Ok(mut guard) = CURRENT_AUDIO.lock() {
        *guard = initial_device.clone();
    }
    if let Ok(mut guard) = CURRENT_APP.lock() {
        *guard = initial_app.as_ref().map(|app| app.exe.clone());
    }
    if let Ok(mut guard) = CURRENT_COLOR.lock() {
        *guard = config.color.clone();
    }

    STARTUP_ACTIVE.store(config.launch_on_startup, Ordering::Relaxed);
    if !demo {
        if config.launch_on_startup {
            if let Err(error) = set_startup(true) {
                log(&format!("could not enable startup: {error:#}"));
            }
        } else if startup_registered() {
            if let Err(error) = set_startup(false) {
                log(&format!("could not disable startup: {error:#}"));
            }
        }
    }

    let instance = unsafe { GetModuleHandleW(None)? };
    let instance = HINSTANCE(instance.0);

    let spectrum = if demo {
        None
    } else {
        Some(audio::spawn(initial_device, initial_app))
    };

    overlay::register_class(instance)?;
    register_control_class(instance)?;

    let control = unsafe {
        CreateWindowExW(
            WS_EX_TOOLWINDOW,
            CONTROL_CLASS,
            w!("Taskbar Visualizer"),
            WS_POPUP,
            0,
            0,
            0,
            0,
            None,
            None,
            Some(instance),
            None,
        )
        .context("could not create the control window")?
    };

    add_tray_icon(control);
    let taskbar_created = unsafe { RegisterWindowMessageW(w!("TaskbarCreated")) };
    let _ = TASKBAR_CREATED.set(taskbar_created);

    unsafe {
        let _ = RegisterHotKey(
            Some(control),
            HOTKEY_QUIT,
            MOD_CONTROL | MOD_ALT,
            'Q' as u32,
        );
        let _ = RegisterHotKey(
            Some(control),
            HOTKEY_PAUSE,
            MOD_CONTROL | MOD_ALT,
            'P' as u32,
        );
        let _ = RegisterHotKey(
            Some(control),
            HOTKEY_RELOAD,
            MOD_CONTROL | MOD_ALT,
            'R' as u32,
        );
    }

    if !demo {
        let devices = audio::list_output_devices();
        log(&format!(
            "output devices: {}",
            devices
                .iter()
                .map(|device| {
                    if device.is_default {
                        format!("{} [default]", device.name)
                    } else {
                        device.name.clone()
                    }
                })
                .collect::<Vec<_>>()
                .join(" | ")
        ));

        let apps = audio::list_app_sources();
        log(&format!(
            "audio apps: {}",
            apps.iter()
                .map(|app| app.name.clone())
                .collect::<Vec<_>>()
                .join(" | ")
        ));
    }

    log(&format!(
        "started{} (config: {})",
        if demo { " in demo mode" } else { "" },
        path.display()
    ));

    let mut overlays: Vec<Overlay> = Vec::new();
    sync_overlays(&mut overlays, instance, &config, accent);
    let mut fullscreen_overlay: Option<Overlay> = None;
    let mut native_fps = native_refresh_rate();

    let started = Instant::now();
    let mut last_frame = Instant::now();
    let mut last_sync = Instant::now() - Duration::from_secs(2);
    let mut last_fullscreen_check = Instant::now() - Duration::from_secs(2);
    let mut last_tooltip = Instant::now() - Duration::from_secs(10);
    let mut last_raise = Instant::now() - Duration::from_secs(1);
    let mut next_update_check = Instant::now() + Duration::from_secs(45);
    let mut last_foreground = unsafe { GetForegroundWindow() };
    let mut fullscreen = false;
    let mut fullscreen_pending = false;
    let mut fullscreen_pending_since = Instant::now();
    let mut quit = false;

    while !quit {
        let mut message = MSG::default();
        while unsafe { PeekMessageW(&mut message, None, 0, 0, PM_REMOVE) }.as_bool() {
            if message.message == WM_QUIT {
                quit = true;
                break;
            }
            unsafe {
                let _ = TranslateMessage(&message);
                DispatchMessageW(&message);
            }
        }
        if quit {
            break;
        }

        if RELOAD.swap(false, Ordering::Relaxed) {
            match config::load(&path) {
                Ok(fresh) => {
                    config = fresh;
                    accent = config.accent();
                    if let Ok(mut guard) = CURRENT_COLOR.lock() {
                        *guard = config.color.clone();
                    }
                    native_fps = native_refresh_rate();
                    STARTUP_ACTIVE.store(config.launch_on_startup, Ordering::Relaxed);
                    update::configure(config.effective_update_url());
                    if !demo {
                        if let Err(error) = set_startup(config.launch_on_startup) {
                            log(&format!("could not update startup: {error:#}"));
                        }
                    }

                    let new_device = if config.audio_device.trim().is_empty() {
                        None
                    } else {
                        Some(config.audio_device.clone())
                    };
                    let device_changed = CURRENT_AUDIO
                        .lock()
                        .map(|guard| *guard != new_device)
                        .unwrap_or(true);
                    if device_changed {
                        if let Some(spectrum) = &spectrum {
                            spectrum.set_device(new_device.clone());
                        }
                        if let Ok(mut guard) = CURRENT_AUDIO.lock() {
                            *guard = new_device;
                        }
                    }

                    let new_app = if config.audio_app.trim().is_empty() {
                        None
                    } else {
                        Some(config.audio_app.clone())
                    };
                    let app_changed = CURRENT_APP
                        .lock()
                        .map(|guard| *guard != new_app)
                        .unwrap_or(true);
                    if app_changed {
                        if let Some(spectrum) = &spectrum {
                            spectrum.set_app(new_app.as_ref().map(|exe| audio::AppSource {
                                exe: exe.clone(),
                                pid: None,
                            }));
                        }
                        if let Ok(mut guard) = CURRENT_APP.lock() {
                            *guard = new_app;
                        }
                    }

                    for overlay in &mut overlays {
                        overlay.visual.settings =
                            visual_settings(&config, accent, overlay.span.1 - overlay.span.0);
                    }
                    sync_overlays(&mut overlays, instance, &config, accent);
                    log("config reloaded");
                }
                Err(error) => log(&format!("config reload failed: {error:#}")),
            }
        }

        apply_pending_settings(
            &mut config,
            &mut accent,
            &path,
            spectrum.as_deref(),
            &mut overlays,
            instance,
        );

        let now = Instant::now();
        if now.duration_since(last_sync) >= Duration::from_secs(1) {
            sync_overlays(&mut overlays, instance, &config, accent);
            last_sync = now;
        }

        // Shell dashboards (Start, Search, action centre) and other topmost
        // windows can climb above the overlay. Re-assert the topmost band
        // regularly and whenever the foreground window changes.
        let foreground = unsafe { GetForegroundWindow() };
        let foreground_changed = foreground != last_foreground;
        if foreground_changed {
            last_foreground = foreground;
        }
        if foreground_changed || now.duration_since(last_raise) >= Duration::from_millis(250) {
            for overlay in &mut overlays {
                if overlay.is_shown() {
                    overlay.raise();
                }
            }
            // Fullscreen apps (games, browser video) repeatedly make themselves
            // topmost; without this the strip stays behind them and looks gone.
            if let Some(overlay) = &fullscreen_overlay {
                if overlay.is_shown() {
                    overlay.raise();
                }
            }
            last_raise = now;
        }

        if now.duration_since(last_fullscreen_check) >= Duration::from_millis(750) {
            let detected = foreground_is_fullscreen();
            if detected == fullscreen {
                fullscreen_pending = fullscreen;
            } else if detected != fullscreen_pending {
                // Don't react to a one-off shell transition; require the state
                // to hold for a moment so rapid Start/window switches don't
                // thrash the overlay.
                fullscreen_pending = detected;
                fullscreen_pending_since = now;
            } else if now.duration_since(fullscreen_pending_since) >= Duration::from_millis(1000) {
                log(&format!(
                    "fullscreen changed: {fullscreen} -> {detected} | {}",
                    foreground_description()
                ));
                fullscreen = detected;
            }
            last_fullscreen_check = now;
        }

        let dt = now.duration_since(last_frame).as_secs_f32().min(0.1);
        last_frame = now;

        let paused = PAUSED.load(Ordering::Relaxed);

        if now.duration_since(last_tooltip) >= Duration::from_secs(5) {
            if config.color.eq_ignore_ascii_case("auto") {
                let fresh = config::accent_color();
                if fresh != accent {
                    accent = fresh;
                }
            }

            let mut tooltip = if paused {
                "Taskbar Visualizer - paused".to_string()
            } else if demo {
                "Taskbar Visualizer - demo".to_string()
            } else {
                match spectrum.as_ref().map(|spectrum| spectrum.status()) {
                    Some(audio::STATUS_RUNNING) => format!(
                        "Taskbar Visualizer - {} kHz",
                        spectrum
                            .as_ref()
                            .map(|spectrum| spectrum.sample_rate() / 1000)
                            .unwrap_or(48)
                    ),
                    Some(audio::STATUS_RETRYING) => {
                        "Taskbar Visualizer - waiting for audio".to_string()
                    }
                    _ => "Taskbar Visualizer - starting".to_string(),
                }
            };
            if let Some(version) = update::downloaded_version() {
                tooltip = format!("Taskbar Visualizer - update {version} ready");
            }
            set_tray_tooltip(control, &tooltip);
            last_tooltip = now;
        }

        if update::take_notification() {
            notify_update(control);
        }
        if now >= next_update_check {
            if config.auto_update && !config.effective_update_url().trim().is_empty() {
                update::spawn_check(config.effective_update_url().to_string(), false);
            }
            next_update_check = now + Duration::from_secs(12 * 60 * 60);
        }

        let time = started.elapsed().as_secs_f32();
        let bands = if demo {
            demo_bands(time)
        } else {
            spectrum
                .as_ref()
                .map(|spectrum| spectrum.bands())
                .unwrap_or_else(|| vec![0.0; audio::BANDS])
        };
        let waveform = if demo {
            demo_waveform(time)
        } else {
            spectrum
                .as_ref()
                .map(|spectrum| spectrum.waveform())
                .unwrap_or_else(|| vec![0.0; audio::WAVEFORM_SAMPLES])
        };

        let want_fullscreen = config.show_in_fullscreen && !config.hide_in_fullscreen && fullscreen;
        if want_fullscreen {
            // The taskbar is hidden, so keep the visualizer as a taskbar-height
            // strip pinned to the bottom of the fullscreen app's monitor.
            let strip_height = overlays
                .iter()
                .map(|overlay| overlay.rect.bottom - overlay.rect.top)
                .filter(|height| (24..=160).contains(height))
                .max()
                .unwrap_or(48);
            for overlay in &mut overlays {
                overlay.set_visible(false);
            }
            if let Some(monitor) = fullscreen_monitor_rect() {
                let width = (monitor.right - monitor.left).max(1);
                let rect = RECT {
                    left: monitor.left,
                    top: (monitor.bottom - strip_height).max(monitor.top),
                    right: monitor.right,
                    bottom: monitor.bottom,
                };
                let settings = visual_settings(&config, accent, width);
                if fullscreen_overlay
                    .as_ref()
                    .map_or(false, |overlay| !overlay.alive())
                {
                    if let Some(mut overlay) = fullscreen_overlay.take() {
                        overlay.close();
                    }
                }
                match &mut fullscreen_overlay {
                    Some(overlay) => {
                        if let Err(error) = overlay.update_rect(rect) {
                            log(&format!("fullscreen overlay resize failed: {error:#}"));
                        }
                        overlay.visual.settings = settings;
                        overlay.set_visible(true);
                    }
                    None => {
                        match Overlay::new(
                            HWND::default(),
                            rect,
                            instance,
                            settings,
                            (0, width),
                            Vec::new(),
                        ) {
                            Ok(overlay) => fullscreen_overlay = Some(overlay),
                            Err(error) => {
                                log(&format!("fullscreen overlay creation failed: {error:#}"))
                            }
                        }
                    }
                }
            }
            if let Some(overlay) = &mut fullscreen_overlay {
                if paused {
                    overlay.set_visible(true);
                } else {
                    overlay.render(&bands, &waveform, dt);
                }
            }
        } else {
            if let Some(overlay) = &mut fullscreen_overlay {
                overlay.set_visible(false);
            }
            let visible = !fullscreen;
            for overlay in &mut overlays {
                if !visible {
                    overlay.set_visible(false);
                } else if paused {
                    overlay.set_visible(true);
                } else {
                    overlay.set_visible(true);
                    overlay.render(&bands, &waveform, dt);
                }
            }
        }

        let target_fps = target_fps(config.fps, native_fps);
        let frame_time = Duration::from_secs_f32(1.0 / target_fps as f32);
        let spent = now.elapsed();
        if spent < frame_time {
            std::thread::sleep(frame_time - spent);
        }
    }

    unsafe {
        remove_tray_icon(control);
        let _ = UnregisterHotKey(Some(control), HOTKEY_QUIT);
        let _ = UnregisterHotKey(Some(control), HOTKEY_PAUSE);
        let _ = UnregisterHotKey(Some(control), HOTKEY_RELOAD);
    }
    for overlay in &mut overlays {
        overlay.close();
    }
    if let Some(mut overlay) = fullscreen_overlay.take() {
        overlay.close();
    }
    unsafe {
        let _ = DestroyWindow(control);
        timeEndPeriod(1);
        CoUninitialize();
    }
    if RESTART_AFTER_UPDATE.load(Ordering::Relaxed) {
        update::apply_and_restart(config.effective_update_url());
    } else {
        update::apply_on_exit(config.effective_update_url());
    }
    log("exit");
    Ok(())
}

fn sync_overlays(
    overlays: &mut Vec<Overlay>,
    instance: HINSTANCE,
    config: &Config,
    accent: [u8; 3],
) {
    let taskbars = overlay::find_taskbars();

    let mut index = 0;
    while index < overlays.len() {
        let overlay = &overlays[index];
        let keep = overlay::is_alive(overlay.taskbar)
            && overlay.alive()
            && taskbars.iter().any(|handle| *handle == overlay.taskbar);
        if keep {
            index += 1;
        } else {
            overlays[index].close();
            overlays.remove(index);
        }
    }

    for taskbar in taskbars {
        let Some(rect) = overlay::taskbar_rect(taskbar) else {
            continue;
        };
        let span = (0, rect.right - rect.left);
        let blocked = if config.cover_all {
            Some(Vec::new())
        } else {
            overlay::blocked_spans(taskbar, &rect)
        };

        if let Some(existing) = overlays.iter_mut().find(|item| item.taskbar == taskbar) {
            if let Err(error) = existing.update_rect(rect) {
                log(&format!("overlay resize failed: {error:#}"));
            }
            // Keep the last valid cutouts while the Start menu hides the
            // taskbar's child windows.
            existing.span = span;
            if let Some(blocked) = blocked {
                existing.blocked = blocked;
            }
            existing.visual.settings =
                visual_settings(config, accent, existing.span.1 - existing.span.0);
            existing.ensure_above_taskbar();
        } else {
            let blocked = blocked.unwrap_or_default();
            let settings = visual_settings(config, accent, span.1 - span.0);
            match Overlay::new(taskbar, rect, instance, settings, span, blocked) {
                Ok(overlay) => overlays.push(overlay),
                Err(error) => log(&format!("overlay creation failed: {error:#}")),
            }
        }
    }
}

fn apply_pending_settings(
    config: &mut Config,
    accent: &mut [u8; 3],
    path: &Path,
    spectrum: Option<&audio::Spectrum>,
    overlays: &mut Vec<Overlay>,
    instance: HINSTANCE,
) {
    let mut settings_changed = false;
    let mut coverage_changed = false;

    let pending_color = PENDING_COLOR.lock().ok().and_then(|mut guard| guard.take());
    if let Some(color) = pending_color {
        let remember = SAVE_CUSTOM_COLOR.swap(false, Ordering::Relaxed);
        apply_color(config, accent, path, overlays.as_mut_slice(), color.clone());
        if remember && remember_custom_color(config, &color) {
            save_custom_colors(path, &config.custom_colors);
        }
        log("colour changed");
    }

    let pending_delete = PENDING_DELETE_COLOR
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(color) = pending_delete {
        if forget_custom_color(config, &color) {
            save_custom_colors(path, &config.custom_colors);
        }
        if config.color.eq_ignore_ascii_case(&color) {
            apply_color(
                config,
                accent,
                path,
                overlays.as_mut_slice(),
                "auto".to_string(),
            );
        }
        log("custom colour removed");
    }

    let pending_audio = PENDING_AUDIO.lock().ok().and_then(|mut guard| guard.take());
    if let Some(choice) = pending_audio {
        let device = match choice {
            AudioChoice::Default => None,
            AudioChoice::Device(id) => Some(id),
        };
        config.audio_device = device.clone().unwrap_or_default();
        if let Some(spectrum) = spectrum {
            spectrum.set_device(device.clone());
        }
        let quoted = toml_quote(&config.audio_device);
        if let Err(error) = config::update_setting(path, "audio_device", &quoted) {
            log(&format!("could not save audio device: {error:#}"));
        }
        if let Ok(mut guard) = CURRENT_AUDIO.lock() {
            *guard = device;
        }
        log("audio device changed");
    }

    let pending_app = PENDING_APP.lock().ok().and_then(|mut guard| guard.take());
    if let Some(choice) = pending_app {
        let (exe, name, pid) = match choice {
            AppChoice::Desktop => (String::new(), String::new(), None),
            AppChoice::App { exe, name, pid } => (exe, name, Some(pid)),
        };
        config.audio_app = exe.clone();
        if let Some(spectrum) = spectrum {
            spectrum.set_app(if exe.is_empty() {
                None
            } else {
                Some(audio::AppSource {
                    exe: exe.clone(),
                    pid,
                })
            });
        }
        let quoted = toml_quote(&config.audio_app);
        if let Err(error) = config::update_setting(path, "audio_app", &quoted) {
            log(&format!("could not save audio app: {error:#}"));
        }
        if let Ok(mut guard) = CURRENT_APP.lock() {
            *guard = if exe.is_empty() { None } else { Some(exe) };
        }
        log(if name.is_empty() {
            "audio app changed: desktop"
        } else {
            "audio app changed"
        });
    }

    let pending_fps = PENDING_FPS.lock().ok().and_then(|mut guard| guard.take());
    if let Some(fps) = pending_fps {
        config.fps = fps;
        if let Err(error) = config::update_setting(path, "fps", &fps.to_string()) {
            log(&format!("could not save frame rate: {error:#}"));
        }
        log("frame rate changed");
    }

    let pending_avoid = PENDING_AVOID_ICONS
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(avoid) = pending_avoid {
        config.avoid_icons = avoid;
        if let Err(error) =
            config::update_setting(path, "avoid_icons", if avoid { "true" } else { "false" })
        {
            log(&format!("could not save icon coverage: {error:#}"));
        }
        coverage_changed = true;
        settings_changed = true;
        log("icon coverage changed");
    }

    let pending_cover = PENDING_COVER_ALL
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(cover) = pending_cover {
        config.cover_all = cover;
        if let Err(error) =
            config::update_setting(path, "cover_all", if cover { "true" } else { "false" })
        {
            log(&format!("could not save cover option: {error:#}"));
        }
        coverage_changed = true;
        settings_changed = true;
        log("taskbar coverage changed");
    }

    let pending_icon = PENDING_ICON_OPACITY
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(opacity) = pending_icon {
        config.icon_opacity = opacity;
        if let Err(error) = config::update_setting(path, "icon_opacity", &format!("{opacity:.2}")) {
            log(&format!("could not save icon opacity: {error:#}"));
        }
        settings_changed = true;
        log("behind-icon visibility changed");
    }

    let pending_line = PENDING_LINE_WIDTH
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(width) = pending_line {
        config.line_width = width;
        if let Err(error) = config::update_setting(path, "line_width", &format!("{width:.2}")) {
            log(&format!("could not save line thickness: {error:#}"));
        }
        settings_changed = true;
        log("line thickness changed");
    }

    let pending_glow = PENDING_GLOW.lock().ok().and_then(|mut guard| guard.take());
    if let Some((on, intensity)) = pending_glow {
        config.glow = on;
        config.glow_intensity = intensity;
        if let Err(error) = config::update_setting(path, "glow", if on { "true" } else { "false" })
        {
            log(&format!("could not save glow: {error:#}"));
        }
        if let Err(error) =
            config::update_setting(path, "glow_intensity", &format!("{intensity:.2}"))
        {
            log(&format!("could not save glow intensity: {error:#}"));
        }
        settings_changed = true;
        log("glow changed");
    }

    let pending_fullscreen = PENDING_FULLSCREEN
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(show) = pending_fullscreen {
        config.show_in_fullscreen = show;
        if let Err(error) = config::update_setting(
            path,
            "show_in_fullscreen",
            if show { "true" } else { "false" },
        ) {
            log(&format!("could not save fullscreen option: {error:#}"));
        }
        log("fullscreen option changed");
    }

    let pending_startup = PENDING_STARTUP
        .lock()
        .ok()
        .and_then(|mut guard| guard.take());
    if let Some(enabled) = pending_startup {
        match set_startup(enabled) {
            Ok(()) => {
                config.launch_on_startup = enabled;
                STARTUP_ACTIVE.store(enabled, Ordering::Relaxed);
                if let Err(error) = config::update_setting(
                    path,
                    "launch_on_startup",
                    if enabled { "true" } else { "false" },
                ) {
                    log(&format!("could not save startup option: {error:#}"));
                }
                log(if enabled {
                    "launch on startup enabled"
                } else {
                    "launch on startup disabled"
                });
            }
            Err(error) => log(&format!("could not update startup: {error:#}")),
        }
    }

    if settings_changed {
        for overlay in overlays.iter_mut() {
            overlay.visual.settings =
                visual_settings(config, *accent, overlay.span.1 - overlay.span.0);
        }
    }
    if coverage_changed {
        sync_overlays(overlays, instance, config, *accent);
    }
}

fn toml_quote(value: &str) -> String {
    format!("\"{}\"", value.replace('\\', "\\\\").replace('"', "\\\""))
}

fn apply_color(
    config: &mut Config,
    accent: &mut [u8; 3],
    path: &Path,
    overlays: &mut [Overlay],
    color: String,
) {
    config.color = color.clone();
    *accent = config.accent();
    let rainbow = config.rainbow();
    for overlay in overlays.iter_mut() {
        overlay.visual.settings.color = *accent;
        overlay.visual.settings.rainbow = rainbow;
    }
    if let Err(error) = config::update_setting(path, "color", &toml_quote(&color)) {
        log(&format!("could not save colour: {error:#}"));
    }
    if let Ok(mut guard) = CURRENT_COLOR.lock() {
        *guard = color;
    }
}

/// Adds a picked colour to the saved custom list. Returns true when the list
/// changed and needs writing back to the config.
fn remember_custom_color(config: &mut Config, color: &str) -> bool {
    let Some(rgb) = config::parse_color(color) else {
        return false;
    };
    let normalized = format!("#{:02X}{:02X}{:02X}", rgb[0], rgb[1], rgb[2]);
    if PRESET_HEX
        .iter()
        .any(|preset| preset.eq_ignore_ascii_case(&normalized))
    {
        return false;
    }
    config
        .custom_colors
        .retain(|existing| !existing.eq_ignore_ascii_case(&normalized));
    config.custom_colors.insert(0, normalized);
    config.custom_colors.truncate(12);
    true
}

fn save_custom_colors(path: &Path, colors: &[String]) {
    let value = format!(
        "[{}]",
        colors
            .iter()
            .map(|color| toml_quote(color))
            .collect::<Vec<_>>()
            .join(", ")
    );
    if let Err(error) = config::update_setting(path, "custom_colors", &value) {
        log(&format!("could not save custom colours: {error:#}"));
    }
}

fn forget_custom_color(config: &mut Config, color: &str) -> bool {
    let before = config.custom_colors.len();
    config
        .custom_colors
        .retain(|existing| !existing.eq_ignore_ascii_case(color));
    config.custom_colors.len() != before
}

/// Adds any settings introduced by a newer version to an existing config file
/// without touching the user's values or comments.
fn migrate_config(path: &Path) {
    let text = std::fs::read_to_string(path).unwrap_or_default();
    let defaults = [
        ("custom_colors", "[]"),
        ("line_width", "1.0"),
        ("cover_all", "false"),
        ("icon_opacity", "0.0"),
        ("glow", "true"),
        ("glow_intensity", "1.0"),
        ("show_in_fullscreen", "false"),
        ("launch_on_startup", "false"),
        ("update_url", "\"\""),
        ("auto_update", "true"),
    ];
    for (key, value) in defaults {
        let present = text.lines().any(|line| {
            let trimmed = line.trim_start();
            trimmed.starts_with(key) && trimmed[key.len()..].trim_start().starts_with('=')
        });
        if !present {
            if let Err(error) = config::update_setting(path, key, value) {
                log(&format!("could not migrate config: {error:#}"));
            }
        }
    }
}

/// Refresh rate reported for the primary display, used by the `Native` frame
/// rate option.
fn native_refresh_rate() -> u32 {
    unsafe {
        let hdc = GetDC(None);
        if hdc.is_invalid() {
            return 60;
        }
        let hz = GetDeviceCaps(Some(hdc), VREFRESH);
        let _ = ReleaseDC(None, hdc);
        if hz >= 24 {
            hz as u32
        } else {
            60
        }
    }
}

fn target_fps(setting: u32, native: u32) -> u32 {
    if setting == 0 {
        native.max(24)
    } else {
        setting.clamp(15, 240)
    }
}

/// Full rectangle of the monitor that owns the foreground window.
fn fullscreen_monitor_rect() -> Option<RECT> {
    unsafe {
        let foreground = GetForegroundWindow();
        let monitor = MonitorFromWindow(foreground, MONITOR_DEFAULTTONEAREST);
        let mut info = MONITORINFO {
            cbSize: size_of::<MONITORINFO>() as u32,
            ..Default::default()
        };
        if GetMonitorInfoW(monitor, &mut info).as_bool() {
            Some(info.rcMonitor)
        } else {
            None
        }
    }
}

fn startup_command() -> String {
    match std::env::current_exe() {
        Ok(path) => format!("\"{}\"", path.display()),
        Err(_) => String::new(),
    }
}

fn startup_registered() -> bool {
    unsafe {
        let mut buffer = [0u16; 1024];
        let mut size = (buffer.len() * size_of::<u16>()) as u32;
        let status = RegGetValueW(
            HKEY_CURRENT_USER,
            RUN_KEY,
            RUN_VALUE,
            RRF_RT_REG_SZ,
            None,
            Some(buffer.as_mut_ptr() as *mut core::ffi::c_void),
            Some(&mut size),
        );
        status.is_ok()
    }
}

fn set_startup(enabled: bool) -> Result<()> {
    unsafe {
        let mut key = HKEY::default();
        let access = if enabled {
            KEY_SET_VALUE | KEY_QUERY_VALUE
        } else {
            KEY_SET_VALUE
        };
        let status = RegCreateKeyExW(
            HKEY_CURRENT_USER,
            RUN_KEY,
            None,
            PCWSTR::null(),
            REG_OPTION_NON_VOLATILE,
            access,
            None,
            &mut key,
            None,
        );
        if !status.is_ok() {
            bail!("could not open the startup registry key: {status:?}");
        }

        let result = if enabled {
            let command = startup_command();
            let wide: Vec<u16> = command.encode_utf16().chain([0]).collect();
            let bytes = std::slice::from_raw_parts(
                wide.as_ptr() as *const u8,
                wide.len() * size_of::<u16>(),
            );
            RegSetValueExW(key, RUN_VALUE, None, REG_SZ, Some(bytes))
        } else {
            RegDeleteValueW(key, RUN_VALUE)
        };

        let _ = RegCloseKey(key);
        if enabled && !result.is_ok() {
            bail!("could not write the startup registry value: {result:?}");
        }
        Ok(())
    }
}

fn visual_settings(config: &Config, accent: [u8; 3], width: i32) -> VisualSettings {
    let bar_count = match config.style {
        Style::Wave => audio::BANDS,
        Style::Spectrum => {
            if config.bar_count > 0 {
                config.bar_count as usize
            } else {
                ((width.max(40) / 12).clamp(32, 180)) as usize
            }
        }
    };

    VisualSettings {
        style: config.style,
        bar_count,
        sensitivity: config.sensitivity,
        opacity: config.opacity,
        max_height: config.max_height,
        line_width: config.line_width,
        color: accent,
        idle_line: config.idle_line,
        peaks: config.peaks,
        glow: config.glow,
        glow_intensity: config.glow_intensity,
        icon_opacity: if config.avoid_icons || config.cover_all {
            0.0
        } else {
            config.icon_opacity
        },
        rainbow: config.rainbow(),
    }
}

fn register_control_class(instance: HINSTANCE) -> Result<()> {
    let class = WNDCLASSEXW {
        cbSize: size_of::<WNDCLASSEXW>() as u32,
        style: CS_HREDRAW | CS_VREDRAW,
        lpfnWndProc: Some(control_proc),
        hInstance: instance,
        lpszClassName: CONTROL_CLASS,
        ..Default::default()
    };
    unsafe {
        if RegisterClassExW(&class) == 0 {
            let error = GetLastError();
            if error != ERROR_CLASS_ALREADY_EXISTS {
                bail!("could not register the window class: {error:?}");
            }
        }
    }
    Ok(())
}

unsafe extern "system" fn control_proc(
    hwnd: HWND,
    message: u32,
    wparam: WPARAM,
    lparam: LPARAM,
) -> LRESULT {
    if message == *TASKBAR_CREATED.get().unwrap_or(&0) {
        add_tray_icon(hwnd);
        return LRESULT(0);
    }

    match message {
        WM_HOTKEY => {
            match wparam.0 as i32 {
                HOTKEY_QUIT => PostQuitMessage(0),
                HOTKEY_PAUSE => toggle_pause(),
                HOTKEY_RELOAD => {
                    RELOAD.store(true, Ordering::Relaxed);
                }
                _ => {}
            }
            LRESULT(0)
        }
        TRAY_MESSAGE => {
            match (lparam.0 as u32) & 0xffff {
                WM_RBUTTONUP | WM_CONTEXTMENU => show_tray_menu(hwnd),
                WM_LBUTTONDBLCLK => toggle_pause(),
                _ => {}
            }
            LRESULT(0)
        }
        WM_DESTROY => {
            PostQuitMessage(0);
            LRESULT(0)
        }
        _ => DefWindowProcW(hwnd, message, wparam, lparam),
    }
}

fn toggle_pause() {
    let paused = !PAUSED.load(Ordering::Relaxed);
    PAUSED.store(paused, Ordering::Relaxed);
    log(if paused { "paused" } else { "resumed" });
}

unsafe fn show_tray_menu(hwnd: HWND) {
    const PRESETS: [(PCWSTR, &str); 9] = [
        (w!("Windows accent"), "auto"),
        (w!("Cyan"), "#4CC2FF"),
        (w!("Blue"), "#3B82F6"),
        (w!("Purple"), "#A855F7"),
        (w!("Pink"), "#FF5C8A"),
        (w!("Green"), "#22C55E"),
        (w!("Orange"), "#F59E0B"),
        (w!("White"), "#F5F7FA"),
        (w!("Rainbow (RGB)"), "rainbow"),
    ];
    const FPS_OPTIONS: [(&str, u32); 4] = [
        ("15 fps", 15),
        ("30 fps", 30),
        ("60 fps", 60),
        ("Native", 0),
    ];
    const ICON_LEVELS: [(&str, f32); 5] = [
        ("None", 0.0),
        ("Light", 0.25),
        ("Medium", 0.50),
        ("Strong", 0.75),
        ("Full", 1.00),
    ];
    const LINE_LEVELS: [(&str, f32); 5] = [
        ("Thin", 0.6),
        ("Normal", 1.0),
        ("Thick", 1.6),
        ("Heavy", 2.4),
        ("Maximum", 3.2),
    ];
    const GLOW_LEVELS: [(&str, bool, f32); 5] = [
        ("Off", false, 0.0),
        ("Low", true, 0.5),
        ("Medium", true, 1.0),
        ("High", true, 1.5),
        ("Maximum", true, 2.0),
    ];

    let menu = match CreatePopupMenu() {
        Ok(menu) => menu,
        Err(_) => return,
    };

    let devices = audio::list_output_devices();
    let selected_device = CURRENT_AUDIO.lock().ok().and_then(|guard| guard.clone());
    let apps = audio::list_app_sources();
    let selected_app = CURRENT_APP.lock().ok().and_then(|guard| guard.clone());
    let selected_color = CURRENT_COLOR
        .lock()
        .ok()
        .map(|guard| guard.clone())
        .unwrap_or_default();
    let live = CONFIG_PATH
        .get()
        .and_then(|path| config::load(path).ok())
        .unwrap_or_default();

    let _ = AppendMenuW(menu, MF_STRING, ID_RELOAD, w!("Reload config"));
    let _ = AppendMenuW(
        menu,
        MF_STRING,
        ID_PAUSE,
        if PAUSED.load(Ordering::Relaxed) {
            w!("Resume visualizer")
        } else {
            w!("Pause visualizer")
        },
    );

    let update_status = update::status();
    let update_label = match &update_status {
        UpdateStatus::Checking => "Checking for updates...".to_string(),
        UpdateStatus::UpToDate => "Up to date".to_string(),
        UpdateStatus::Downloaded(version) => format!("Update {version} ready"),
        _ => "Check for updates".to_string(),
    };
    let update_label: Vec<u16> = update_label.encode_utf16().chain([0]).collect();
    let update_flags = if update::is_checking() {
        MF_STRING | MF_GRAYED
    } else {
        MF_STRING
    };
    let _ = AppendMenuW(
        menu,
        update_flags,
        ID_UPDATE_CHECK,
        PCWSTR(update_label.as_ptr()),
    );
    if let UpdateStatus::Downloaded(version) = &update_status {
        let label = format!("Restart to update to {version}");
        let label: Vec<u16> = label.encode_utf16().chain([0]).collect();
        let _ = AppendMenuW(menu, MF_STRING, ID_UPDATE_RESTART, PCWSTR(label.as_ptr()));
    }

    if let Ok(settings_menu) = CreatePopupMenu() {
        if let Ok(fps_menu) = CreatePopupMenu() {
            for (index, (label, value)) in FPS_OPTIONS.iter().enumerate() {
                let wide: Vec<u16> = label.encode_utf16().chain([0]).collect();
                let _ = AppendMenuW(
                    fps_menu,
                    if live.fps == *value {
                        MF_STRING | MF_CHECKED
                    } else {
                        MF_STRING
                    },
                    ID_FPS_BASE + index,
                    PCWSTR(wide.as_ptr()),
                );
            }
            let _ = AppendMenuW(
                settings_menu,
                MF_POPUP,
                fps_menu.0 as usize,
                w!("Frame rate"),
            );
        }

        if let Ok(coverage_menu) = CreatePopupMenu() {
            let _ = AppendMenuW(
                coverage_menu,
                if live.avoid_icons && !live.cover_all {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_ICON_AVOID,
                w!("Clear of icons"),
            );
            let _ = AppendMenuW(
                coverage_menu,
                if !live.avoid_icons && !live.cover_all {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_ICON_BEHIND,
                w!("Behind icons"),
            );
            let _ = AppendMenuW(
                coverage_menu,
                if live.cover_all {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_ICON_OVER,
                w!("Over everything"),
            );
            let _ = AppendMenuW(
                settings_menu,
                MF_POPUP,
                coverage_menu.0 as usize,
                w!("Icon coverage"),
            );
        }

        if let Ok(under_menu) = CreatePopupMenu() {
            for (index, (label, value)) in ICON_LEVELS.iter().enumerate() {
                let wide: Vec<u16> = label.encode_utf16().chain([0]).collect();
                let _ = AppendMenuW(
                    under_menu,
                    if (live.icon_opacity - *value).abs() < 0.02 {
                        MF_STRING | MF_CHECKED
                    } else {
                        MF_STRING
                    },
                    ID_ICON_OPACITY_BASE + index,
                    PCWSTR(wide.as_ptr()),
                );
            }
            let _ = AppendMenuW(
                settings_menu,
                MF_POPUP,
                under_menu.0 as usize,
                w!("Behind-icon visibility"),
            );
        }

        if let Ok(line_menu) = CreatePopupMenu() {
            for (index, (label, value)) in LINE_LEVELS.iter().enumerate() {
                let wide: Vec<u16> = label.encode_utf16().chain([0]).collect();
                let _ = AppendMenuW(
                    line_menu,
                    if (live.line_width - *value).abs() < 0.02 {
                        MF_STRING | MF_CHECKED
                    } else {
                        MF_STRING
                    },
                    ID_LINE_WIDTH_BASE + index,
                    PCWSTR(wide.as_ptr()),
                );
            }
            let _ = AppendMenuW(
                settings_menu,
                MF_POPUP,
                line_menu.0 as usize,
                w!("Line thickness"),
            );
        }

        if let Ok(glow_menu) = CreatePopupMenu() {
            for (index, (label, on, value)) in GLOW_LEVELS.iter().enumerate() {
                let checked = if *on {
                    live.glow && (live.glow_intensity - *value).abs() < 0.03
                } else {
                    !live.glow
                };
                let wide: Vec<u16> = label.encode_utf16().chain([0]).collect();
                let _ = AppendMenuW(
                    glow_menu,
                    if checked {
                        MF_STRING | MF_CHECKED
                    } else {
                        MF_STRING
                    },
                    ID_GLOW_BASE + index,
                    PCWSTR(wide.as_ptr()),
                );
            }
            let _ = AppendMenuW(settings_menu, MF_POPUP, glow_menu.0 as usize, w!("Glow"));
        }

        let _ = AppendMenuW(settings_menu, MF_SEPARATOR, 0, PCWSTR::null());
        let _ = AppendMenuW(
            settings_menu,
            if live.show_in_fullscreen {
                MF_STRING | MF_CHECKED
            } else {
                MF_STRING
            },
            ID_FULLSCREEN,
            w!("Show when taskbar hidden"),
        );
        let _ = AppendMenuW(
            settings_menu,
            if STARTUP_ACTIVE.load(Ordering::Relaxed) {
                MF_STRING | MF_CHECKED
            } else {
                MF_STRING
            },
            ID_STARTUP,
            w!("Launch on startup"),
        );
        let _ = AppendMenuW(settings_menu, MF_SEPARATOR, 0, PCWSTR::null());
        let _ = AppendMenuW(
            settings_menu,
            MF_STRING,
            ID_RESET_CONFIG,
            w!("Reset config to defaults"),
        );
        let _ = AppendMenuW(menu, MF_POPUP, settings_menu.0 as usize, w!("Settings"));
    }

    let _ = AppendMenuW(menu, MF_SEPARATOR, 0, PCWSTR::null());

    if let Ok(source_menu) = CreatePopupMenu() {
        let _ = AppendMenuW(
            source_menu,
            if selected_app.is_none() {
                MF_STRING | MF_CHECKED
            } else {
                MF_STRING
            },
            ID_APP_DESKTOP,
            w!("Desktop (all audio)"),
        );
        let _ = AppendMenuW(source_menu, MF_SEPARATOR, 0, PCWSTR::null());

        for (index, app) in apps.iter().enumerate() {
            let label = app.name.replace('&', "&&");
            let label: Vec<u16> = label.encode_utf16().chain([0]).collect();
            let checked = selected_app.as_deref() == Some(app.exe.as_str());
            let _ = AppendMenuW(
                source_menu,
                if checked {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_APP_BASE + index,
                PCWSTR(label.as_ptr()),
            );
        }

        if apps.is_empty() {
            let _ = AppendMenuW(
                source_menu,
                MF_STRING | MF_GRAYED,
                0,
                w!("No apps are playing audio"),
            );
        }

        let _ = AppendMenuW(menu, MF_POPUP, source_menu.0 as usize, w!("Audio source"));
    }

    if let Ok(audio_menu) = CreatePopupMenu() {
        let _ = AppendMenuW(
            audio_menu,
            if selected_device.is_none() {
                MF_STRING | MF_CHECKED
            } else {
                MF_STRING
            },
            ID_AUDIO_DEFAULT,
            w!("Default output device"),
        );
        let _ = AppendMenuW(audio_menu, MF_SEPARATOR, 0, PCWSTR::null());

        for (index, device) in devices.iter().enumerate() {
            let mut label = if device.is_default {
                format!("{} (default)", device.name)
            } else {
                device.name.clone()
            };
            label = label.replace('&', "&&");
            let label: Vec<u16> = label.encode_utf16().chain([0]).collect();
            let checked = selected_device.as_deref() == Some(device.id.as_str());
            let _ = AppendMenuW(
                audio_menu,
                if checked {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_AUDIO_BASE + index,
                PCWSTR(label.as_ptr()),
            );
        }

        let _ = AppendMenuW(menu, MF_POPUP, audio_menu.0 as usize, w!("Output device"));
    }

    if let Ok(color_menu) = CreatePopupMenu() {
        let is_rainbow = selected_color.eq_ignore_ascii_case("rainbow")
            || selected_color.eq_ignore_ascii_case("rgb");
        for (index, (label, value)) in PRESETS.iter().enumerate() {
            let checked = if value.eq_ignore_ascii_case("rainbow") {
                is_rainbow
            } else {
                selected_color.eq_ignore_ascii_case(value)
            };
            let _ = AppendMenuW(
                color_menu,
                if checked {
                    MF_STRING | MF_CHECKED
                } else {
                    MF_STRING
                },
                ID_COLOR_BASE + index,
                *label,
            );
        }
        let custom = !selected_color.eq_ignore_ascii_case("auto")
            && !is_rainbow
            && !PRESETS
                .iter()
                .any(|(_, value)| selected_color.eq_ignore_ascii_case(value))
            && !live
                .custom_colors
                .iter()
                .any(|value| selected_color.eq_ignore_ascii_case(value));
        let _ = AppendMenuW(color_menu, MF_SEPARATOR, 0, PCWSTR::null());
        let _ = AppendMenuW(
            color_menu,
            if custom {
                MF_STRING | MF_CHECKED
            } else {
                MF_STRING
            },
            ID_COLOR_CUSTOM,
            w!("Custom..."),
        );

        if !live.custom_colors.is_empty() {
            let _ = AppendMenuW(color_menu, MF_SEPARATOR, 0, PCWSTR::null());
            for (index, color) in live.custom_colors.iter().enumerate() {
                let wide: Vec<u16> = color.encode_utf16().chain([0]).collect();
                let _ = AppendMenuW(
                    color_menu,
                    if selected_color.eq_ignore_ascii_case(color) {
                        MF_STRING | MF_CHECKED
                    } else {
                        MF_STRING
                    },
                    ID_CUSTOM_COLOR_BASE + index,
                    PCWSTR(wide.as_ptr()),
                );
            }
            if let Ok(remove_menu) = CreatePopupMenu() {
                for (index, color) in live.custom_colors.iter().enumerate() {
                    let label = format!("× {color}");
                    let wide: Vec<u16> = label.encode_utf16().chain([0]).collect();
                    let _ = AppendMenuW(
                        remove_menu,
                        MF_STRING,
                        ID_CUSTOM_COLOR_DELETE_BASE + index,
                        PCWSTR(wide.as_ptr()),
                    );
                }
                let _ = AppendMenuW(
                    color_menu,
                    MF_POPUP,
                    remove_menu.0 as usize,
                    w!("Remove custom colour"),
                );
            }
        }
        let _ = AppendMenuW(menu, MF_POPUP, color_menu.0 as usize, w!("Colour"));
    }

    let _ = AppendMenuW(menu, MF_SEPARATOR, 0, PCWSTR::null());
    let _ = AppendMenuW(menu, MF_STRING, ID_CONFIG, w!("Open config file"));
    let _ = AppendMenuW(menu, MF_SEPARATOR, 0, PCWSTR::null());
    let _ = AppendMenuW(menu, MF_STRING, ID_EXIT, w!("Exit"));

    let mut point = POINT::default();
    if GetCursorPos(&mut point).is_err() {
        let _ = DestroyMenu(menu);
        return;
    }

    let _ = SetForegroundWindow(hwnd);
    let command = TrackPopupMenu(
        menu,
        TPM_RETURNCMD | TPM_RIGHTBUTTON,
        point.x,
        point.y,
        None,
        hwnd,
        None,
    )
    .0 as usize;
    let _ = DestroyMenu(menu);
    let _ = PostMessageW(Some(hwnd), WM_NULL, WPARAM(0), LPARAM(0));

    match command {
        ID_RELOAD => {
            RELOAD.store(true, Ordering::Relaxed);
        }
        ID_PAUSE => toggle_pause(),
        ID_UPDATE_CHECK => {
            if live.effective_update_url().trim().is_empty() {
                balloon(
                    hwnd,
                    "Updates not configured",
                    "Set update_url in config.toml to your GitHub repository URL.",
                );
            } else {
                update::spawn_check(live.effective_update_url().to_string(), true);
            }
        }
        ID_UPDATE_RESTART => {
            RESTART_AFTER_UPDATE.store(true, Ordering::Relaxed);
            PostQuitMessage(0);
        }
        ID_AUDIO_DEFAULT => {
            if let Ok(mut guard) = PENDING_AUDIO.lock() {
                *guard = Some(AudioChoice::Default);
            }
        }
        ID_APP_DESKTOP => {
            if let Ok(mut guard) = PENDING_APP.lock() {
                *guard = Some(AppChoice::Desktop);
            }
        }
        ID_COLOR_CUSTOM => choose_custom_color(),
        ID_RESET_CONFIG => {
            let answer = MessageBoxW(
                Some(hwnd),
                w!("Reset all settings to defaults?"),
                w!("Taskbar Visualizer"),
                MB_YESNO | MB_ICONQUESTION,
            );
            if answer == IDYES {
                if let Some(path) = CONFIG_PATH.get() {
                    match std::fs::write(path, config::DEFAULT_TOML) {
                        Ok(()) => {
                            log("config reset to defaults");
                            RELOAD.store(true, Ordering::Relaxed);
                        }
                        Err(error) => log(&format!("could not reset config: {error:#}")),
                    }
                }
            }
        }
        ID_CONFIG => {
            if let Some(path) = CONFIG_PATH.get() {
                let mut wide: Vec<u16> = path.as_os_str().encode_wide().collect();
                wide.push(0);
                ShellExecuteW(
                    None,
                    w!("open"),
                    PCWSTR(wide.as_ptr()),
                    PCWSTR::null(),
                    PCWSTR::null(),
                    SW_SHOWNORMAL,
                );
            }
        }
        ID_EXIT => PostQuitMessage(0),
        _ if command >= ID_AUDIO_BASE && command < ID_AUDIO_BASE + devices.len() => {
            let device = &devices[command - ID_AUDIO_BASE];
            if let Ok(mut guard) = PENDING_AUDIO.lock() {
                *guard = Some(AudioChoice::Device(device.id.clone()));
            }
        }
        _ if command >= ID_APP_BASE && command < ID_APP_BASE + apps.len() => {
            let app = &apps[command - ID_APP_BASE];
            if let Ok(mut guard) = PENDING_APP.lock() {
                *guard = Some(AppChoice::App {
                    exe: app.exe.clone(),
                    name: app.name.clone(),
                    pid: app.pid,
                });
            }
        }
        _ if command >= ID_COLOR_BASE && command < ID_COLOR_BASE + PRESETS.len() => {
            let color = PRESETS[command - ID_COLOR_BASE].1.to_string();
            if let Ok(mut guard) = PENDING_COLOR.lock() {
                *guard = Some(color);
            }
        }
        _ if command >= ID_CUSTOM_COLOR_BASE
            && command < ID_CUSTOM_COLOR_BASE + live.custom_colors.len() =>
        {
            let color = live.custom_colors[command - ID_CUSTOM_COLOR_BASE].clone();
            if let Ok(mut guard) = PENDING_COLOR.lock() {
                *guard = Some(color);
            }
        }
        _ if command >= ID_CUSTOM_COLOR_DELETE_BASE
            && command < ID_CUSTOM_COLOR_DELETE_BASE + live.custom_colors.len() =>
        {
            let color = live.custom_colors[command - ID_CUSTOM_COLOR_DELETE_BASE].clone();
            let message = format!("Remove custom colour {color}?");
            let message: Vec<u16> = message.encode_utf16().chain([0]).collect();
            let answer = MessageBoxW(
                Some(hwnd),
                PCWSTR(message.as_ptr()),
                w!("Taskbar Visualizer"),
                MB_YESNO | MB_ICONQUESTION,
            );
            if answer == IDYES {
                if let Ok(mut guard) = PENDING_DELETE_COLOR.lock() {
                    *guard = Some(color);
                }
            }
        }
        _ if command >= ID_FPS_BASE && command < ID_FPS_BASE + FPS_OPTIONS.len() => {
            if let Ok(mut guard) = PENDING_FPS.lock() {
                *guard = Some(FPS_OPTIONS[command - ID_FPS_BASE].1);
            }
        }
        ID_ICON_AVOID => {
            if let Ok(mut guard) = PENDING_AVOID_ICONS.lock() {
                *guard = Some(true);
            }
            if let Ok(mut guard) = PENDING_COVER_ALL.lock() {
                *guard = Some(false);
            }
        }
        ID_ICON_BEHIND => {
            if let Ok(mut guard) = PENDING_AVOID_ICONS.lock() {
                *guard = Some(false);
            }
            if let Ok(mut guard) = PENDING_COVER_ALL.lock() {
                *guard = Some(false);
            }
        }
        ID_ICON_OVER => {
            if let Ok(mut guard) = PENDING_COVER_ALL.lock() {
                *guard = Some(true);
            }
        }
        _ if command >= ID_ICON_OPACITY_BASE
            && command < ID_ICON_OPACITY_BASE + ICON_LEVELS.len() =>
        {
            if let Ok(mut guard) = PENDING_ICON_OPACITY.lock() {
                *guard = Some(ICON_LEVELS[command - ID_ICON_OPACITY_BASE].1);
            }
        }
        _ if command >= ID_LINE_WIDTH_BASE && command < ID_LINE_WIDTH_BASE + LINE_LEVELS.len() => {
            if let Ok(mut guard) = PENDING_LINE_WIDTH.lock() {
                *guard = Some(LINE_LEVELS[command - ID_LINE_WIDTH_BASE].1);
            }
        }
        _ if command >= ID_GLOW_BASE && command < ID_GLOW_BASE + GLOW_LEVELS.len() => {
            let (_, on, intensity) = GLOW_LEVELS[command - ID_GLOW_BASE];
            if let Ok(mut guard) = PENDING_GLOW.lock() {
                *guard = Some((on, intensity));
            }
        }
        ID_FULLSCREEN => {
            if let Ok(mut guard) = PENDING_FULLSCREEN.lock() {
                *guard = Some(!live.show_in_fullscreen);
            }
        }
        ID_STARTUP => {
            if let Ok(mut guard) = PENDING_STARTUP.lock() {
                *guard = Some(!STARTUP_ACTIVE.load(Ordering::Relaxed));
            }
        }
        _ => {}
    }
}

unsafe fn choose_custom_color() {
    let current = CURRENT_COLOR
        .lock()
        .ok()
        .map(|guard| guard.clone())
        .unwrap_or_default();
    let rgb = config::parse_color(&current).unwrap_or_else(config::accent_color);
    let mut custom = [COLORREF(0x00FF_FFFF); 16];
    // Seed the picker's custom swatches with the colours saved in the menu.
    if let Some(path) = CONFIG_PATH.get() {
        if let Ok(saved) = config::load(path) {
            for (slot, color) in custom.iter_mut().zip(saved.custom_colors.iter()) {
                if let Some(rgb) = config::parse_color(color) {
                    *slot = COLORREF(
                        (rgb[0] as u32) | ((rgb[1] as u32) << 8) | ((rgb[2] as u32) << 16),
                    );
                }
            }
        }
    }

    let mut chooser = CHOOSECOLORW {
        lStructSize: size_of::<CHOOSECOLORW>() as u32,
        rgbResult: COLORREF((rgb[0] as u32) | ((rgb[1] as u32) << 8) | ((rgb[2] as u32) << 16)),
        lpCustColors: custom.as_mut_ptr(),
        Flags: CC_FULLOPEN | CC_RGBINIT,
        ..Default::default()
    };

    if ChooseColorW(&mut chooser).as_bool() {
        let value = chooser.rgbResult.0;
        let color = format!(
            "#{:02X}{:02X}{:02X}",
            value & 0xff,
            (value >> 8) & 0xff,
            (value >> 16) & 0xff
        );
        if let Ok(mut guard) = PENDING_COLOR.lock() {
            *guard = Some(color);
        }
        SAVE_CUSTOM_COLOR.store(true, Ordering::Relaxed);
    }
}

fn add_tray_icon(hwnd: HWND) {
    let mut data = NOTIFYICONDATAW::default();
    data.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
    data.hWnd = hwnd;
    data.uID = 1;
    data.uFlags = NIF_MESSAGE | NIF_ICON | NIF_TIP;
    data.uCallbackMessage = TRAY_MESSAGE;
    data.hIcon = unsafe {
        let module = GetModuleHandleW(None).unwrap_or_default();
        let instance = HINSTANCE(module.0);
        LoadIconW(Some(instance), PCWSTR(1 as *const u16))
            .or_else(|_| LoadIconW(None, IDI_APPLICATION))
            .unwrap_or_default()
    };

    let tip: Vec<u16> = "Taskbar Visualizer".encode_utf16().collect();
    let count = tip.len().min(data.szTip.len() - 1);
    data.szTip[..count].copy_from_slice(&tip[..count]);

    unsafe {
        let _ = Shell_NotifyIconW(NIM_ADD, &data);
    }
}

fn set_tray_tooltip(hwnd: HWND, text: &str) {
    let mut data = NOTIFYICONDATAW::default();
    data.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
    data.hWnd = hwnd;
    data.uID = 1;
    data.uFlags = NIF_TIP;
    let wide: Vec<u16> = text.encode_utf16().collect();
    let count = wide.len().min(data.szTip.len() - 1);
    data.szTip[..count].copy_from_slice(&wide[..count]);
    unsafe {
        let _ = Shell_NotifyIconW(NIM_MODIFY, &data);
    }
}

fn notify_update(hwnd: HWND) {
    match update::status() {
        update::UpdateStatus::Downloaded(version) => balloon(
            hwnd,
            "Update ready",
            &format!("Taskbar Visualizer {version} is ready. Restart from the tray menu."),
        ),
        update::UpdateStatus::UpToDate => {
            balloon(hwnd, "Taskbar Visualizer", "You are up to date.");
        }
        update::UpdateStatus::Failed(error) => {
            balloon(hwnd, "Update check failed", &error);
        }
        _ => {}
    }
}

fn balloon(hwnd: HWND, title: &str, text: &str) {
    let mut data = NOTIFYICONDATAW::default();
    data.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
    data.hWnd = hwnd;
    data.uID = 1;
    data.uFlags = NIF_INFO;
    data.dwInfoFlags = NIIF_INFO;

    let title: Vec<u16> = title.encode_utf16().collect();
    let count = title.len().min(data.szInfoTitle.len() - 1);
    data.szInfoTitle[..count].copy_from_slice(&title[..count]);

    let text: Vec<u16> = text.encode_utf16().collect();
    let count = text.len().min(data.szInfo.len() - 1);
    data.szInfo[..count].copy_from_slice(&text[..count]);

    unsafe {
        let _ = Shell_NotifyIconW(NIM_MODIFY, &data);
    }
}

unsafe fn remove_tray_icon(hwnd: HWND) {
    let mut data = NOTIFYICONDATAW::default();
    data.cbSize = size_of::<NOTIFYICONDATAW>() as u32;
    data.hWnd = hwnd;
    data.uID = 1;
    let _ = Shell_NotifyIconW(NIM_DELETE, &data);
}

fn foreground_description() -> String {
    unsafe {
        let hwnd = GetForegroundWindow();
        if hwnd.is_invalid() {
            return "no foreground window".to_string();
        }
        let mut class = [0u16; 128];
        let class_len = GetClassNameW(hwnd, &mut class).max(0) as usize;
        let mut title = [0u16; 256];
        let title_len = GetWindowTextW(hwnd, &mut title).max(0) as usize;
        let mut rect = RECT::default();
        let _ = GetWindowRect(hwnd, &mut rect);
        format!(
            "class={:?} title={:?} rect={},{},{},{}",
            String::from_utf16_lossy(&class[..class_len]),
            String::from_utf16_lossy(&title[..title_len]),
            rect.left,
            rect.top,
            rect.right,
            rect.bottom
        )
    }
}

fn foreground_is_fullscreen() -> bool {
    unsafe {
        let foreground = GetForegroundWindow();
        if foreground.is_invalid() || IsIconic(foreground).as_bool() {
            return false;
        }

        // The Start menu, Search, the action centre and other shell surfaces
        // are full-screen hosts. They are not fullscreen apps, and hiding the
        // visualizer for them makes it look like it randomly vanished.
        let mut class = [0u16; 128];
        let class_len = GetClassNameW(foreground, &mut class).max(0) as usize;
        let class = String::from_utf16_lossy(&class[..class_len]);
        if matches!(
            class.as_str(),
            "Windows.UI.Core.CoreWindow"
                | "XamlExplorerHostIslandWindow"
                | "MultitaskingViewFrame"
                | "TaskSwitcherWnd"
                | "ForegroundStaging"
                | "Shell_TrayWnd"
                | "Shell_SecondaryTrayWnd"
                | "Progman"
                | "WorkerW"
                | "TaskListThumbnailWnd"
        ) {
            return false;
        }

        // Shell overlays and tool windows are never the fullscreen app we want
        // to step out of the way for.
        let ex_style = GetWindowLongW(foreground, GWL_EXSTYLE) as u32;
        if ex_style & (WS_EX_TOOLWINDOW.0 | WS_EX_NOACTIVATE.0) != 0 {
            return false;
        }

        let mut rect = RECT::default();
        if GetWindowRect(foreground, &mut rect).is_err() {
            return false;
        }
        let monitor = MonitorFromWindow(foreground, MONITOR_DEFAULTTONEAREST);
        let mut info = MONITORINFO {
            cbSize: size_of::<MONITORINFO>() as u32,
            ..Default::default()
        };
        if !GetMonitorInfoW(monitor, &mut info).as_bool() {
            return false;
        }
        let bounds = info.rcMonitor;
        rect.left <= bounds.left
            && rect.top <= bounds.top
            && rect.right >= bounds.right
            && rect.bottom >= bounds.bottom
    }
}

/// A pleasing synthetic spectrum used by `--demo` so the visuals can be
/// checked without playing any audio.
fn demo_waveform(time: f32) -> Vec<f32> {
    use std::f32::consts::TAU;

    let beat = (time * TAU * 1.7).sin().max(0.0).powf(4.0);
    let mut waveform = vec![0.0f32; audio::WAVEFORM_SAMPLES];
    for (index, sample) in waveform.iter_mut().enumerate() {
        let t = time + index as f32 / 48_000.0;
        let mut value = (t * TAU * 55.0).sin() * 0.55 * (0.35 + 0.65 * beat);
        value += (t * TAU * 110.0 + 0.4).sin() * 0.20;
        value += (t * TAU * 440.0 + 1.1).sin() * 0.12;
        value += (t * TAU * 1_800.0 + 2.0).sin() * 0.06;
        *sample = value.clamp(-1.0, 1.0);
    }
    waveform
}

fn demo_bands(time: f32) -> Vec<f32> {
    use std::f32::consts::TAU;

    let mut bands = vec![0.0f32; audio::BANDS];
    let beat = (time * TAU * 1.7).sin().max(0.0).powf(5.0);
    let sweep = (time * 0.17).fract();

    for (index, band) in bands.iter_mut().enumerate() {
        let x = index as f32 / (audio::BANDS - 1) as f32;
        let wobble = (time * 1.9 + x * 12.0).sin() * 0.5 + 0.5;
        let bass = beat * (1.0 - x).powf(5.0) * 0.95;
        let middle = (-(x - 0.42).abs() * 11.0).exp() * wobble * 0.28;
        let lead = (-(x - sweep).abs() * 22.0).exp() * 0.55;
        let air = x.powf(2.4) * ((time * 7.0 + x * 44.0).sin() * 0.5 + 0.5) * 0.24;
        *band = (0.015 + bass + middle + lead + air).clamp(0.0, 1.0);
    }
    bands
}

pub fn log(message: &str) {
    if cfg!(debug_assertions) {
        eprintln!("[taskbar-visualizer] {message}");
    }

    let _guard = match LOG_LOCK.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    };
    let Some(dir) = config::data_dir() else {
        return;
    };
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join("log.txt");
    let timestamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|duration| duration.as_secs())
        .unwrap_or(0);
    let line = format!("{timestamp} {message}\n");
    use std::io::Write;
    if let Ok(mut file) = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
    {
        let _ = file.write_all(line.as_bytes());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn custom_colors_are_normalised_and_saved() {
        let mut config = Config::default();

        assert!(remember_custom_color(&mut config, "#aabbcc"));
        assert_eq!(config.custom_colors, vec!["#AABBCC".to_string()]);

        // Built-in presets and non-hex values do not become custom entries.
        assert!(!remember_custom_color(&mut config, "#4CC2FF"));
        assert!(!remember_custom_color(&mut config, "auto"));

        // Re-picking an existing colour just moves it to the front.
        assert!(remember_custom_color(&mut config, "#aabbcc"));
        assert_eq!(config.custom_colors.len(), 1);

        assert!(forget_custom_color(&mut config, "#AABBCC"));
        assert!(config.custom_colors.is_empty());
        assert!(!forget_custom_color(&mut config, "#AABBCC"));

        let path = std::env::temp_dir().join(format!(
            "taskbar-visualizer-colors-{}.toml",
            std::process::id()
        ));
        std::fs::write(&path, "custom_colors = []\n").unwrap();
        save_custom_colors(&path, &["#112233".to_string(), "#445566".to_string()]);
        let text = std::fs::read_to_string(&path).unwrap();
        assert!(text.contains("custom_colors = [\"#112233\", \"#445566\"]"));
        let _ = std::fs::remove_file(path);
    }
}
