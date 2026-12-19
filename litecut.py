#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
LiteCut — простой и лёгкий редактор для нарезки видео.

Только то, что нужно для нарезки: импорт, предпросмотр со звуком, таймлайн,
разрезать / обрезать / удалить / переставить / дублировать клипы, громкость
и экспорт. Без ИИ-функций и без сторонних библиотек: стандартный Python
(tkinter) + ffmpeg.

Запуск:  python litecut.py      (или двойной щелчок по LiteCut.bat)
"""
from __future__ import annotations

import array
import collections
import concurrent.futures
import glob
import json
import logging
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import uuid
from fractions import Fraction
from tkinter import filedialog, messagebox, ttk
from tkinter import font as tkfont

APP = "LiteCut"
VERSION = "1.0"
IS_WIN = os.name == "nt"
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0) if IS_WIN else 0
if IS_WIN:
    DATA_DIR = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"), APP)
else:
    DATA_DIR = os.path.join(os.path.expanduser("~"), ".litecut")
AUTOSAVE_PATH = os.path.join(DATA_DIR, "autosave.lcut")
SETTINGS_PATH = os.path.join(DATA_DIR, "settings.json")

MIN_CLIP = 0.1            # минимальная длина клипа, с
MAX_PPS = 400.0           # максимальный масштаб таймлайна, пикселей в секунду
PEAKS_PER_SEC = 50        # точность волны звука на таймлайне
AUDIO_RATE = 48000
AUDIO_BPS = 4             # 16 бит × 2 канала
PREVIEW_AREA = 960 * 540  # предел размера кадра в окне предпросмотра

VIDEO_TYPES = [
    ("Видео", "*.mp4 *.mov *.m4v *.mkv *.webm *.avi *.wmv *.flv *.mts *.m2ts *.ts *.3gp *.mpg *.mpeg *.ogv"),
    ("Аудио", "*.mp3 *.wav *.m4a *.aac *.flac *.ogg *.opus"),
    ("Все файлы", "*.*"),
]
RATIOS = [
    ("16:9", "16:9 — широкий"),
    ("9:16", "9:16 — вертикальный"),
    ("1:1", "1:1 — квадрат"),
    ("4:3", "4:3 — классический"),
    ("source", "Как у видео"),
]

log = logging.getLogger(APP)

C = {
    "bg": "#111217", "panel": "#191a20", "panel2": "#23242c", "panel3": "#2e2f39", "line": "#30313b",
    "text": "#ececf1", "dim": "#a3a4b3", "faint": "#6d6e7d", "accent": "#7c5cff", "accent_hi": "#9479ff",
    "danger": "#ff5c6c", "track": "#15161b", "ruler": "#17181e", "clip": "#2a2550", "clip_line": "#45407a",
    "wave": "#a99bff", "wave_mute": "#4d4e5f", "preview": "#0b0b0e", "warn": "#3a2c12", "warn_text": "#ffd27a",
    "playhead": "#ffffff", "white": "#ffffff",
}
F: dict = {}
UI_SCALE = 1.0

# Значки из шрифта Segoe Fluent Icons / Segoe MDL2 Assets (есть в Windows 10/11);
# второе значение — запасной символ, если шрифта нет.
ICONS = {
    "play": ("\uE768", "▶"), "pause": ("\uE769", "❚❚"), "prev": ("\uE892", "⏮"), "next": ("\uE893", "⏭"),
    "cut": ("\uE8C6", "✂"), "delete": ("\uE74D", "✕"), "undo": ("\uE7A7", "↶"), "redo": ("\uE7A6", "↷"),
    "add": ("\uE710", "+"), "import": ("\uE8B5", "⇩"), "export": ("\uE898", "⇧"), "volume": ("\uE767", "♪"),
    "mute": ("\uE74F", "×"), "zoomin": ("\uE8A3", "+"), "zoomout": ("\uE71F", "−"), "fit": ("\uE9A6", "↔"),
    "copy": ("\uE8C8", "⧉"), "menu": ("\uE700", "☰"), "video": ("\uE714", "▣"), "music": ("\uE8D6", "♪"),
    "trimstart": (None, "⇤"), "trimend": (None, "⇥"), "ratio": ("\uE7B5", "▭"), "warn": ("\uE7BA", "⚠"),
}


def px(n):
    """Пиксели с учётом масштаба экрана."""
    return int(round(n * UI_SCALE))


def icon_spec(name):
    glyph, fallback = ICONS.get(name, (None, "?"))
    if glyph and F.get("iconfam"):
        return glyph, F["icon"]
    return fallback, F["sym"]


# ---------------------------------------------------------------- утилиты

def clamp(v, lo, hi):
    return lo if v < lo else hi if v > hi else v


def fmt_time(t, cs=True):
    t = max(0.0, float(t or 0.0))
    total_cs = int(t * 100 + 1e-6)
    h, rem = divmod(total_cs, 360000)
    m, rem = divmod(rem, 6000)
    s, c = divmod(rem, 100)
    out = f"{h}:{m:02d}:{s:02d}" if h else f"{m:02d}:{s:02d}"
    return out + (f".{c:02d}" if cs else "")


def fmt_short(t):
    t = max(0.0, float(t or 0.0))
    if t < 10:
        return f"{t:.1f} с".replace(".", ",")
    m, s = divmod(int(round(t)), 60)
    h, m = divmod(m, 60)
    return f"{h}:{m:02d}:{s:02d}" if h else f"{m}:{s:02d}"


def fmt_fps(f):
    return f"{f:.2f}".rstrip("0").rstrip(".").replace(".", ",")


def to_float(v, default=0.0):
    try:
        f = float(v)
    except (TypeError, ValueError):
        return default
    return default if f != f or f in (float("inf"), float("-inf")) else f


def parse_rate(v):
    s = str(v or "")
    if "/" in s:
        n, _, d = s.partition("/")
        n, d = to_float(n), to_float(d)
        return n / d if d else 0.0
    return to_float(s)


def even(v):
    return max(2, int(round(v / 2.0)) * 2)


def new_uid():
    return uuid.uuid4().hex[:10]


def sanitize_filename(name, fallback="video"):
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "", str(name or "")).strip().strip(".")
    return name[:120] or fallback


def unique_path(path):
    if not os.path.exists(path):
        return path
    base, ext = os.path.splitext(path)
    for i in range(2, 10000):
        cand = f"{base} ({i}){ext}"
        if not os.path.exists(cand):
            return cand
    return f"{base} ({new_uid()}){ext}"


def videos_dir():
    """Папка «Видео» (учитывает перенос в OneDrive)."""
    if IS_WIN:
        try:
            import ctypes
            guid = (ctypes.c_ubyte * 16).from_buffer_copy(
                uuid.UUID("{18989B1D-99B5-455B-841C-AB7C74E4DDFC}").bytes_le)
            ptr = ctypes.c_wchar_p()
            if ctypes.windll.shell32.SHGetKnownFolderPath(ctypes.byref(guid), 0, None, ctypes.byref(ptr)) == 0:
                path = ptr.value
                ctypes.windll.ole32.CoTaskMemFree(ptr)
                if path and os.path.isdir(path):
                    return path
        except Exception:  # noqa: BLE001 — ниже есть запасной вариант
            pass
    for cand in (os.path.join(os.path.expanduser("~"), "Videos"), os.path.expanduser("~")):
        if os.path.isdir(cand):
            return cand
    return os.getcwd()


def write_json_atomic(path, data):
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    tmp = path + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
            f.flush()
            os.fsync(f.fileno())  # иначе при сбое питания файл может оказаться пустым
        os.replace(tmp, path)
    except BaseException:
        try:
            os.remove(tmp)
        except OSError:
            pass
        raise


_ELLIPSIS_CACHE: dict = {}


def ellipsize(text, font, max_w):
    key = (text, str(font), int(max_w))
    if key in _ELLIPSIS_CACHE:
        return _ELLIPSIS_CACHE[key]
    if max_w <= 0:
        res = ""
    elif font.measure(text) <= max_w:
        res = text
    else:
        lo, hi = 0, len(text)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if font.measure(text[:mid] + "…") <= max_w:
                lo = mid
            else:
                hi = mid - 1
        res = text[:lo] + "…" if lo else ""
    if len(_ELLIPSIS_CACHE) > 4000:
        _ELLIPSIS_CACHE.clear()
    _ELLIPSIS_CACHE[key] = res
    return res


def kill_proc(proc):
    if proc is not None and proc.poll() is None:
        try:
            proc.kill()
        except OSError:
            pass


def reveal_in_explorer(path):
    try:
        if IS_WIN:
            subprocess.Popen(f'explorer /select,"{os.path.normpath(path)}"')
        elif sys.platform == "darwin":
            subprocess.Popen(["open", "-R", path])
        else:
            subprocess.Popen(["xdg-open", os.path.dirname(path)])
    except OSError as e:
        log.warning("reveal: %s", e)


class Settings:
    def __init__(self):
        try:
            with open(SETTINGS_PATH, encoding="utf-8") as f:
                self.data = json.load(f)
            if not isinstance(self.data, dict):
                self.data = {}
        except (OSError, ValueError):
            self.data = {}

    def get(self, key, default=None):
        return self.data.get(key, default)

    def set(self, key, value):
        self.data[key] = value
        try:
            write_json_atomic(SETTINGS_PATH, self.data)
        except OSError as e:
            log.warning("settings: %s", e)


def existing_dir(path):
    return path if path and os.path.isdir(path) else None


# ------------------------------------------------------------------ ffmpeg

def find_tool(name):
    exe = name + (".exe" if IS_WIN else "")
    here = os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False) else __file__))
    cands = [os.path.join(here, "ffmpeg", "bin", exe), os.path.join(here, "ffmpeg", exe), os.path.join(here, exe)]
    found = shutil.which(name)
    if found:
        cands.append(found)
    if IS_WIN:
        local = os.environ.get("LOCALAPPDATA")
        if local:
            # winget обновляет PATH только для новых окон — ищем и напрямую
            cands.append(os.path.join(local, "Microsoft", "WinGet", "Links", exe))
            cands += sorted(glob.glob(os.path.join(local, "Microsoft", "WinGet", "Packages",
                                                   "*FFmpeg*", "*", "bin", exe)), reverse=True)
        for base in (os.environ.get("ProgramFiles"), os.environ.get("ProgramFiles(x86)"), "C:\\"):
            if base:
                cands.append(os.path.join(base, "ffmpeg", "bin", exe))
        cands.append(os.path.join(os.environ.get("ProgramData", "C:\\ProgramData"), "chocolatey", "bin", exe))
        cands.append(os.path.join(os.path.expanduser("~"), "scoop", "shims", exe))
    else:
        cands += [f"/opt/homebrew/bin/{name}", f"/usr/local/bin/{name}", f"/usr/bin/{name}"]
    return next((c for c in cands if c and os.path.isfile(c)), None)


def run_text(cmd, timeout=None):
    return subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=timeout, creationflags=NO_WINDOW, text=True, encoding="utf-8", errors="replace")


def _last_line(text):
    lines = [ln.strip() for ln in (text or "").splitlines() if ln.strip()]
    return lines[-1] if lines else ""


def probe_media(ffmpeg, ffprobe, path):
    """Читает длительность, размеры и дорожки файла. Ошибки — ValueError с понятным текстом."""
    path = os.path.abspath(path)
    if not os.path.isfile(path):
        raise ValueError("файл не найден")
    info = {
        "id": os.path.normcase(path), "path": path, "name": os.path.basename(path), "duration": 0.0,
        "hasVideo": False, "hasAudio": False, "vindex": 0, "aindex": 0, "width": 0, "height": 0,
        "fps": 0.0, "vcodec": "", "acodec": "", "container": "", "start": 0.0, "sar": False,
        "pix_fmt": "", "profile": "",
    }
    if ffprobe:
        r = run_text([ffprobe, "-v", "error", "-print_format", "json", "-show_format", "-show_streams", path],
                     timeout=90)
        if r.returncode != 0:
            raise ValueError(_last_line(r.stderr) or "не удалось прочитать файл")
        data = json.loads(r.stdout or "{}")
        fmt = data.get("format") or {}
        streams = data.get("streams") or []
        v = next((s for s in streams if s.get("codec_type") == "video"
                  and not (s.get("disposition") or {}).get("attached_pic")), None)
        a = next((s for s in streams if s.get("codec_type") == "audio"), None)
        info["container"] = fmt.get("format_name", "")
        info["start"] = to_float(fmt.get("start_time"))  # бывает и отрицательным (задержка кодека звука)
        info["duration"] = (to_float(fmt.get("duration")) or to_float(v and v.get("duration"))
                            or to_float(a and a.get("duration")))
        if v:
            w, h = int(v.get("width") or 0), int(v.get("height") or 0)
            try:
                sn, sd = (int(x) for x in str(v.get("sample_aspect_ratio") or "1:1").split(":"))
                if sn > 0 and sd > 0 and sn != sd:  # «растянутые» пиксели (HDV, DVD)
                    w = int(round(w * sn / sd))
                    info["sar"] = True
            except ValueError:
                pass
            rot = 0
            for side in v.get("side_data_list") or []:
                if "rotation" in side:
                    rot = int(round(to_float(side.get("rotation"))))
            if not rot:
                rot = int(to_float((v.get("tags") or {}).get("rotate")))
            if abs(rot) % 180 == 90:  # телефонное видео снято вертикально
                w, h = h, w
            info.update(hasVideo=True, vindex=int(v.get("index", 0)), width=w, height=h,
                        vcodec=v.get("codec_name", ""), pix_fmt=v.get("pix_fmt", ""),
                        profile=str(v.get("profile", "")),
                        fps=parse_rate(v.get("avg_frame_rate")) or parse_rate(v.get("r_frame_rate")))
        if a:
            info.update(hasAudio=True, aindex=int(a.get("index", 0)), acodec=a.get("codec_name", ""))
    else:
        r = run_text([ffmpeg, "-hide_banner", "-nostdin", "-i", path], timeout=90)
        txt = r.stderr
        m = re.search(r"Duration:\s*(\d+):(\d+):(\d+(?:\.\d+)?)", txt)
        if m:
            info["duration"] = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
        m = re.search(r"Input #0, (.+?), from", txt)
        info["container"] = m.group(1) if m else ""
        m = re.search(r"Duration:.*?start:\s*(-?[\d.]+)", txt)
        info["start"] = to_float(m.group(1)) if m else 0.0
        in_video = False
        for line in txt.splitlines():
            sm = re.search(r"Stream #0:(\d+)[^:]*: (Video|Audio|Data|Subtitle|Attachment): (\w+)(.*)", line)
            if not sm:
                rm = re.search(r"rotation of (-?[\d.]+) degrees", line)
                if in_video and rm and abs(int(round(to_float(rm.group(1))))) % 180 == 90:
                    info["width"], info["height"] = info["height"], info["width"]
                    in_video = False  # поворот учитываем один раз
                continue
            in_video = False
            idx, kind, codec, rest = int(sm.group(1)), sm.group(2), sm.group(3), sm.group(4)
            if kind == "Video" and not info["hasVideo"] and "attached pic" not in rest:
                size = re.search(r"\b(\d{2,5})x(\d{2,5})\b", rest)
                fps = re.search(r"([\d.]+) fps", rest)
                w, h = (int(size.group(1)), int(size.group(2))) if size else (0, 0)
                sar = re.search(r"\[SAR (\d+):(\d+)", rest)
                if sar and int(sar.group(1)) > 0 and int(sar.group(2)) > 0 and sar.group(1) != sar.group(2):
                    w = int(round(w * int(sar.group(1)) / int(sar.group(2))))
                    info["sar"] = True
                pix = re.match(r"\s*(?:\([^)]*\))?\s*(?:\([^)]*\))?\s*,\s*(\w+)", rest)
                info.update(hasVideo=True, vindex=idx, vcodec=codec, width=w, height=h,
                            pix_fmt=pix.group(1) if pix else "", fps=to_float(fps.group(1)) if fps else 0.0)
                in_video = True
            elif kind == "Audio" and not info["hasAudio"]:
                info.update(hasAudio=True, aindex=idx, acodec=codec)
    formats = set(str(info["container"]).split(","))
    if formats & {"image2", "png_pipe", "jpeg_pipe", "bmp_pipe", "webp_pipe", "gif", "tiff_pipe"}:
        raise ValueError("это изображение, а редактор работает с видео")
    if not info["hasVideo"] and not info["hasAudio"]:
        raise ValueError("нет ни видео, ни звука")
    if info["duration"] <= 0.05:
        raise ValueError("не удалось определить длительность")
    if not 0 < info["fps"] <= 240:
        info["fps"] = 30.0
    if info["hasVideo"] and (info["width"] <= 0 or info["height"] <= 0):
        info["width"], info["height"] = 1280, 720
    return info


def sar_fix(m):
    """Для «растянутых» пикселей сначала приводим кадр к квадратным, иначе картинка сплющится."""
    return "scale=trunc(iw*sar/2)*2:ih,setsar=1," if m.get("sar") else ""


def fit_filter(w, h, fast=False, m=None):
    flags = ":flags=fast_bilinear" if fast else ""
    return (sar_fix(m or {}) + f"scale={w}:{h}:force_original_aspect_ratio=decrease{flags},"
            f"pad={w}:{h}:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1")


def ss_arg(t):
    """Время для -ss с округлением вниз: иначе 9.96667 станет 9.967 и нужный кадр пропустится."""
    return f"{math.floor(max(0.0, t) * 1000 + 1e-6) / 1000:.3f}"


PREROLL = 3.0  # на сколько секунд раньше начинать чтение файлов с неточным поиском


def byte_seek(m):
    """MPEG-TS (.ts, .mts, .m2ts), MPEG-PS (.mpg, .vob), «голые» потоки: поиск в них идёт по байтам
    и часто попадает за нужный ключевой кадр, так что начало куска теряется."""
    c = m.get("container") or ""
    return any(k in c for k in ("mpeg", "h264", "hevc", "flv"))


def seek_plan(m, t, exact=False):
    """Значение -ss и сколько секунд отрезать фильтром после него.

    Для файлов с неточным поиском читаем на PREROLL секунд раньше и лишнее отрезаем фильтром trim —
    так первые кадры куска не теряются и картинка не обгоняет звук.
    """
    t = max(0.0, t)
    pre = min(t, PREROLL) if byte_seek(m) else 0.0
    ss = f"{t - pre:.6f}" if exact else ss_arg(t - pre)
    return ss, (t - float(ss) if pre > 0 else 0.0)


def vtrim(skip):
    if skip <= 0:
        return ""
    return f"trim=start={max(0.0, skip - 0.0005):.6f},setpts=PTS-{skip:.6f}/TB,"


def atrim_head(skip):
    if skip <= 0:
        return ""
    return f"atrim=start={skip:.6f},asetpts=PTS-{skip:.6f}/TB,"


def ppm_header(w, h):
    return f"P6 {w} {h} 255\n".encode("ascii")


def extract_frame(ffmpeg, m, t, w, h, accurate=False):
    """Один кадр в формате PPM (его умеет показывать tkinter без сторонних библиотек)."""
    if not ffmpeg or not m.get("hasVideo"):
        return None
    cmd = [ffmpeg, "-hide_banner", "-nostdin", "-v", "error"]
    if accurate:
        ss, skip = seek_plan(m, t)
    else:  # миниатюры: годится ближайший ключевой кадр
        cmd.append("-noaccurate_seek")
        ss, skip = ss_arg(t), 0.0
    cmd += ["-ss", ss, "-i", m["path"], "-map", f"0:{m['vindex']}", "-frames:v", "1",
            "-an", "-vf", vtrim(skip) + fit_filter(w, h, m=m), "-pix_fmt", "rgb24", "-f", "rawvideo", "-"]
    try:
        r = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           timeout=60, creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return None
    size = w * h * 3
    if len(r.stdout) < size:
        return None
    return ppm_header(w, h) + r.stdout[:size]


def extract_last_frame(ffmpeg, m, t, w, h, window=0.6):
    """Последний кадр до момента t — для самого конца файла, где кадра ровно в t уже нет."""
    if not ffmpeg or not m.get("hasVideo"):
        return None
    a = max(0.0, t - window)
    ss, skip = seek_plan(m, a)
    try:
        r = subprocess.run(
            [ffmpeg, "-hide_banner", "-nostdin", "-v", "error", "-ss", ss, "-i", m["path"],
             "-t", f"{t - a + skip + 0.001:.3f}", "-map", f"0:{m['vindex']}", "-an",
             "-vf", vtrim(skip) + fit_filter(w, h, m=m),
             "-pix_fmt", "rgb24", "-f", "rawvideo", "-"],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=60,
            creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return None
    size = w * h * 3
    n = len(r.stdout) // size
    if n == 0:
        return None
    return ppm_header(w, h) + r.stdout[(n - 1) * size:n * size]


def extract_peaks(ffmpeg, m):
    """Огибающая звука для таймлайна: PEAKS_PER_SEC значений 0..255 на секунду."""
    sr = 4000
    per = sr // PEAKS_PER_SEC
    proc = subprocess.Popen(
        [ffmpeg, "-hide_banner", "-nostdin", "-v", "error", "-i", m["path"], "-map", f"0:{m['aindex']}",
         "-vn", "-ac", "1", "-ar", str(sr), "-acodec", "pcm_s16le", "-f", "s16le", "-"],
        stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, creationflags=NO_WINDOW)
    peaks = array.array("H")
    rest = b""
    try:
        while True:
            chunk = proc.stdout.read(per * 2 * 2000)
            final = not chunk
            data = rest + chunk
            usable = len(data) if final else len(data) // (per * 2) * (per * 2)
            usable -= usable % 2
            rest = data[usable:]
            samples = array.array("h")
            samples.frombytes(data[:usable])
            if sys.byteorder == "big":
                samples.byteswap()
            for i in range(0, len(samples), per):
                seg = samples[i:i + per]
                peaks.append(max(max(seg), -min(seg)))
            if final:
                break
    finally:
        proc.stdout.close()
        proc.wait()
    top = max(peaks) if peaks else 0
    if not top:
        return bytes(len(peaks))
    return bytes(int(255 * math.sqrt(p / top)) for p in peaks)


# --------------------------------------------------------- звук (Windows)

class _WinMM:
    """Описание структур и функций winmm.dll — встроенного в Windows вывода звука."""

    def __init__(self):
        import ctypes
        from ctypes import wintypes as wt
        self.ct, self.wt = ctypes, wt

        class WAVEFORMATEX(ctypes.Structure):
            _fields_ = [("wFormatTag", wt.WORD), ("nChannels", wt.WORD), ("nSamplesPerSec", wt.DWORD),
                        ("nAvgBytesPerSec", wt.DWORD), ("nBlockAlign", wt.WORD), ("wBitsPerSample", wt.WORD),
                        ("cbSize", wt.WORD)]

        class WAVEHDR(ctypes.Structure):
            _fields_ = [("lpData", ctypes.c_void_p), ("dwBufferLength", wt.DWORD), ("dwBytesRecorded", wt.DWORD),
                        ("dwUser", ctypes.c_size_t), ("dwFlags", wt.DWORD), ("dwLoops", wt.DWORD),
                        ("lpNext", ctypes.c_void_p), ("reserved", ctypes.c_size_t)]

        class MMTIME(ctypes.Structure):
            _fields_ = [("wType", wt.UINT), ("u", ctypes.c_ubyte * 8)]

        self.WAVEFORMATEX, self.WAVEHDR, self.MMTIME = WAVEFORMATEX, WAVEHDR, MMTIME
        w = ctypes.windll.winmm
        w.waveOutOpen.argtypes = [ctypes.POINTER(wt.HANDLE), wt.UINT, ctypes.c_void_p,
                                  ctypes.c_size_t, ctypes.c_size_t, wt.DWORD]
        for fn in (w.waveOutPrepareHeader, w.waveOutUnprepareHeader, w.waveOutWrite, w.waveOutGetPosition):
            fn.argtypes = [wt.HANDLE, ctypes.c_void_p, wt.UINT]
        w.waveOutReset.argtypes = [wt.HANDLE]
        w.waveOutClose.argtypes = [wt.HANDLE]
        for fn in (w.waveOutOpen, w.waveOutPrepareHeader, w.waveOutUnprepareHeader, w.waveOutWrite,
                   w.waveOutGetPosition, w.waveOutReset, w.waveOutClose):
            fn.restype = wt.UINT
        self.w = w


try:
    WINMM = _WinMM() if IS_WIN else None
except Exception:  # noqa: BLE001 — без звука, но работать будет
    WINMM = None


class WaveOut:
    """Поток PCM в звуковую карту; позиция воспроизведения служит часами для видео."""
    WHDR_DONE = 0x1
    TIME_MS, TIME_SAMPLES, TIME_BYTES = 0x1, 0x2, 0x4

    def __init__(self):
        self.h = None
        self.lock = threading.Lock()
        self.bufs = collections.deque()
        self.written = 0

    def open(self):
        if WINMM is None:
            return False
        ct, w = WINMM.ct, WINMM.w
        fmt = WINMM.WAVEFORMATEX(1, 2, AUDIO_RATE, AUDIO_RATE * AUDIO_BPS, AUDIO_BPS, 16, 0)
        h = WINMM.wt.HANDLE()
        with self.lock:
            if w.waveOutOpen(ct.byref(h), 0xFFFFFFFF, ct.byref(fmt), 0, 0, 0) != 0:
                return False
            self.h, self.written = h, 0
        return True

    def write(self, data):
        ct, w = WINMM.ct, WINMM.w
        with self.lock:
            if self.h is None:
                return False
            while self.bufs and self.bufs[0][0].dwFlags & self.WHDR_DONE:
                hdr, _ = self.bufs.popleft()
                w.waveOutUnprepareHeader(self.h, ct.byref(hdr), ct.sizeof(hdr))
            buf = ct.create_string_buffer(data, len(data))
            hdr = WINMM.WAVEHDR()
            hdr.lpData = ct.cast(buf, ct.c_void_p)
            hdr.dwBufferLength = len(data)
            size = ct.sizeof(hdr)
            if w.waveOutPrepareHeader(self.h, ct.byref(hdr), size) != 0:
                return False
            if w.waveOutWrite(self.h, ct.byref(hdr), size) != 0:
                w.waveOutUnprepareHeader(self.h, ct.byref(hdr), size)
                return False
            self.bufs.append((hdr, buf))
            self.written += len(data)
            return True

    def played_bytes(self):
        ct, w = WINMM.ct, WINMM.w
        with self.lock:
            if self.h is None:
                return 0
            mt = WINMM.MMTIME()
            mt.wType = self.TIME_BYTES
            if w.waveOutGetPosition(self.h, ct.byref(mt), ct.sizeof(mt)) != 0:
                return 0
            v = int.from_bytes(bytes(mt.u[:4]), "little")
            if mt.wType == self.TIME_SAMPLES:
                return v * AUDIO_BPS
            if mt.wType == self.TIME_MS:
                return v * AUDIO_RATE * AUDIO_BPS // 1000
            return v

    def queued_seconds(self):
        return (self.written - self.played_bytes()) / float(AUDIO_RATE * AUDIO_BPS)

    def close(self):
        if WINMM is None:
            return
        ct, w = WINMM.ct, WINMM.w
        with self.lock:
            if self.h is None:
                return
            w.waveOutReset(self.h)
            while self.bufs:
                hdr, _ = self.bufs.popleft()
                w.waveOutUnprepareHeader(self.h, ct.byref(hdr), ct.sizeof(hdr))
            w.waveOutClose(self.h)
            self.h = None


# -------------------------------------------------------------- плеер

class Segment:
    """Кусок таймлайна для воспроизведения: участок файла и его место на таймлайне."""
    __slots__ = ("media", "src_in", "src_out", "tl", "volume", "muted")

    def __init__(self, media, src_in, src_out, tl, volume, muted):
        self.media, self.src_in, self.src_out, self.tl = media, src_in, src_out, tl
        self.volume, self.muted = volume, muted

    @property
    def dur(self):
        return self.src_out - self.src_in


class PlaybackSession:
    """Одно воспроизведение с позиции t0: поток кадров и поток звука из ffmpeg.

    Часы — сколько звука реально проиграла звуковая карта, поэтому картинка
    не уходит от звука. Если звукового устройства нет, часы идут по системному времени.
    """
    CHUNK = AUDIO_RATE * AUDIO_BPS // 20  # 50 мс звука за раз

    def __init__(self, ffmpeg, segments, t0, t_end, pw, ph, fps):
        self.ffmpeg, self.segments = ffmpeg, segments
        self.t0, self.t_end = t0, t_end
        self.pw, self.ph, self.fps = pw, ph, fps
        self.audio = WaveOut()
        self.audio_ok = self.audio.open()
        self.frames: queue.Queue = queue.Queue(maxsize=12)
        self.stop_ev = threading.Event()
        self.ready = threading.Event()
        self.started = False
        self.started_at = 0.0
        self.procs = []
        self.plock = threading.Lock()
        self.header = ppm_header(pw, ph)
        threading.Thread(target=self._video, daemon=True, name="video").start()
        threading.Thread(target=self._sound, daemon=True, name="sound").start()

    def clock(self):
        if not self.started:
            return self.t0
        if self.audio_ok:
            return self.t0 + self.audio.played_bytes() / float(AUDIO_RATE * AUDIO_BPS)
        return self.t0 + (time.perf_counter() - self.started_at)

    def stop(self):
        t = self.clock()
        self.stop_ev.set()
        with self.plock:
            procs = list(self.procs)
        for p in procs:
            kill_proc(p)
        self.audio.close()
        return min(t, self.t_end)

    def _spawn(self, cmd):
        with self.plock:
            if self.stop_ev.is_set():
                return None
            p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                 stderr=subprocess.DEVNULL, creationflags=NO_WINDOW, bufsize=1 << 20)
            self.procs = [q for q in self.procs if q.poll() is None] + [p]
            return p

    def _put(self, item):
        while not self.stop_ev.is_set():
            try:
                self.frames.put(item, timeout=0.05)
                return True
            except queue.Full:
                continue
        return False

    def _video_cmd(self, m, src, d):
        ss, skip = seek_plan(m, src)
        # start_time=0: если первый кадр позже начала куска, он повторяется, а не сдвигается вперёд
        return [self.ffmpeg, "-hide_banner", "-nostdin", "-v", "error", "-ss", ss, "-t", f"{d + skip:.3f}",
                "-i", m["path"], "-map", f"0:{m['vindex']}", "-an",
                "-vf", vtrim(skip) + f"fps={self.fps:.4f}:start_time=0,"
                + fit_filter(self.pw, self.ph, fast=True, m=m),
                "-pix_fmt", "rgb24", "-f", "rawvideo", "-"]

    def _video_proc(self, pre, i):
        """Процесс-декодер для куска i; следующий кусок запускается заранее, чтобы на стыке не было паузы."""
        seg = self.segments[i]
        proc = pre.pop(i, None) or self._spawn(self._video_cmd(seg.media, seg.src_in, seg.dur))
        j = i + 1
        if j < len(self.segments) and j not in pre and self.segments[j].media["hasVideo"]:
            nxt = self.segments[j]
            p2 = self._spawn(self._video_cmd(nxt.media, nxt.src_in, nxt.dur))
            if p2 is not None:
                pre[j] = p2
        return proc

    def _video(self):
        pre = {}
        try:
            dt = 1.0 / self.fps
            fsize = self.pw * self.ph * 3
            for i, seg in enumerate(self.segments):
                if self.stop_ev.is_set():
                    return
                m = seg.media
                end_t = seg.tl + seg.dur
                if not m["hasVideo"]:  # аудиофайл — показываем чёрный кадр
                    for k in range(max(1, int(math.ceil(seg.dur * self.fps - 1e-6)))):
                        self.ready.set()
                        if not self._put((seg.tl + k * dt, None)):
                            return
                    continue
                if seg.dur < 0.02:
                    kill_proc(pre.pop(i, None))
                    continue
                proc = self._video_proc(pre, i)
                tl = seg.tl
                while proc is not None and not self.stop_ev.is_set():
                    k, jump_to = 0, None
                    try:
                        while not self.stop_ev.is_set():
                            data = proc.stdout.read(fsize)
                            if len(data) < fsize:
                                break
                            t = tl + k * dt
                            k += 1
                            if t >= end_t - 1e-6:
                                break
                            self.ready.set()
                            if self.started:
                                lag = self.clock() - t
                                if lag > 1.0:  # декодер не успевает — перескакиваем вперёд
                                    jump_to = self.clock() + 0.5
                                    break
                                if lag > 0.12:  # кадр опоздал — пропускаем
                                    continue
                            if not self._put((t, self.header + data)):
                                return
                    finally:
                        kill_proc(proc)
                    if jump_to is None or jump_to >= end_t - 0.05:
                        break
                    src = seg.src_in + (jump_to - seg.tl)
                    tl = jump_to
                    proc = self._spawn(self._video_cmd(m, src, seg.src_out - src))
        except Exception:  # noqa: BLE001
            log.exception("video thread")
        finally:
            self.ready.set()
            for p in pre.values():
                kill_proc(p)

    def _play_chunk(self, chunk):
        while not self.stop_ev.is_set() and self.audio.queued_seconds() > 0.5:
            time.sleep(0.01)
        return not self.stop_ev.is_set() and self.audio.write(chunk)

    @staticmethod
    def _has_sound(seg):
        return seg.media["hasAudio"] and not seg.muted and seg.volume > 0.001

    def _audio_proc(self, seg):
        m = seg.media
        ss, skip = seek_plan(m, seg.src_in)
        return self._spawn([
            self.ffmpeg, "-hide_banner", "-nostdin", "-v", "error", "-ss", ss,
            "-t", f"{seg.dur + skip + 0.05:.3f}", "-i", m["path"], "-map", f"0:{m['aindex']}", "-vn",
            # first_pts=0: если звук в файле начинается позже, впереди добавится тишина
            "-af", atrim_head(skip) + f"aresample={AUDIO_RATE}:first_pts=0,volume={seg.volume:.3f},"
                   "aformat=sample_fmts=s16:channel_layouts=stereo",
            "-acodec", "pcm_s16le", "-f", "s16le", "-"])

    def _sound(self):
        self.ready.wait(2.0)  # стартуем вместе с первым кадром
        if self.stop_ev.is_set():
            return
        self.started_at = time.perf_counter()
        self.started = True
        if not self.audio_ok:
            return
        pre = {}
        try:
            for i, seg in enumerate(self.segments):
                if self.stop_ev.is_set():
                    return
                need = int(round(seg.dur * AUDIO_RATE)) * AUDIO_BPS
                sent = 0
                proc = None
                if self._has_sound(seg):
                    proc = pre.pop(i, None) or self._audio_proc(seg)
                    if proc is None:
                        return
                j = i + 1  # следующий кусок готовим заранее
                if j < len(self.segments) and j not in pre and self._has_sound(self.segments[j]):
                    p2 = self._audio_proc(self.segments[j])
                    if p2 is not None:
                        pre[j] = p2
                if proc is not None:
                    try:
                        while sent < need and not self.stop_ev.is_set():
                            chunk = proc.stdout.read(min(self.CHUNK, need - sent))
                            chunk = chunk[:len(chunk) - len(chunk) % AUDIO_BPS]
                            if not chunk:
                                break
                            if not self._play_chunk(chunk):
                                return
                            sent += len(chunk)
                    finally:
                        kill_proc(proc)
                while sent < need and not self.stop_ev.is_set():  # тишина до конца куска
                    n = min(self.CHUNK, need - sent)
                    if not self._play_chunk(bytes(n)):
                        return
                    sent += n
        except Exception:  # noqa: BLE001
            log.exception("sound thread")
        finally:
            for p in pre.values():
                kill_proc(p)


class Player:
    def __init__(self, app):
        self.app = app
        self.session: PlaybackSession | None = None
        self.pending = None

    @property
    def playing(self):
        return self.session is not None

    def start(self, t0, segments, t_end, pw, ph, fps):
        self.stop()
        self.session = PlaybackSession(self.app.ffmpeg, segments, t0, t_end, pw, ph, fps)
        self.pending = None

    def stop(self):
        if self.session is None:
            return None
        t = self.session.stop()
        self.session = None
        self.pending = None
        return t

    def poll(self):
        """Текущее время и самый свежий кадр, который уже пора показать."""
        s = self.session
        if s is None:
            return None
        clk = s.clock()
        latest = None
        while True:
            if self.pending is None:
                try:
                    self.pending = s.frames.get_nowait()
                except queue.Empty:
                    break
            if self.pending[0] <= clk + 0.015:
                latest, self.pending = self.pending, None
            else:
                break
        return clk, latest


class Grabber:
    """Кадры для паузы и перемотки: в работе всегда только самый свежий запрос."""

    def __init__(self, app):
        self.app = app
        self.lock = threading.Lock()
        self.job = None
        self.busy = False
        self.want = None  # кадр, который нужен сейчас; запоздавшие результаты не показываем
        self.cache: collections.OrderedDict = collections.OrderedDict()

    def request(self, m, t, w, h):
        key = (m["id"], round(t, 3), w, h)
        self.want = key
        if key in self.cache:
            self.cache.move_to_end(key)
            with self.lock:
                self.job = None
            self.app.show_frame(self.cache[key], w, h)
            return
        with self.lock:
            self.job = (key, m, t, w, h)
            if self.busy:
                return
            self.busy = True
        threading.Thread(target=self._run, daemon=True, name="grab").start()

    def cancel(self):
        self.want = None
        with self.lock:
            self.job = None

    def _run(self):
        while True:
            with self.lock:
                job, self.job = self.job, None
                if job is None:
                    self.busy = False
                    return
            key, m, t, w, h = job
            ppm = extract_frame(self.app.ffmpeg, m, t, w, h, accurate=True)
            if ppm is None:  # у самого конца файла кадра ровно в t может не быть — берём последний
                ppm = extract_last_frame(self.app.ffmpeg, m, t, w, h)
            self.app.post(self._done, key, ppm, w, h)

    def _done(self, key, ppm, w, h):
        if ppm is not None:
            self.cache[key] = ppm
            while len(self.cache) > 48:
                self.cache.popitem(last=False)
        if key != self.want or self.app.player.playing:
            return
        if ppm is None:  # за концом видеодорожки (звук длиннее видео) — чёрный кадр
            self.app.show_frame(None, w, h)
        else:
            self.app.show_frame(ppm, w, h)


# ---------------------------------------------------------------- экспорт

QUALITY = {  # crf, preset x264, битрейт звука
    "high": (18, "medium", "192k"),
    "standard": (21, "veryfast", "160k"),
    "small": (27, "veryfast", "128k"),
}


class ExportCancelled(Exception):
    pass


class ExportJob:
    """Экспорт в отдельном потоке; прогресс читается из окна экспорта.

    ffmpeg пишет во временный файл рядом с итоговым; итоговый файл заменяется только после
    успешного завершения, так что отмена или ошибка никогда не портят существующий файл.
    """

    def __init__(self, ffmpeg, segs, out, mode, w, h, fps, quality, ffprobe=None):
        self.ffmpeg, self.ffprobe, self.segs, self.out, self.mode = ffmpeg, ffprobe, segs, out, mode
        self.w, self.h, self.fps, self.quality = w, h, fps, quality
        self.total = max(sum(s["out"] - s["in"] for s in segs), 0.001)
        self.progress = 0.0
        self.state = "running"
        self.stage = ""
        self.message = ""
        self.started = time.time()
        self.proc = None
        self.cancelled = False
        self.lock = threading.Lock()
        self.stderr = collections.deque(maxlen=40)
        self.thread = None
        self.workdir = None
        base, ext = os.path.splitext(out)
        self.tmp_out = f"{base}.litecut-tmp{ext}"

    def start(self):
        self.thread = threading.Thread(target=self._run, daemon=True, name="export")
        self.thread.start()
        return self

    def cancel(self):
        with self.lock:
            self.cancelled = True
            proc = self.proc
        kill_proc(proc)

    def _ffmpeg(self, cmd, p0, p1, span):
        log.info("ffmpeg: %s", subprocess.list2cmdline(cmd))
        with self.lock:
            if self.cancelled:
                raise ExportCancelled()
            self.proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, creationflags=NO_WINDOW, text=True,
                                         encoding="utf-8", errors="replace", bufsize=1)
        proc = self.proc

        def drain():
            for ln in proc.stderr:
                self.stderr.append(ln.rstrip())

        t = threading.Thread(target=drain, daemon=True)
        t.start()
        for line in proc.stdout:
            key, _, val = line.strip().partition("=")
            if key in ("out_time_us", "out_time_ms"):
                try:
                    sec = max(0, int(val)) / 1e6
                except ValueError:
                    continue
                self.progress = max(self.progress, min(p1, p0 + (p1 - p0) * min(1.0, sec / max(span, 1e-3))))
        rc = proc.wait()
        t.join(2)
        with self.lock:
            self.proc = None
            if self.cancelled:
                raise ExportCancelled()
        if rc != 0:
            tail = [ln for ln in self.stderr if ln][-6:]
            raise RuntimeError("\n".join(tail) or f"ffmpeg завершился с кодом {rc}")
        self.progress = max(self.progress, p1)

    def _base(self):
        return [self.ffmpeg, "-y", "-hide_banner", "-nostdin", "-v", "error", "-progress", "pipe:1", "-nostats"]

    def _fps_frac(self):
        try:
            f = Fraction(str(self.fps)).limit_denominator(1001000)
            return f if f > 0 else Fraction(30)
        except (ValueError, ZeroDivisionError):
            return Fraction(30)

    def _frame_plan(self):
        """Длина каждого куска в целых кадрах (с накоплением), чтобы звук и видео на стыках совпадали."""
        F = self._fps_frac()
        plan, t, prev = [], 0.0, 0
        for s in self.segs:
            t += s["out"] - s["in"]
            n = max(prev + 1, int(round(t * F)))
            frames = n - prev
            plan.append((frames, float(frames / F)))
            prev = n
        return plan

    def _segment_cmd(self, s, nframes, sdur, venc, aenc, out_args, out_path):
        m = s["m"]
        w, h, fps = self.w, self.h, self.fps
        d = f"{sdur + 0.5 / float(self._fps_frac()):.6f}"  # фон чуть длиннее, лишнее срежет trim
        ss, skip = seek_plan(m, s["in"], exact=True)
        parts = []
        if m["hasVideo"]:
            # Видео кладётся поверх чёрного фона нужной длины: если кадры файла кончились раньше
            # (звук длиннее видео), кусок не обрывается, а досчитывается чёрным. Время кадров
            # не сдвигается к нулю: если видео начинается позже звука, первый кадр повторяется.
            parts.append(f"color=c=black:s={w}x{h}:r={fps}:d={d}[bg]")
            parts.append(f"[0:{m['vindex']}]{vtrim(skip)}fps={fps}:start_time=0,{sar_fix(m)}"
                         f"scale={w}:{h}:force_original_aspect_ratio=decrease,"
                         f"pad={w}:{h}:(ow-iw)/2:(oh-ih)/2:color=black,setsar=1[fg]")
            parts.append(f"[bg][fg]overlay=eof_action=pass:shortest=0:format=yuv420,format=yuv420p,"
                         f"trim=end_frame={nframes},setpts=PTS-STARTPTS[v]")
        else:
            parts.append(f"color=c=black:s={w}x{h}:r={fps}:d={d},format=yuv420p,setsar=1,"
                         f"trim=end_frame={nframes}[v]")
        if m["hasAudio"] and not s["muted"] and s["volume"] > 0.001:
            parts.append(f"[0:{m['aindex']}]{atrim_head(skip)}aresample=48000:first_pts=0,"
                         f"aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo,"
                         f"volume={s['volume']:.4f},apad,atrim=duration={sdur:.6f}[a]")
        else:
            parts.append(f"anullsrc=r=48000:cl=stereo,atrim=duration={sdur:.6f}[a]")
        return (self._base() + ["-ss", ss, "-t", f"{sdur + skip + 0.1:.6f}", "-i", m["path"],
                                "-filter_complex", ";".join(parts), "-map", "[v]", "-map", "[a]"]
                + venc + aenc + out_args + [out_path])

    @staticmethod
    def _concat_line(path):
        return "file '" + path.replace("\\", "/").replace("'", "'\\''") + "'"

    def _write_list(self, path, items):
        """items: (файл, длительность) — длительность задаёт точное место каждого куска."""
        with open(path, "w", encoding="utf-8") as f:
            f.write("ffconcat version 1.0\n")
            for file, dur in items:
                f.write(self._concat_line(file) + "\n")
                if dur is not None:
                    f.write(f"duration {dur:.6f}\n")

    def _mov_flags(self):
        return ["-movflags", "+faststart"] if os.path.splitext(self.out)[1].lower() in (".mp4", ".mov", ".m4v") else []

    def _reencode(self, workdir):
        crf, preset, abr = QUALITY.get(self.quality, QUALITY["standard"])
        venc = ["-c:v", "libx264", "-preset", preset, "-crf", str(crf), "-pix_fmt", "yuv420p", "-profile:v", "high"]
        plan = self._frame_plan()
        if len(self.segs) == 1:
            self.stage = "Кодирование"
            nframes, sdur = plan[0]
            self._ffmpeg(self._segment_cmd(self.segs[0], nframes, sdur, venc, ["-c:a", "aac", "-b:a", abr],
                                           self._mov_flags(), self.tmp_out), 0.0, 1.0, sdur)
            return
        # Каждый кусок кодируется отдельно (память не растёт с числом клипов), звук пока
        # без сжатия; затем куски склеиваются без перекодирования видео, а звук сжимается
        # один раз — так на стыках нет щелчков и рассинхрона.
        items, done = [], 0.0
        total = sum(sd for _, sd in plan)
        for i, (s, (nframes, sdur)) in enumerate(zip(self.segs, plan)):
            part = os.path.join(workdir, f"part{i:04d}.mov")
            self.stage = f"Фрагмент {i + 1} из {len(self.segs)}"
            self._ffmpeg(self._segment_cmd(s, nframes, sdur, venc, ["-c:a", "pcm_s16le"], ["-f", "mov"], part),
                         0.96 * done / total, 0.96 * (done + sdur) / total, sdur)
            items.append((part, sdur))
            done += sdur
        listfile = os.path.join(workdir, "list.ffconcat")
        self._write_list(listfile, items)
        self.stage = "Склейка"
        self._ffmpeg(self._base() + ["-f", "concat", "-safe", "0", "-i", listfile, "-map", "0:v:0", "-map", "0:a:0",
                                     "-c:v", "copy", "-c:a", "aac", "-b:a", abr] + self._mov_flags() + [self.tmp_out],
                     0.96, 1.0, total)

    def _packets(self, path, sel, interval=None):
        """Пакеты видеодорожки: [(pts, длительность, ключевой)], время в секундах как в файле."""
        cmd = [self.ffprobe, "-v", "error", "-select_streams", sel]
        if interval:
            cmd += ["-read_intervals", interval]
        cmd += ["-show_entries", "packet=pts_time,duration_time,flags", "-of", "json", path]
        r = run_text(cmd, timeout=600)
        if r.returncode != 0:
            raise RuntimeError(_last_line(r.stderr) or "не удалось прочитать ключевые кадры")
        out = []
        for p in (json.loads(r.stdout or "{}").get("packets") or []):
            pts = p.get("pts_time")
            if pts in (None, "N/A"):
                continue
            dur = p.get("duration_time")
            out.append((to_float(pts), to_float(dur) if dur not in (None, "N/A") else 0.0, "K" in (p.get("flags") or "")))
        return out

    @staticmethod
    def _span(packets, fps):
        """Длительность видео в куске: от первого до последнего кадра плюс длина одного кадра."""
        pts = sorted(p for p, _, _ in packets)
        if not pts:
            return 0.0
        steps = sorted(b - a for a, b in zip(pts, pts[1:]) if b > a)
        frame = steps[len(steps) // 2] if steps else 1.0 / max(fps, 1.0)
        return pts[-1] - pts[0] + frame

    @staticmethod
    def _clean_cut(pk, st, kf, out, fps):
        """Сколько пакетов (в порядке декодирования) взять от ключевого кадра, чтобы клип кончался
        чисто: все кадры до точки out и ни одного «чужого» кадра из-за B-кадров.
        None — определить не удалось (тогда режем по времени)."""
        eps = 0.25 / max(fps, 1.0)
        start = next((i for i, (p, _, k) in enumerate(pk) if k and abs(p - st - kf) < 0.0005), None)
        if start is None:
            return None
        shown, top = [], None

        def frame_len():
            ordered = sorted(shown)
            steps = sorted(b - a for a, b in zip(ordered, ordered[1:]) if b > a)
            return steps[len(steps) // 2] if steps else 1.0 / max(fps, 1.0)

        for j in range(start, len(pk)):
            p = pk[j][0] - st
            if top is not None and p > top + eps and top + frame_len() >= out - eps:
                # опорный кадр после точки out: резать перед ним можно, если ни один из следующих
                # пакетов не возвращается назад (все кадры раньше top уже взяты)
                if all(pk[x][0] - st > top + eps for x in range(j, min(len(pk), j + 64))):
                    return j - start
            shown.append(p)
            top = p if top is None else max(top, p)
        if top is not None and top + frame_len() >= out - eps:
            return len(pk) - start  # клип идёт до конца файла
        return None

    def _copy(self, workdir):
        """Без перекодирования видео: каждый клип начинается с ближайшего ключевого кадра.

        Видео каждого клипа копируется как есть, звук берётся ровно на ту же длину и сжимается
        заново — так звук не уезжает от картинки ни на одном стыке. Громкость при этом работает.
        """
        crf, preset, abr = QUALITY.get(self.quality, QUALITY["standard"])
        with_audio = any(s["m"]["hasAudio"] for s in self.segs)
        vitems, aitems, done = [], [], 0.0
        n = len(self.segs)
        for i, s in enumerate(self.segs):
            m = s["m"]
            st = float(m.get("start") or 0.0)
            dur = s["out"] - s["in"]
            p0, p1 = 0.97 * done / self.total, 0.97 * (done + dur) / self.total
            self.stage = f"Клип {i + 1} из {n}: поиск ключевого кадра"
            # у начала файла читаем с самого начала: поиск в .ts может перескочить первый ключевой кадр
            head = f"{st + s['in'] - 30.0:.6f}" if s["in"] > 30.0 else ""
            pk = self._packets(m["path"], str(m["vindex"]), f"{head}%{st + s['out'] + 1.0:.6f}")
            keys = sorted(p - st for p, _, k in pk if k)
            before = [x for x in keys if x <= s["in"] + 0.0005]
            if before:
                kf = before[-1]
            else:  # видео начинается чуть позже звука — берём первый ключевой кадр
                after = [x for x in keys if x < s["out"] - MIN_CLIP / 2]
                kf = after[0] if after else max(0.0, s["in"])
            if s["out"] - kf < MIN_CLIP / 2:
                continue
            nframes = self._clean_cut(pk, st, kf, s["out"], m["fps"])
            limit = (["-frames:v", str(nframes)] if nframes
                     else ["-t", f"{s['out'] - kf + 0.5 / max(m['fps'], 1.0):.6f}"])
            vpart = os.path.join(workdir, f"v{i:04d}.mkv")
            self.stage = f"Клип {i + 1} из {n}: копирование видео"
            self._ffmpeg(self._base() + ["-ss", f"{kf:.6f}", "-i", m["path"], "-map", f"0:{m['vindex']}", "-c", "copy"]
                         + limit + ["-avoid_negative_ts", "make_zero", "-f", "matroska", vpart],
                         p0, p0 + (p1 - p0) * 0.5, s["out"] - kf)
            vd = self._span(self._packets(vpart, "v:0"), m["fps"])
            if vd <= 0:
                raise RuntimeError(f"в клипе {i + 1} не оказалось кадров")
            vitems.append((vpart, vd))
            if with_audio:
                apart = os.path.join(workdir, f"a{i:04d}.wav")
                self.stage = f"Клип {i + 1} из {n}: звук"
                if m["hasAudio"] and not s["muted"] and s["volume"] > 0.001:
                    ss, skip = seek_plan(m, kf, exact=True)
                    graph = (f"[0:{m['aindex']}]{atrim_head(skip)}aresample=48000:first_pts=0,"
                             f"aformat=sample_fmts=s16:sample_rates=48000:channel_layouts=stereo,"
                             f"volume={s['volume']:.4f},apad,atrim=duration={vd:.6f}[a]")
                    cmd = self._base() + ["-ss", ss, "-t", f"{vd + skip + 0.1:.6f}", "-i", m["path"],
                                          "-filter_complex", graph, "-map", "[a]"]
                else:
                    cmd = self._base() + ["-f", "lavfi", "-i", f"anullsrc=r=48000:cl=stereo",
                                          "-t", f"{vd:.6f}"]
                self._ffmpeg(cmd + ["-c:a", "pcm_s16le", apart], p0 + (p1 - p0) * 0.5, p1, vd)
                aitems.append((apart, vd))
            done += dur
        if not vitems:
            raise RuntimeError("нечего сохранять")
        vlist = os.path.join(workdir, "video.ffconcat")
        self._write_list(vlist, vitems)
        cmd = self._base() + ["-f", "concat", "-safe", "0", "-i", vlist]
        maps = ["-map", "0:v:0", "-c:v", "copy"]
        if aitems:
            alist = os.path.join(workdir, "audio.ffconcat")
            self._write_list(alist, aitems)
            cmd += ["-f", "concat", "-safe", "0", "-i", alist]
            maps += ["-map", "1:a:0", "-c:a", "aac", "-b:a", abr]
        vcodec = self.segs[0]["m"].get("vcodec")
        ext = os.path.splitext(self.out)[1].lower()
        if vcodec == "hevc" and ext in (".mp4", ".mov", ".m4v"):
            maps += ["-tag:v", "hvc1"]  # чтобы открывалось и в плеерах Apple
        self.stage = "Склейка"
        self._ffmpeg(cmd + maps + self._mov_flags() + [self.tmp_out], 0.97, 1.0,
                     sum(d for _, d in vitems))

    def _check_output(self):
        if not os.path.isfile(self.tmp_out) or os.path.getsize(self.tmp_out) == 0:
            raise RuntimeError("ffmpeg не создал файл")
        if self.ffprobe:
            r = run_text([self.ffprobe, "-v", "error", "-show_entries", "stream=codec_type", "-of", "json",
                          self.tmp_out], timeout=60)
            kinds = {st.get("codec_type") for st in (json.loads(r.stdout or "{}").get("streams") or [])}
            if r.returncode != 0 or "video" not in kinds:
                raise RuntimeError("получился повреждённый файл без видео")
            if self.mode == "reencode":
                r = run_text([self.ffprobe, "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0",
                              self.tmp_out], timeout=60)
                dur = to_float(r.stdout.strip())
                expected = sum(sd for _, sd in self._frame_plan())
                if abs(dur - expected) > 0.25:
                    log.warning("export: длительность %.3f вместо %.3f", dur, expected)

    def _run(self):
        self.workdir = workdir = tempfile.mkdtemp(prefix="litecut-export-")
        log.info("export: %d фрагм., %.2f с, %s %sx%s@%s %s -> %s", len(self.segs), self.total, self.mode,
                 self.w, self.h, self.fps, self.quality, self.out)
        try:
            (self._copy if self.mode == "copy" else self._reencode)(workdir)
            self._check_output()
            if self.cancelled:
                raise ExportCancelled()
            try:
                os.replace(self.tmp_out, self.out)
            except OSError as e:
                raise RuntimeError(f"Не удалось записать «{os.path.basename(self.out)}» — возможно, файл открыт "
                                   f"в другой программе.\n{e}") from e
            self.progress = 1.0
            self.state = "done"
        except ExportCancelled:
            self.state = "cancelled"
        except Exception as e:  # noqa: BLE001
            log.exception("export")
            self.message = str(e)
            self.state = "error"
        finally:
            self.cleanup()

    def cleanup(self):
        if self.workdir:
            shutil.rmtree(self.workdir, ignore_errors=True)
        if self.state != "done" and os.path.isfile(self.tmp_out):
            try:
                os.remove(self.tmp_out)
            except OSError:
                pass


# ---------------------------------------------------- элементы интерфейса

def work_area_at(widget, x, y):
    """Рабочая область (без панели задач) того монитора, где находится точка."""
    if IS_WIN:
        try:
            import ctypes
            from ctypes import wintypes as wt

            class MONITORINFO(ctypes.Structure):
                _fields_ = [("cbSize", wt.DWORD), ("rcMonitor", wt.RECT), ("rcWork", wt.RECT), ("dwFlags", wt.DWORD)]

            u32 = ctypes.windll.user32
            u32.MonitorFromPoint.restype = wt.HANDLE
            u32.MonitorFromPoint.argtypes = [wt.POINT, wt.DWORD]
            u32.GetMonitorInfoW.argtypes = [wt.HANDLE, ctypes.POINTER(MONITORINFO)]
            mon = u32.MonitorFromPoint(wt.POINT(int(x), int(y)), 2)  # MONITOR_DEFAULTTONEAREST
            mi = MONITORINFO()
            mi.cbSize = ctypes.sizeof(MONITORINFO)
            if mon and u32.GetMonitorInfoW(mon, ctypes.byref(mi)):
                r = mi.rcWork
                return r.left, r.top, r.right, r.bottom
        except Exception:  # noqa: BLE001 — ниже есть запасной вариант
            pass
    return 0, 0, widget.winfo_screenwidth(), widget.winfo_screenheight()


def pointer_over(widget, targets):
    """Находится ли указатель над одним из виджетов (с учётом окон, которые их закрывают)."""
    try:
        under = widget.winfo_containing(*widget.winfo_pointerxy())
    except (tk.TclError, KeyError):
        return False
    return under is not None and any(under is t for t in targets)


class Tooltip:
    def __init__(self, widgets, text):
        self.text, self.anchor, self.widgets = text, widgets[0], list(widgets)
        self.tip = None
        self.job = None
        self.watch_job = None
        self.had_focus = False
        for w in widgets:
            w.bind("<Enter>", self._schedule, add="+")
            w.bind("<Leave>", self._leave, add="+")
            w.bind("<ButtonPress>", self._hide, add="+")

    def _schedule(self, _e=None):
        self._cancel()
        self.job = self.anchor.after(600, self._show)

    def _cancel(self):
        if self.job:
            self.anchor.after_cancel(self.job)
            self.job = None

    def _ok(self):
        a = self.anchor
        try:
            if not a.winfo_exists() or not pointer_over(a, self.widgets):
                return False
            g = a.grab_current()  # открыто модальное окно — подсказка не нужна
            if g is not None and g.winfo_toplevel() is not a.winfo_toplevel():
                return False
            if self.had_focus and a.focus_get() is None:  # переключились в другую программу
                return False
        except (tk.TclError, KeyError):
            return False
        return True

    def _show(self):
        self.job = None
        try:
            self.had_focus = self.anchor.focus_get() is not None
        except (tk.TclError, KeyError):
            self.had_focus = False
        if self.tip or not self._ok():
            return
        tip = tk.Toplevel(self.anchor)
        tip.overrideredirect(True)
        tk.Label(tip, text=self.text, bg=C["panel3"], fg=C["text"], font=F["small"], padx=px(8), pady=px(4),
                 justify="left").pack()
        tip.update_idletasks()
        a = self.anchor
        cx = a.winfo_rootx() + a.winfo_width() // 2
        left, top, right, bottom = work_area_at(a, cx, a.winfo_rooty())
        x = clamp(cx - tip.winfo_width() // 2, left + 4, right - tip.winfo_width() - 4)
        y = a.winfo_rooty() + a.winfo_height() + px(6)
        if y + tip.winfo_height() > bottom - 4:
            y = a.winfo_rooty() - tip.winfo_height() - px(6)
        tip.geometry(f"+{x}+{y}")
        self.tip = tip
        self.watch_job = a.after(250, self._watch)

    def _watch(self):
        self.watch_job = None
        if not self.tip:
            return
        if self._ok():
            self.watch_job = self.anchor.after(250, self._watch)
        else:
            self._hide()

    def _leave(self, _e=None):
        if not pointer_over(self.anchor, self.widgets):  # переход между частями кнопки — не уход
            self._hide()

    def _hide(self, _e=None):
        self._cancel()
        if self.watch_job:
            try:
                self.anchor.after_cancel(self.watch_job)
            except tk.TclError:
                pass
            self.watch_job = None
        if self.tip:
            try:
                self.tip.destroy()
            except tk.TclError:
                pass
            self.tip = None


class FlatButton(tk.Frame):
    """Плоская кнопка со значком и подписью."""
    KINDS = {
        "normal": ("panel2", "panel3", "text"),
        "primary": ("accent", "accent_hi", "white"),
        "ghost": (None, "panel2", "text"),
        "danger": ("panel2", "danger", "text"),
    }

    def __init__(self, parent, text="", icon=None, command=None, kind="normal", tip=None, padx=10, pady=5):
        bg_key, hi_key, fg_key = self.KINDS[kind]
        self.base_bg = C[bg_key] if bg_key else parent.cget("bg")
        self.hover_bg = C[hi_key]
        self.fg = C[fg_key]
        super().__init__(parent, bg=self.base_bg, cursor="hand2")
        self.command = command
        self.enabled = True
        self.parts = []
        self.icon_lbl = self.text_lbl = None
        self._hover_job = None
        padx, pady = px(padx), px(pady)
        if icon:
            glyph, fnt = icon_spec(icon)
            self.icon_lbl = tk.Label(self, text=glyph, font=fnt, bg=self.base_bg, fg=self.fg, pady=pady, bd=0)
            self.icon_lbl.pack(side="left", padx=(padx, 0 if text else padx))
            self.parts.append(self.icon_lbl)
        if text:
            self.text_lbl = tk.Label(self, text=text, font=F["ui"], bg=self.base_bg, fg=self.fg, pady=pady, bd=0)
            self.text_lbl.pack(side="left", padx=(px(6) if icon else padx, padx))
            self.parts.append(self.text_lbl)
        for w in (self, *self.parts):
            w.bind("<Enter>", self._enter, add="+")
            w.bind("<Leave>", self._leave, add="+")
            w.bind("<ButtonPress-1>", self._press, add="+")
            w.bind("<ButtonRelease-1>", self._release, add="+")
        if tip:
            Tooltip([self, *self.parts], tip)

    def _paint(self, bg):
        self.configure(bg=bg)
        for p in self.parts:
            p.configure(bg=bg)

    def _inside(self):
        x, y = self.winfo_pointerxy()
        return self.winfo_rootx() <= x < self.winfo_rootx() + self.winfo_width() and \
            self.winfo_rooty() <= y < self.winfo_rooty() + self.winfo_height()

    def _over(self):
        return pointer_over(self, (self, *self.parts))

    def _enter(self, _e):
        if self.enabled:
            self._paint(self.hover_bg)
            if self._hover_job is None:
                self._hover_job = self.after(150, self._hover_watch)

    def _hover_watch(self):
        """Снимает подсветку, если кнопку закрыло другое окно и событие <Leave> не пришло."""
        self._hover_job = None
        try:
            if self._over() and self.enabled:
                self._hover_job = self.after(150, self._hover_watch)
            else:
                self._paint(self.base_bg)
        except tk.TclError:
            pass

    def _leave(self, _e):
        if not self._over():
            self._paint(self.base_bg)

    def _press(self, _e):
        # щелчок по кнопке забирает фокус у поля ввода, иначе горячие клавиши продолжат печатать в нём
        try:
            f = self.focus_get()
        except (tk.TclError, KeyError):
            f = None
        if isinstance(f, (tk.Entry, tk.Text, tk.Scale)) and f.winfo_toplevel() is self.winfo_toplevel():
            self.winfo_toplevel().focus_set()

    def _release(self, _e):
        if self.enabled and self.command and self._inside():
            self.command()

    def set_enabled(self, on):
        self.enabled = bool(on)
        for p in self.parts:
            p.configure(fg=self.fg if on else C["faint"])
        self.configure(cursor="hand2" if on else "arrow")
        if not on:
            self._paint(self.base_bg)

    def set_icon(self, name):
        if self.icon_lbl:
            glyph, fnt = icon_spec(name)
            self.icon_lbl.configure(text=glyph, font=fnt)

    def set_text(self, text):
        if self.text_lbl:
            self.text_lbl.configure(text=text)


class Segmented(tk.Frame):
    """Группа переключателей «один из нескольких»."""

    def __init__(self, parent, options, variable, command=None):
        super().__init__(parent, bg=C["panel2"], padx=2, pady=2)
        self.buttons = []
        for value, label in options:
            rb = tk.Radiobutton(
                self, text=label, value=value, variable=variable, indicatoron=0, font=F["ui"],
                bg=C["panel2"], fg=C["text"], selectcolor=C["accent"], activebackground=C["panel3"],
                activeforeground=C["text"], disabledforeground=C["faint"], bd=0, relief="flat",
                offrelief="flat", overrelief="flat", padx=px(10), pady=px(4), highlightthickness=0,
                cursor="hand2", command=command)
            rb.pack(side="left", padx=1)
            self.buttons.append(rb)

    def set_enabled(self, on):
        for b in self.buttons:
            b.configure(state="normal" if on else "disabled")


def dark_scale(parent, **kw):
    # у tk.Scale цвет ручки — это bg, поэтому он акцентный, а дорожка — тёмная
    opts = dict(orient="horizontal", showvalue=0, bg=C["accent"], fg=C["text"], troughcolor=C["panel3"],
                activebackground=C["accent_hi"], highlightthickness=0, bd=0, sliderrelief="flat",
                sliderlength=px(14), width=px(8), cursor="hand2")
    opts.update(kw)
    return tk.Scale(parent, **opts)


def make_menu(parent):
    return tk.Menu(parent, tearoff=0, bg=C["panel2"], fg=C["text"], activebackground=C["accent"],
                   activeforeground="#ffffff", bd=0, relief="flat", font=F["ui"])


def popup_menu(owner, build, x, y):
    """Всплывающее меню: одно на виджет, пересобирается при каждом показе (без утечки меню)."""
    menu = getattr(owner, "_lc_menu", None)
    if menu is None or not menu.winfo_exists():
        menu = make_menu(owner)
        owner._lc_menu = menu
    menu.delete(0, "end")
    build(menu)
    try:
        menu.tk_popup(int(x), int(y))
    finally:
        menu.grab_release()


# ---------------------------------------------------------------- медиатека

class Library:
    def __init__(self, parent, app):
        self.app = app
        self.ROW, self.PAD = px(66), px(6)
        self.TW, self.TH = px(96), px(54)
        self.frame = tk.Frame(parent, bg=C["panel"], width=px(270))
        self.frame.pack_propagate(False)
        head = tk.Frame(self.frame, bg=C["panel"])
        head.pack(fill="x", padx=px(14), pady=(px(12), px(6)))
        tk.Label(head, text="Медиатека", font=F["title"], bg=C["panel"], fg=C["text"]).pack(side="left")
        FlatButton(head, icon="add", command=app.import_dialog, kind="ghost", padx=6,
                   tip="Импорт видео (Ctrl+I)").pack(side="right")
        body = tk.Frame(self.frame, bg=C["panel"])
        body.pack(fill="both", expand=True, padx=(px(6), 0), pady=(0, px(8)))
        self.canvas = tk.Canvas(body, bg=C["panel"], highlightthickness=0, bd=0, yscrollincrement=px(22))
        self.sb = ttk.Scrollbar(body, orient="vertical", command=self.canvas.yview, style="Dark.Vertical.TScrollbar")
        self.canvas.configure(yscrollcommand=self.sb.set)
        self.sb.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)
        self.selected = None
        self.hover = None
        self.drag = None
        self.float_win = None
        c = self.canvas
        c.bind("<Configure>", lambda e: self.render())
        c.bind("<Motion>", self._motion)
        c.bind("<Leave>", self._leave)
        c.bind("<ButtonPress-1>", self._press)
        c.bind("<B1-Motion>", self._drag_motion)
        c.bind("<ButtonRelease-1>", self._release)
        c.bind("<Double-Button-1>", self._double)
        c.bind("<Button-3>", self._context)
        c.bind("<MouseWheel>", lambda e: c.yview_scroll(int(-e.delta / 40), "units"))

    def ids(self):
        return [mid for mid in self.app.media_order if mid in self.app.media]

    def render(self):
        c = self.canvas
        c.delete("all")
        W = max(c.winfo_width(), 50)
        ids = self.ids()
        if not ids:
            H = max(c.winfo_height(), 100)
            glyph, fnt = icon_spec("video")
            c.create_text(W / 2, H * 0.32, text=glyph, font=F["icon_big"] if F.get("iconfam") else fnt,
                          fill=C["faint"])
            c.create_text(W / 2, H * 0.32 + px(40), text="Перетащите видео в окно\nили нажмите «Импорт»",
                          justify="center", fill=C["dim"], font=F["ui"])
            c.configure(scrollregion=(0, 0, W, H))
            return
        for i, mid in enumerate(ids):
            m = self.app.media[mid]
            y = self.PAD + i * self.ROW
            sel, hov = mid == self.selected, mid == self.hover
            bg = C["panel3"] if sel else C["panel2"] if hov else C["panel"]
            c.create_rectangle(px(2), y, W - px(4), y + self.ROW - px(6), fill=bg,
                               outline=C["accent"] if sel else "", width=1)
            tx, ty = px(8), y + (self.ROW - px(6) - self.TH) // 2
            if m.get("lib_img"):
                c.create_image(tx, ty, image=m["lib_img"], anchor="nw")
            else:
                c.create_rectangle(tx, ty, tx + self.TW, ty + self.TH, fill=C["panel3"] if not sel else C["panel2"],
                                   outline="")
                glyph, fnt = icon_spec("music" if not m["hasVideo"] else "video")
                c.create_text(tx + self.TW / 2, ty + self.TH / 2, text=glyph, font=fnt, fill=C["faint"])
            dur = fmt_short(m["duration"])
            dw = F["tiny"].measure(dur) + px(8)
            c.create_rectangle(tx + self.TW - dw - px(3), ty + self.TH - px(17), tx + self.TW - px(3),
                               ty + self.TH - px(3), fill="#000000", outline="")
            c.create_text(tx + self.TW - dw / 2 - px(3), ty + self.TH - px(10), text=dur, fill=C["text"],
                          font=F["tiny"])
            nx = tx + self.TW + px(10)
            maxw = W - nx - px(36)
            c.create_text(nx, y + px(12), text=ellipsize(m["name"], F["ui"], maxw), anchor="nw",
                          fill=C["text"], font=F["ui"])
            if m.get("loading"):
                sub = "обработка…"
            elif m["hasVideo"]:
                sub = f"{m['width']}×{m['height']}"
            else:
                sub = "аудио"
            c.create_text(nx, y + px(32), text=ellipsize(sub, F["small"], maxw), anchor="nw", fill=C["dim"],
                          font=F["small"])
            cx, cy, r = W - px(22), y + (self.ROW - px(6)) / 2, px(11)
            c.create_oval(cx - r, cy - r, cx + r, cy + r, fill=C["accent"] if (hov or sel) else C["panel3"],
                          outline="")
            c.create_text(cx, cy - 1, text="+", fill="#ffffff", font=F["bold"])
        c.configure(scrollregion=(0, 0, W, self.PAD + len(ids) * self.ROW + px(8)))

    def _row(self, ev):
        ids = self.ids()
        y = self.canvas.canvasy(ev.y) - self.PAD
        i = int(y // self.ROW)
        if 0 <= i < len(ids) and y % self.ROW < self.ROW - px(6):
            return ids[i]
        return None

    def _on_plus(self, ev):
        return ev.x > self.canvas.winfo_width() - px(40)

    def _motion(self, ev):
        mid = self._row(ev)
        if mid != self.hover:
            self.hover = mid
            self.render()
        self.canvas.configure(cursor="hand2" if mid else "")

    def _leave(self, _ev):
        if self.hover and not self.drag:
            self.hover = None
            self.render()

    def _press(self, ev):
        self.canvas.focus_set()
        mid = self._row(ev)
        self.drag = None
        if not mid:
            return
        if self._on_plus(ev):
            self.app.add_to_timeline([mid])
            return
        self.selected = mid
        self.render()
        self.drag = {"id": mid, "x": ev.x_root, "y": ev.y_root, "active": False}

    def _drag_motion(self, ev):
        d = self.drag
        if not d:
            return
        if not d["active"] and abs(ev.x_root - d["x"]) + abs(ev.y_root - d["y"]) > px(8):
            d["active"] = True
            m = self.app.media[d["id"]]
            fw = tk.Toplevel(self.canvas)
            fw.overrideredirect(True)
            try:
                fw.attributes("-topmost", True)
                fw.attributes("-alpha", 0.9)
            except tk.TclError:
                pass
            tk.Label(fw, text="  " + ellipsize(m["name"], F["ui"], px(220)) + "  ", bg=C["accent"], fg="#ffffff",
                     font=F["ui"], pady=px(4)).pack()
            self.float_win = fw
        if d["active"]:
            self.float_win.geometry(f"+{ev.x_root + px(14)}+{ev.y_root + px(10)}")
            self.app.timeline.drag_hover(ev.x_root, ev.y_root)

    def _release(self, ev):
        d, self.drag = self.drag, None
        if self.float_win:
            self.float_win.destroy()
            self.float_win = None
        if d and d["active"]:
            self.app.timeline.drop_media(d["id"], ev.x_root, ev.y_root)

    def _double(self, ev):
        mid = self._row(ev)
        if mid and not self._on_plus(ev):
            self.app.add_to_timeline([mid])

    def _context(self, ev):
        mid = self._row(ev)
        if not mid:
            return
        self.selected = mid
        self.render()
        m = self.app.media[mid]

        def build(menu):
            menu.add_command(label="Добавить на таймлайн", command=lambda: self.app.add_to_timeline([mid]))
            menu.add_command(label="Показать в папке", command=lambda: reveal_in_explorer(m["path"]))
            menu.add_separator()
            menu.add_command(label="Убрать из проекта", command=lambda: self.app.remove_media(mid))
        popup_menu(self.canvas, build, ev.x_root, ev.y_root)


# ------------------------------------------------------------- свойства

class Props:
    def __init__(self, parent, app):
        self.app = app
        self.frame = tk.Frame(parent, bg=C["panel"], width=px(260))
        self.frame.pack_propagate(False)
        self.body = tk.Frame(self.frame, bg=C["panel"])
        self.body.pack(fill="both", expand=True, padx=px(16), pady=px(12))
        self._snap = None
        self._building = False
        self._sig = None
        self.pressed = False  # кнопка мыши зажата на ползунке громкости

    def flush_pending(self):
        """Незавершённое изменение громкости — отдельным шагом в истории."""
        if self._snap is not None:
            snap, self._snap = self._snap, None
            self.app.push_undo(snap)

    def drop_pending(self):
        self._snap = None
        self.pressed = False

    def _clear(self):
        for w in self.body.winfo_children():
            w.destroy()

    def _title(self, text):
        tk.Label(self.body, text=text, font=F["title"], bg=C["panel"], fg=C["text"]).pack(anchor="w")

    def _kv(self, key, value):
        row = tk.Frame(self.body, bg=C["panel"])
        row.pack(fill="x", pady=px(2))
        tk.Label(row, text=key, font=F["small"], bg=C["panel"], fg=C["dim"]).pack(side="left")
        tk.Label(row, text=value, font=F["small"], bg=C["panel"], fg=C["text"]).pack(side="right")

    def _section(self, text):
        tk.Label(self.body, text=text, font=F["bold"], bg=C["panel"], fg=C["text"]).pack(anchor="w",
                                                                                        pady=(px(14), px(4)))

    def _signature(self):
        sel = [c for c in self.app.clips if c["uid"] in self.app.selection]
        if sel:
            return ("clips", tuple((c["uid"], c["mid"], round(c["in"], 4), round(c["out"], 4), c["volume"],
                                    c["muted"]) for c in sel))
        return ("project", self.app.ratio, round(self.app.total(), 2), len(self.app.clips))

    def refresh(self, force=False):
        # Панель пересобирается только когда показанные данные изменились: так ползунок громкости
        # не уничтожается посреди собственного события и не теряет фокус клавиатуры.
        sig = self._signature()
        if not force and sig == self._sig and self.body.winfo_children():
            return
        self.flush_pending()
        self.pressed = False
        self._sig = sig
        self._clear()
        sel = [c for c in self.app.clips if c["uid"] in self.app.selection]
        if len(sel) == 1:
            self._clip_view(sel)
        elif sel:
            self._multi_view(sel)
        else:
            self._project_view()

    def _volume_controls(self, clips):
        self._section("Громкость")
        row = tk.Frame(self.body, bg=C["panel"])
        row.pack(fill="x")
        vol = clips[0]["volume"]
        val_lbl = tk.Label(row, text=f"{int(round(vol * 100))}%", font=F["small"], bg=C["panel"], fg=C["dim"],
                           width=5, anchor="e")
        val_lbl.pack(side="right")
        scale = dark_scale(row, from_=0, to=200, resolution=1, length=px(170))
        self._building = True
        scale.set(int(round(vol * 100)))
        self._building = False

        uids = {c["uid"] for c in clips}
        state = {"value": int(round(vol * 100))}  # значение, которое сейчас показывает ползунок

        def apply(pct):
            val = pct / 100.0
            cur = [c for c in self.app.clips if c["uid"] in uids]
            if not cur or all(abs(c["volume"] - val) < 1e-9 for c in cur):
                return
            if self._snap is None:
                self._snap = self.app.begin_transient()
            for c in cur:
                c["volume"] = val
            state["value"] = pct
            val_lbl.configure(text=f"{pct}%")
            self._sig = self._signature()
            self.app.timeline.redraw()

        def live(v):
            if not self._building:
                apply(int(round(float(v))))

        def press(_e=None):
            self.pressed = True

        def commit(_e=None):
            self.pressed = False
            # Tk вызывает command ползунка с задержкой, поэтому значение берём прямо из него;
            # простой щелчок или Tab без изменения значения ничего не меняют
            try:
                pct = int(round(float(scale.get())))
            except tk.TclError:
                return
            if pct != state["value"]:
                apply(pct)
            if self._snap is not None:
                snap, self._snap = self._snap, None
                self.app.root.after_idle(lambda: self.app.commit_transient(snap))

        scale.configure(command=live)
        for b in (1, 2, 3):  # в Windows ползунок двигается и средней, и правой кнопкой
            scale.bind(f"<ButtonPress-{b}>", press, add="+")
            scale.bind(f"<ButtonRelease-{b}>", commit, add="+")
        scale.bind("<KeyRelease>", commit)
        scale.pack(side="left", fill="x", expand=True)
        muted = all(c["muted"] for c in clips)
        FlatButton(self.body, "Включить звук" if muted else "Выключить звук", icon="volume" if muted else "mute",
                   command=self.app.toggle_mute, tip="M").pack(fill="x", pady=(px(8), 0))

    def _clip_view(self, sel):
        c = sel[0]
        m = self.app.media.get(c["mid"], {})
        self._title("Клип")
        tk.Label(self.body, text=m.get("name", "?"), font=F["small"], bg=C["panel"], fg=C["dim"],
                 wraplength=px(225), justify="left").pack(anchor="w", pady=(px(2), px(8)))
        self._kv("Начало в файле", fmt_time(c["in"]))
        self._kv("Конец в файле", fmt_time(c["out"]))
        self._kv("Длительность", fmt_time(c["out"] - c["in"]))
        self._volume_controls(sel)
        self._section("Действия")
        FlatButton(self.body, "Разрезать в позиции курсора", icon="cut", command=self.app.split,
                   tip="S").pack(fill="x", pady=px(2))
        FlatButton(self.body, "Дублировать", icon="copy", command=self.app.duplicate,
                   tip="Ctrl+D").pack(fill="x", pady=px(2))
        FlatButton(self.body, "Удалить", icon="delete", command=self.app.delete_selected, kind="danger",
                   tip="Delete").pack(fill="x", pady=px(2))
        if m:
            parts = []
            if m["hasVideo"]:
                parts.append(f"{m['width']}×{m['height']}, {fmt_fps(m['fps'])} к/с")
            codecs = " / ".join(x for x in (m.get("vcodec"), m.get("acodec")) if x)
            if codecs:
                parts.append(codecs)
            tk.Label(self.body, text="\n".join(parts), font=F["tiny"], bg=C["panel"], fg=C["faint"],
                     justify="left").pack(anchor="w", pady=(px(14), 0))

    def _multi_view(self, sel):
        self._title(f"Выбрано клипов: {len(sel)}")
        self._kv("Общая длительность", fmt_time(sum(c["out"] - c["in"] for c in sel)))
        self._volume_controls(sel)
        self._section("Действия")
        FlatButton(self.body, "Дублировать", icon="copy", command=self.app.duplicate).pack(fill="x", pady=px(2))
        FlatButton(self.body, "Удалить", icon="delete", command=self.app.delete_selected,
                   kind="danger").pack(fill="x", pady=px(2))

    def _project_view(self):
        self._title("Проект")
        ratio_label = dict(RATIOS).get(self.app.ratio, self.app.ratio)
        tk.Frame(self.body, bg=C["panel"], height=px(6)).pack()
        self._kv("Формат кадра", ratio_label.split(" — ")[0])
        self._kv("Длительность", fmt_time(self.app.total()))
        self._kv("Клипов", str(len(self.app.clips)))
        self._section("Горячие клавиши")
        keys = [
            ("Пробел", "пуск / пауза"), ("S", "разрезать"), ("Q", "обрезать слева до курсора"),
            ("W", "обрезать справа от курсора"), ("Delete", "удалить клип"), ("Ctrl+D", "дублировать"),
            ("M", "звук клипа вкл/выкл"), ("← →", "на кадр (Shift — на 1 с)"), ("Home / End", "в начало / конец"),
            ("Ctrl+Z / Y", "отменить / повторить"), ("Ctrl+колесо", "масштаб таймлайна"),
            ("Ctrl+E", "экспорт"),
        ]
        grid = tk.Frame(self.body, bg=C["panel"])
        grid.pack(fill="x")
        for i, (k, v) in enumerate(keys):
            tk.Label(grid, text=k, font=F["small_bold"], bg=C["panel"], fg=C["text"]).grid(row=i, column=0,
                                                                                         sticky="w", pady=1)
            tk.Label(grid, text=v, font=F["small"], bg=C["panel"], fg=C["dim"]).grid(row=i, column=1, sticky="w",
                                                                                    padx=(px(10), 0))


# ---------------------------------------------------------------- таймлайн

class Entry:
    __slots__ = ("clip", "index", "start", "end")

    def __init__(self, clip, index, start, end):
        self.clip, self.index, self.start, self.end = clip, index, start, end


class Timeline:
    def __init__(self, parent, app):
        self.app = app
        self.RULER_H, self.TRACK_Y = px(26), px(32)
        self.STRIP_H, self.WAVE_H = px(50), px(24)
        self.TRACK_H = self.STRIP_H + self.WAVE_H
        self.PAD, self.EDGE = px(16), px(7)
        self.frame = tk.Frame(parent, bg=C["panel"])
        bar = tk.Frame(self.frame, bg=C["panel"])
        bar.pack(fill="x", padx=px(10), pady=(px(8), px(4)))
        for text, icon, tip, cmd in [
            ("Разрезать", "cut", "Разрезать клип в позиции курсора (S)", app.split),
            ("Обрезать слева", "trimstart", "Удалить начало клипа до курсора (Q)", app.trim_start),
            ("Обрезать справа", "trimend", "Удалить конец клипа после курсора (W)", app.trim_end),
            ("Дублировать", "copy", "Дублировать выбранные клипы (Ctrl+D)", app.duplicate),
            ("Звук", "volume", "Выключить / включить звук выбранных клипов (M)", app.toggle_mute),
            ("Удалить", "delete", "Удалить выбранные клипы (Delete)", app.delete_selected),
        ]:
            FlatButton(bar, text, icon=icon, command=cmd, kind="ghost", tip=tip, padx=8).pack(side="left",
                                                                                           padx=(0, px(2)))
        FlatButton(bar, "Вписать", icon="fit", command=self.fit, kind="ghost", padx=8,
                   tip="Показать весь таймлайн (\\)").pack(side="right")
        FlatButton(bar, icon="zoomin", command=lambda: self.zoom(1.3), kind="ghost", padx=6,
                   tip="Приблизить (+ или Ctrl+колесо)").pack(side="right")
        self.zoom_var = tk.DoubleVar(value=50.0)
        self._zoom_guard = False
        self.zoom_scale = dark_scale(bar, from_=0, to=100, resolution=0.5, length=px(120), variable=self.zoom_var,
                                     command=self._on_zoom_scale)
        self.zoom_scale.pack(side="right", padx=px(4))
        FlatButton(bar, icon="zoomout", command=lambda: self.zoom(1 / 1.3), kind="ghost", padx=6,
                   tip="Отдалить (−)").pack(side="right")
        self.info = tk.Label(bar, text="", bg=C["panel"], fg=C["dim"], font=F["small"])
        self.info.pack(side="right", padx=px(14))

        self.canvas = tk.Canvas(self.frame, bg=C["track"], height=self.TRACK_Y + self.TRACK_H + px(14),
                                highlightthickness=0, bd=0)
        self.canvas.pack(fill="x")
        self.hbar = ttk.Scrollbar(self.frame, orient="horizontal", command=self._on_scrollbar,
                                  style="Dark.Horizontal.TScrollbar")
        self.hbar.pack(fill="x", padx=px(8), pady=(px(2), px(6)))

        self.pps = 50.0
        self.scroll_x = 0.0
        self.auto_fit = True
        self.drag = None
        self.gap = None          # (индекс клипа, сдвиг в px) — пока тянут левый край
        self.insert_at = None    # куда вставится клип при перетаскивании
        self.ghost_x = None
        self.trim_tip = None
        self.boxes = []
        self._redraw_job = None
        self._autoscroll_job = None
        self._last_x = None
        c = self.canvas
        c.bind("<Configure>", lambda e: self.on_model_change())
        c.bind("<ButtonPress-1>", self._press)
        c.bind("<B1-Motion>", self._motion)
        c.bind("<ButtonRelease-1>", self._release)
        c.bind("<Motion>", self._hover)
        c.bind("<Leave>", lambda e: c.configure(cursor=""))
        c.bind("<Button-3>", self._context)
        c.bind("<MouseWheel>", self._wheel)

    # --- координаты и масштаб
    def width(self):
        return max(self.canvas.winfo_width(), 100)

    def x_of(self, t):
        return self.PAD + t * self.pps - self.scroll_x

    def t_of(self, x):
        return (x - self.PAD + self.scroll_x) / self.pps

    def content_w(self):
        return 2 * self.PAD + self.app.total() * self.pps + self.width() * 0.3

    def _fit_pps(self):
        return clamp((self.width() - 2 * self.PAD - px(30)) / max(self.app.total(), 1.0), 0.01, MAX_PPS)

    def min_pps(self):
        return min(self._fit_pps(), 20.0)

    def _clamp_scroll(self):
        self.scroll_x = clamp(self.scroll_x, 0.0, max(0.0, self.content_w() - self.width()))

    def on_model_change(self):
        if self.auto_fit:
            self.pps = self._fit_pps()
            self.scroll_x = 0.0
        else:
            self.pps = clamp(self.pps, self.min_pps(), MAX_PPS)
        self._clamp_scroll()
        self._sync_zoom()
        self.redraw()

    def fit(self):
        self.auto_fit = True
        self.on_model_change()

    def zoom(self, factor, anchor_x=None):
        self.set_pps(self.pps * factor, anchor_x)

    def set_pps(self, p, anchor_x=None):
        W = self.width()
        if anchor_x is None:
            xp = self.x_of(self.app.playhead)
            anchor_x = xp if 0 <= xp <= W else W / 2
        t = self.t_of(anchor_x)
        self.pps = clamp(p, self.min_pps(), MAX_PPS)
        self.scroll_x = self.PAD + t * self.pps - anchor_x
        self.auto_fit = False
        self._clamp_scroll()
        self._sync_zoom()
        self.redraw()

    def _sync_zoom(self):
        lo = self.min_pps()
        span = math.log(MAX_PPS / lo) if MAX_PPS > lo else 1.0
        v = 100.0 * math.log(max(self.pps, lo) / lo) / span if span else 0.0
        self._zoom_guard = True
        self.zoom_var.set(round(clamp(v, 0.0, 100.0), 1))
        self._zoom_guard = False

    def _on_zoom_scale(self, v):
        if self._zoom_guard:
            return
        lo = self.min_pps()
        self.set_pps(lo * (MAX_PPS / lo) ** (float(v) / 100.0))

    def _on_scrollbar(self, *args):
        cw = self.content_w()
        if args[0] == "moveto":
            self.scroll_x = float(args[1]) * cw
        elif args[0] == "scroll":
            step = self.width() * 0.9 if args[2] == "pages" else px(40)
            self.scroll_x += int(args[1]) * step
        self._clamp_scroll()
        self.redraw()

    def _wheel(self, ev):
        if ev.state & 0x4:
            self.zoom(1.2 ** (ev.delta / 120.0), ev.x)
        else:
            self.scroll_x -= ev.delta
            self._clamp_scroll()
            self.redraw()

    def follow(self):
        """Во время воспроизведения прокручивает таймлайн за курсором."""
        x, W = self.x_of(self.app.playhead), self.width()
        if x > W - px(30) or x < 0:
            self.scroll_x = self.PAD + self.app.playhead * self.pps - W * 0.15
            self._clamp_scroll()
            self.redraw_now()

    # --- отрисовка
    def redraw(self):
        if self._redraw_job is None:
            self._redraw_job = self.canvas.after_idle(self.redraw_now)

    def redraw_now(self):
        if self._redraw_job is not None:
            try:
                self.canvas.after_cancel(self._redraw_job)
            except tk.TclError:
                pass
            self._redraw_job = None
        c, app = self.canvas, self.app
        c.delete("all")
        W, H = self.width(), max(c.winfo_height(), 50)
        y0, y1 = self.TRACK_Y, self.TRACK_Y + self.TRACK_H
        self._draw_ruler(W)
        c.create_rectangle(0, y0, W, y1, fill=C["track"], outline="")
        L = app.layout()
        if not L:
            c.create_text(W / 2, (y0 + y1) / 2, fill=C["faint"], font=F["ui"],
                          text="Перетащите сюда видео из медиатеки или из Проводника")
        gap_idx, gap_px = self.gap if self.gap else (None, 0.0)
        boxes = []
        for e in L:
            off = gap_px if gap_idx is not None and e.index >= gap_idx else 0.0
            x0, x1 = self.x_of(e.start) + off, self.x_of(e.end) + off
            boxes.append((e, x0, x1))
            if x1 < 0 or x0 > W:
                continue
            m = app.media.get(e.clip["mid"])
            c.create_rectangle(x0, y0, x1, y1, fill=C["clip"], outline="")
            if m:
                self._draw_thumbs(e, m, x0, x1, y0, W)
                self._draw_wave(e, m, x0, x1, y0 + self.STRIP_H, y1, W)
        # прячем кадры, вылезшие за край клипа (в промежутках и после конца)
        prev = None
        for e, x0, x1 in boxes:
            if prev is not None and x0 > prev + 0.5:
                c.create_rectangle(prev, y0, x0, y1, fill=C["track"], outline="")
            prev = x1
        if prev is not None and prev < W:
            c.create_rectangle(prev, y0, W, y1, fill=C["track"], outline="")
        for e, x0, x1 in boxes:
            if x1 < 0 or x0 > W:
                continue
            self._draw_clip_overlay(e, x0, x1, y0, y1)
        if self.insert_at is not None:
            idx = self.insert_at
            t = L[idx].start if idx < len(L) else app.total()
            x = self.x_of(t)
            c.create_line(x, y0 - px(4), x, y1 + px(4), fill=C["accent"], width=px(3))
            if self.ghost_x is not None:
                gw = px(70)
                c.create_rectangle(self.ghost_x - gw / 2, y0 + px(6), self.ghost_x + gw / 2, y1 - px(6),
                                   fill=C["accent"], stipple="gray50", outline=C["accent"])
        if self.trim_tip:
            tx, text = self.trim_tip
            tid = c.create_text(clamp(tx, px(80), W - px(80)), self.RULER_H / 2, text=text, fill="#ffffff",
                                font=F["small"])
            bb = c.bbox(tid)
            c.create_rectangle(bb[0] - px(6), bb[1] - px(2), bb[2] + px(6), bb[3] + px(2), fill=C["accent"],
                               outline="")
            c.tag_raise(tid)
        self.boxes = boxes
        self.draw_playhead()
        cw = self.content_w()
        self.hbar.set(self.scroll_x / cw, min(1.0, (self.scroll_x + W) / cw))
        n = len(app.clips)
        self.info.configure(text=f"{n} клип(ов) · {fmt_time(app.total())}" if n else "")

    def _draw_ruler(self, W):
        c = self.canvas
        c.create_rectangle(0, 0, W, self.RULER_H, fill=C["ruler"], outline="")
        c.create_line(0, self.RULER_H, W, self.RULER_H, fill=C["line"])
        steps = [0.1, 0.2, 0.5, 1, 2, 5, 10, 15, 30, 60, 120, 300, 600, 900, 1800, 3600, 7200]
        step = next((s for s in steps if s * self.pps >= px(80)), steps[-1])
        lead = f"{step:g}"[0]
        sub = 5 if lead in "15" and step not in (15, 1800, 900) else 4 if lead == "2" else 3 if step in (15, 30, 900, 1800) else 4
        minor = step / sub
        k0 = max(0, int(math.floor(self.t_of(0) / minor)))
        k1 = int(math.ceil(self.t_of(W) / minor))
        for k in range(k0, k1 + 1):
            t = k * minor
            x = self.x_of(t)
            major = k % sub == 0
            c.create_line(x, self.RULER_H - (px(9) if major else px(4)), x, self.RULER_H,
                          fill=C["dim"] if major else C["faint"])
            if major:
                m, s = divmod(t, 60)
                h, m = divmod(int(m), 60)
                if step < 1:
                    label = f"{h}:{m:02d}:{s:04.1f}" if h else f"{m}:{s:04.1f}"
                elif h:
                    label = f"{h}:{m:02d}:{int(round(s)):02d}"
                else:
                    label = f"{m}:{int(round(s)):02d}"
                c.create_text(x + px(4), px(4), text=label, anchor="nw", fill=C["dim"], font=F["tiny"])

    def _draw_thumbs(self, e, m, x0, x1, y0, W):
        thumbs = m.get("thumbs")
        if not thumbs:
            if m["hasVideo"] and x1 - x0 > px(30):
                glyph, fnt = icon_spec("video")
                self.canvas.create_text(max(x0, 0) + px(16), y0 + self.STRIP_H / 2, text=glyph, font=fnt,
                                        fill=C["faint"])
            return
        tw, n = m["thumb_w"], len(thumbs)
        j0 = max(0, int((max(x0, 0) - x0) // tw))
        j1 = int((min(x1, W) - x0) // tw) + 1
        for j in range(j0, j1):
            tx = x0 + j * tw
            if tx >= x1:
                break
            tc = e.clip["in"] + (j * tw + tw / 2) / self.pps
            k = int(clamp(tc / max(m["duration"], 1e-3) * n, 0, n - 1))
            self.canvas.create_image(tx, y0 + 1, image=thumbs[k], anchor="nw")

    def _draw_wave(self, e, m, x0, x1, wy0, wy1, W):
        c = self.canvas
        c.create_rectangle(x0, wy0, x1, wy1, fill="#1c1a33", outline="")
        peaks = m.get("peaks")
        if not m["hasAudio"] or not peaks:
            return
        mid, amp = (wy0 + wy1) / 2, (wy1 - wy0) / 2 - 1
        gain = 0.0 if e.clip["muted"] else min(1.0, e.clip["volume"])
        a, b = int(max(x0, 0)), int(min(x1, W))
        if b - a < 2:
            return
        step = 2
        top, bottom = [], []
        n = len(peaks)
        for x in range(a, b + 1, step):
            ta = e.clip["in"] + (x - x0) / self.pps
            ia = int(ta * PEAKS_PER_SEC)
            ib = max(ia + 1, int((ta + step / self.pps) * PEAKS_PER_SEC))
            v = max(peaks[ia:ib]) if 0 <= ia < n else 0
            hgt = max(0.5, v / 255.0 * amp * gain)
            top += [x, mid - hgt]
            bottom += [x, mid + hgt]
        pts = top
        for i in range(len(bottom) - 2, -1, -2):
            pts += [bottom[i], bottom[i + 1]]
        c.create_polygon(pts, fill=C["wave_mute"] if e.clip["muted"] else C["wave"], outline="")

    def _draw_clip_overlay(self, e, x0, x1, y0, y1):
        c, app = self.canvas, self.app
        clip = e.clip
        sel = clip["uid"] in app.selection
        m = app.media.get(clip["mid"])
        if sel:
            c.create_rectangle(x0 + 1, y0 + 1, x1 - 1, y1 - 1, outline=C["accent"], width=px(2))
        else:
            c.create_rectangle(x0 + 0.5, y0 + 0.5, x1 - 0.5, y1 - 0.5, outline=C["clip_line"], width=1)
        wbox = x1 - x0
        if wbox > px(46):
            name = m["name"] if m else "файл не найден"
            label = ellipsize(f"{name}  {fmt_short(clip['out'] - clip['in'])}", F["tiny"], wbox - px(22))
            if label:
                tx = max(x0, 0) + px(6) if x0 < 0 < x1 - px(60) else x0 + px(6)
                tid = c.create_text(tx, y0 + px(4), text=label, anchor="nw", fill=C["text"], font=F["tiny"])
                bb = c.bbox(tid)
                c.create_rectangle(bb[0] - px(3), bb[1] - 1, bb[2] + px(3), bb[3] + 1, fill="#0e0e14", outline="")
                c.tag_raise(tid)
        if clip["muted"] and wbox > px(24):
            glyph, fnt = icon_spec("mute")
            tid = c.create_text(x1 - px(8), y0 + px(5), text=glyph, anchor="ne", fill=C["danger"], font=fnt)
            bb = c.bbox(tid)
            c.create_rectangle(bb[0] - 2, bb[1] - 1, bb[2] + 2, bb[3] + 1, fill="#0e0e14", outline="")
            c.tag_raise(tid)
        if sel and wbox > px(18):  # ручки обрезки
            hy0, hy1 = y0 + self.TRACK_H * 0.3, y1 - self.TRACK_H * 0.3
            c.create_rectangle(x0 + px(3), hy0, x0 + px(6), hy1, fill="#ffffff", outline="")
            c.create_rectangle(x1 - px(6), hy0, x1 - px(3), hy1, fill="#ffffff", outline="")

    def draw_playhead(self):
        c = self.canvas
        c.delete("ph")
        x = self.x_of(self.app.playhead)
        if -px(8) <= x <= self.width() + px(8):
            H = max(c.winfo_height(), 50)
            c.create_line(x, 0, x, H, fill=C["playhead"], width=px(2), tags="ph")
            k = px(6)
            c.create_polygon(x - k, 0, x + k, 0, x + k, k + px(2), x, 2 * k + px(2), x - k, k + px(2),
                             fill=C["playhead"], outline="", tags="ph")

    # --- попадание мышью
    def _hit(self, x, y):
        if y < self.RULER_H:
            return "ruler", None
        if self.TRACK_Y <= y <= self.TRACK_Y + self.TRACK_H:
            for e, x0, x1 in self.boxes:
                if x0 <= x < x1:
                    edge = min(self.EDGE, (x1 - x0) / 3)
                    if x - x0 <= edge:
                        return "edge-l", e
                    if x1 - x <= edge:
                        return "edge-r", e
                    return "clip", e
        return "empty", None

    def index_at(self, x):
        t = self.t_of(x)
        return sum(1 for e in self.app.layout() if (e.start + e.end) / 2 < t)

    def _hover(self, ev):
        if self.drag:
            return
        kind, _ = self._hit(ev.x, ev.y)
        self.canvas.configure(cursor={"edge-l": "sb_h_double_arrow", "edge-r": "sb_h_double_arrow",
                                      "clip": "hand2"}.get(kind, ""))

    def _press(self, ev):
        self.canvas.focus_set()
        app = self.app
        kind, e = self._hit(ev.x, ev.y)
        self._last_x = ev.x
        if kind in ("ruler", "empty"):
            app.pause()
            if kind == "empty":
                app.select([])
            self.drag = {"type": "scrub"}
            self._scrub(ev.x)
        elif kind in ("edge-l", "edge-r"):
            app.pause()
            clip = e.clip
            m = app.media.get(clip["mid"]) or {"duration": clip["out"], "fps": 30.0}
            if clip["uid"] not in app.selection:
                app.select([clip["uid"]])
            self.drag = {"type": "trim", "side": kind[-1], "clip": clip, "index": e.index, "start": e.start,
                         "x0": ev.x, "in": clip["in"], "out": clip["out"], "dur": m["duration"],
                         "fps": m.get("fps") or 30.0, "snap": app.begin_transient()}
        elif kind == "clip":
            self.drag = {"type": "clip", "entry": e, "x0": ev.x, "moved": False,
                         "add": bool(ev.state & 0x5)}

    def _motion(self, ev):
        self._last_x = ev.x
        if self._apply_drag(ev.x):
            self._autoscroll_check(ev.x)

    def _apply_drag(self, x):
        d = self.drag
        if not d:
            return False
        if d["type"] == "scrub":
            self._scrub(x)
        elif d["type"] == "trim":
            self._trim(x)
        elif d["type"] == "clip":
            if not d["moved"] and abs(x - d["x0"]) > px(5):
                d["moved"] = True
                self.app.pause()
                self.app.select([d["entry"].clip["uid"]])
            if d["moved"]:
                self.insert_at = self.index_at(x)
                self.ghost_x = x
                self.redraw_now()
            return d["moved"]  # простой щелчок по клипу не должен прокручивать таймлайн
        return True

    def _scrub(self, x):
        app = self.app
        t = clamp(self.t_of(x), 0.0, app.total())
        for e in app.layout():  # прилипание к стыкам клипов
            for b in (e.start, e.end):
                if abs(self.x_of(b) - x) <= px(6):
                    t = b
        app.seek(t)

    def _trim(self, x):
        d, app = self.drag, self.app
        clip = d["clip"]
        dt = (x - d["x0"]) / self.pps
        ph = app.playhead
        snap_px = px(8)
        if d["side"] == "l":
            ni = clamp(d["in"] + dt, 0.0, d["out"] - MIN_CLIP)
            if abs(d["start"] + (ni - d["in"]) - ph) * self.pps < snap_px:
                ni = clamp(d["in"] + (ph - d["start"]), 0.0, d["out"] - MIN_CLIP)
            clip["in"] = ni
            self.gap = (d["index"], (ni - d["in"]) * self.pps)
            app.peek(clip["mid"], ni)
            self.trim_tip = (x, f"начало {fmt_time(ni)} · длительность {fmt_time(clip['out'] - ni)}")
        else:
            no = clamp(d["out"] + dt, d["in"] + MIN_CLIP, d["dur"])
            if abs(d["start"] + (no - d["in"]) - ph) * self.pps < snap_px:
                no = clamp(d["in"] + (ph - d["start"]), d["in"] + MIN_CLIP, d["dur"])
            clip["out"] = no
            app.peek(clip["mid"], max(clip["in"], no - 1.0 / max(1.0, d["fps"])))
            self.trim_tip = (x, f"конец {fmt_time(no)} · длительность {fmt_time(no - clip['in'])}")
        self.redraw_now()

    def _release(self, _ev):
        d, self.drag = self.drag, None
        self._stop_autoscroll()
        if not d:
            return
        app = self.app
        if d["type"] == "trim":
            self.gap = None
            self.trim_tip = None
            app.commit_transient(d["snap"])
        elif d["type"] == "clip":
            uid = d["entry"].clip["uid"]
            if d["moved"]:
                to, self.insert_at, self.ghost_x = self.insert_at, None, None
                if to is None or not app.move_clip(uid, to):
                    self.redraw()
            elif d["add"]:
                app.toggle_select(uid)
            else:
                app.select([uid])

    def _autoscroll_check(self, x):
        W, zone = self.width(), px(30)
        if (x < zone or x > W - zone) and self._autoscroll_job is None:
            self._autoscroll_job = self.canvas.after(30, self._autoscroll_step)

    def _stop_autoscroll(self):
        if self._autoscroll_job is not None:
            self.canvas.after_cancel(self._autoscroll_job)
            self._autoscroll_job = None

    def _autoscroll_step(self):
        self._autoscroll_job = None
        if not self.drag or self._last_x is None:
            return
        if self.drag["type"] == "clip" and not self.drag["moved"]:
            return
        x, W, zone = self._last_x, self.width(), px(30)
        speed = (x - zone) if x < zone else (x - (W - zone)) if x > W - zone else 0
        if not speed:
            return
        old = self.scroll_x
        self.scroll_x += speed * 0.8
        self._clamp_scroll()
        if self.drag["type"] == "trim":
            self.drag["x0"] -= self.scroll_x - old  # край держится под курсором
        self._apply_drag(x)
        self.redraw_now()
        self._autoscroll_job = self.canvas.after(30, self._autoscroll_step)

    def _context(self, ev):
        kind, e = self._hit(ev.x, ev.y)
        if not e:
            return
        app = self.app
        uid = e.clip["uid"]
        if uid not in app.selection:
            app.select([uid])
        t = clamp(self.t_of(ev.x), e.start, e.end)
        sel = [c for c in app.clips if c["uid"] in app.selection]
        all_muted = bool(sel) and all(c["muted"] for c in sel)  # то же правило, что и в toggle_mute

        def build(menu):
            menu.add_command(label="Разрезать здесь", command=lambda: app.split_at(t))
            menu.add_command(label="Дублировать", accelerator="Ctrl+D", command=app.duplicate)
            menu.add_command(label="Включить звук" if all_muted else "Выключить звук", accelerator="M",
                             command=app.toggle_mute)
            menu.add_separator()
            menu.add_command(label="Удалить", accelerator="Del", command=app.delete_selected)
        popup_menu(self.canvas, build, ev.x_root, ev.y_root)

    # --- перетаскивание из медиатеки и Проводника
    def over(self, x_root, y_root):
        return self.canvas.winfo_containing(x_root, y_root) is self.canvas

    def drag_hover(self, x_root, y_root):
        if self.over(x_root, y_root):
            self.insert_at = self.index_at(x_root - self.canvas.winfo_rootx())
            self.ghost_x = None
            self.redraw_now()
        elif self.insert_at is not None:
            self.insert_at = None
            self.redraw_now()

    def drop_media(self, mid, x_root, y_root):
        over = self.over(x_root, y_root)
        idx = self.index_at(x_root - self.canvas.winfo_rootx()) if over else None
        self.insert_at = None
        self.redraw()
        if over:
            self.app.add_to_timeline([mid], idx)


# ------------------------------------------------------------- экспорт

class ExportDialog:
    def __init__(self, app):
        self.app = app
        self.job: ExportJob | None = None
        self.src = app.first_video_media()
        win = self.win = tk.Toplevel(app.root)
        win.withdraw()
        win.title("Экспорт видео")
        win.configure(bg=C["panel"])
        win.resizable(False, False)
        win.transient(app.root)
        win.protocol("WM_DELETE_WINDOW", self.close)
        win.bind("<Escape>", lambda e: (self.close(), "break")[1])  # не даём Escape снять выделение клипов
        prefs = app.settings.get("export", {}) if isinstance(app.settings.get("export"), dict) else {}

        tk.Label(win, text="Экспорт видео", font=F["title"], bg=C["panel"], fg=C["text"]).pack(
            anchor="w", padx=px(22), pady=(px(18), 0))
        tk.Label(win, text=f"Длительность {fmt_time(app.total())} · клипов: {len(app.clips)}", font=F["small"],
                 bg=C["panel"], fg=C["dim"]).pack(anchor="w", padx=px(22))

        self.form = form = tk.Frame(win, bg=C["panel"])
        form.pack(fill="x", padx=px(22), pady=(px(12), 0))

        def label(text):
            tk.Label(form, text=text, font=F["bold"], bg=C["panel"], fg=C["text"]).pack(anchor="w",
                                                                                       pady=(px(12), px(4)))

        label("Файл")
        row = tk.Frame(form, bg=C["panel"])
        row.pack(fill="x")
        self.path_var = tk.StringVar(value=self._default_path(".mp4"))
        self.confirmed_path = None  # путь, замену которого пользователь уже подтвердил в окне «Сохранить как»
        tk.Entry(row, textvariable=self.path_var, bg=C["panel2"], fg=C["text"], insertbackground=C["text"],
                 relief="flat", font=F["ui"], highlightthickness=1, highlightbackground=C["panel2"],
                 highlightcolor=C["accent"], width=52).pack(side="left", fill="x", expand=True, ipady=px(4))
        FlatButton(row, "Изменить…", command=self._browse).pack(side="left", padx=(px(8), 0))

        sw, sh = (self.src["width"], self.src["height"]) if self.src else (1920, 1080)
        short = min(sw, sh)
        res_opts = [("480", "480p"), ("720", "720p"), ("1080", "1080p")]
        if short >= 1440:
            res_opts.append(("2160", "4K"))
        res_opts.append(("source", "Исходное"))
        default_res = prefs.get("res") if prefs.get("res") in dict(res_opts) else ("1080" if short >= 1080 else "source")
        label("Разрешение")
        self.res_var = tk.StringVar(value=default_res)
        self.res_seg = Segmented(form, res_opts, self.res_var, command=self._update)
        self.res_seg.pack(anchor="w")

        label("Качество")
        self.q_var = tk.StringVar(value=prefs.get("quality") if prefs.get("quality") in QUALITY else "standard")
        self.q_seg = Segmented(form, [("high", "Высокое"), ("standard", "Стандартное"), ("small", "Меньше размер")],
                               self.q_var, command=self._update)
        self.q_seg.pack(anchor="w")

        label("Частота кадров")
        src_fps = self.src["fps"] if self.src else 30.0
        fps_opts = [("source", f"Как в видео ({fmt_fps(src_fps)})"), ("24", "24"), ("25", "25"), ("30", "30"),
                    ("60", "60")]
        self.fps_var = tk.StringVar(value=prefs.get("fps") if prefs.get("fps") in dict(fps_opts) else "source")
        self.fps_seg = Segmented(form, fps_opts, self.fps_var, command=self._update)
        self.fps_seg.pack(anchor="w")

        self.copy_ok, why = self._copy_possible()
        self.copy_var = tk.BooleanVar(value=False)
        cb = tk.Checkbutton(form, text="Быстро, без перекодирования", variable=self.copy_var, command=self._on_copy,
                            bg=C["panel"], fg=C["text"], selectcolor=C["panel2"], activebackground=C["panel"],
                            activeforeground=C["text"], disabledforeground=C["faint"], font=F["ui"],
                            highlightthickness=0, bd=0, cursor="hand2")
        cb.pack(anchor="w", pady=(px(14), 0))
        hint = ("Видео копируется без потери качества и в разы быстрее. Но каждый клип начинается с ближайшего "
                "ключевого кадра, поэтому может начаться чуть раньше (обычно на долю секунды). "
                "Формат кадра и разрешение не меняются."
                if self.copy_ok else f"Недоступно: {why}.")
        if not self.copy_ok:
            cb.configure(state="disabled")
        tk.Label(form, text=hint, font=F["small"], bg=C["panel"], fg=C["dim"], wraplength=px(520),
                 justify="left").pack(anchor="w", padx=(px(22), 0))

        self.summary = tk.Label(form, text="", font=F["small"], bg=C["panel"], fg=C["accent_hi"])
        self.summary.pack(anchor="w", pady=(px(14), 0))

        self.buttons = tk.Frame(win, bg=C["panel"])
        self.buttons.pack(fill="x", padx=px(22), pady=px(18))
        FlatButton(self.buttons, "Экспортировать", icon="export", command=self.start, kind="primary").pack(side="right")
        FlatButton(self.buttons, "Отмена", command=self.close).pack(side="right", padx=px(8))

        self.prog = tk.Frame(win, bg=C["panel"])
        self.stage_lbl = tk.Label(self.prog, text="", font=F["ui"], bg=C["panel"], fg=C["text"], wraplength=px(540),
                                  justify="left")
        self.stage_lbl.pack(anchor="w")
        self.bar = ttk.Progressbar(self.prog, style="Accent.Horizontal.TProgressbar", maximum=1000,
                                   length=px(540))
        self.bar.pack(fill="x", pady=px(10))
        self.pct_lbl = tk.Label(self.prog, text="", font=F["small"], bg=C["panel"], fg=C["dim"])
        self.pct_lbl.pack(anchor="w")
        self.prog_btns = tk.Frame(self.prog, bg=C["panel"])
        self.prog_btns.pack(fill="x", pady=(px(16), 0))

        self._update()
        app.dark_titlebar(win)
        win.update_idletasks()
        rx, ry = app.root.winfo_rootx(), app.root.winfo_rooty()
        x = rx + (app.root.winfo_width() - win.winfo_reqwidth()) // 2
        y = ry + (app.root.winfo_height() - win.winfo_reqheight()) // 3
        win.geometry(f"+{max(0, x)}+{max(0, y)}")
        win.deiconify()
        win.grab_set()
        win.focus_set()

    def _copy_ext(self):
        m = self.app.media.get(self.app.clips[0]["mid"]) if self.app.clips else None
        ext = os.path.splitext(m["path"])[1].lower() if m else ""
        return ext if ext in (".mp4", ".mov", ".m4v", ".mkv") else ".mkv"  # в webm нельзя положить AAC

    def _copy_possible(self):
        if not self.app.ffprobe:
            return False, "не найден ffprobe"
        ms = [self.app.media.get(c["mid"]) for c in self.app.clips]
        if not ms or any(m is None for m in ms):
            return False, "есть клипы без файла"
        if not all(m["hasVideo"] for m in ms):
            return False, "на таймлайне есть аудиофайлы"
        keys = {(m["vcodec"], m["width"], m["height"], m.get("pix_fmt"), m.get("profile")) for m in ms}
        if len(keys) > 1:
            return False, "клипы из файлов разного формата — нужно перекодирование"
        return True, ""

    def _default_path(self, ext):
        folder = existing_dir(self.app.settings.get("lastExportDir")) or videos_dir()
        return unique_path(os.path.join(folder, sanitize_filename(self.app.name) + ext))

    def _ext(self):
        return self._copy_ext() if self.copy_var.get() else ".mp4"

    def _browse(self):
        cur = self.path_var.get().strip()
        ext = self._ext()
        path = filedialog.asksaveasfilename(
            parent=self.win, title="Сохранить видео как", defaultextension=ext,
            initialdir=existing_dir(os.path.dirname(cur)) or videos_dir(),
            initialfile=os.path.basename(cur) or sanitize_filename(self.app.name) + ext,
            filetypes=[("Видео", "*" + ext)], confirmoverwrite=True)
        if path:
            path = os.path.normpath(path)
            confirmed = os.path.normcase(path)  # Windows спросил о замене именно этого имени
            if os.path.splitext(path)[1].lower() != ext:
                path += ext
            self.path_var.set(path)
            self.confirmed_path = confirmed if os.path.normcase(path) == confirmed else None

    def _on_copy(self):
        cur = self.path_var.get().strip()
        base = os.path.splitext(cur)[0] if cur else os.path.splitext(self._default_path(".mp4"))[0]
        self.path_var.set(base + self._ext())
        on = not self.copy_var.get()
        for seg in (self.res_seg, self.q_seg, self.fps_seg):
            seg.set_enabled(on)
        self._update()

    def out_size(self):
        app = self.app
        sw, sh = (self.src["width"], self.src["height"]) if self.src else (1920, 1080)
        ar = app.project_aspect()
        res = self.res_var.get()
        if res == "source" and app.ratio == "source":
            return even(sw), even(sh)
        short = min(sw, sh) if res == "source" else int(res)
        if ar >= 1:
            return even(short * ar), even(short)
        return even(short), even(short / ar)

    def out_fps(self):
        v = self.fps_var.get()
        if v != "source":
            return v
        f = self.src["fps"] if self.src else 30.0
        for nominal in (24, 30, 60, 120):
            if abs(f - nominal * 1000 / 1001) < 0.01:
                return f"{nominal * 1000}/1001"
        f = min(f, 120.0)
        return str(int(round(f))) if abs(f - round(f)) < 0.01 else f"{f:.3f}"

    def _update(self):
        if self.copy_var.get():
            self.summary.configure(text="Видео без перекодирования · исходные размер и частота кадров · звук AAC")
        else:
            w, h = self.out_size()
            fps = parse_rate(self.out_fps())
            self.summary.configure(text=f"Итог: {w}×{h} · {fmt_fps(fps)} к/с · H.264 / AAC · MP4")

    def start(self):
        app = self.app
        out = os.path.normpath(self.path_var.get().strip()) if self.path_var.get().strip() else ""
        if not out or not os.path.isabs(out):
            messagebox.showwarning("Экспорт", "Укажите полный путь к файлу.", parent=self.win)
            return
        if self.copy_var.get():
            ok, why = self._copy_possible()  # таймлайн мог измениться, пока окно было открыто
            if not ok:
                messagebox.showwarning("Экспорт", f"Быстрый режим сейчас недоступен: {why}.", parent=self.win)
                return
        ext = os.path.splitext(out)[1].lower()
        allowed = (".mp4", ".mov", ".m4v", ".mkv") if self.copy_var.get() else (".mp4", ".mov", ".mkv")
        if ext not in allowed:
            out += self._ext()
        if not os.path.isdir(os.path.dirname(out)):
            messagebox.showwarning("Экспорт", "Такой папки нет.", parent=self.win)
            return
        sources = {os.path.normcase(app.media[c["mid"]]["path"]) for c in app.clips if c["mid"] in app.media}
        if os.path.normcase(out) in sources:
            messagebox.showwarning("Экспорт", "Нельзя перезаписать исходное видео — выберите другое имя.",
                                   parent=self.win)
            return
        if os.path.exists(out) and os.path.normcase(out) != self.confirmed_path:
            if not messagebox.askyesno("Экспорт", f"Файл уже существует:\n{out}\n\nЗаменить его?", parent=self.win):
                return
        segs = [{"m": app.media[c["mid"]], "in": c["in"], "out": c["out"], "volume": c["volume"], "muted": c["muted"]}
                for c in app.clips if c["mid"] in app.media]
        mode = "copy" if self.copy_var.get() else "reencode"
        w, h = self.out_size()
        app.settings.set("export", {"res": self.res_var.get(), "quality": self.q_var.get(), "fps": self.fps_var.get()})
        self.job = ExportJob(app.ffmpeg, segs, out, mode, w, h, self.out_fps(), self.q_var.get(),
                             ffprobe=app.ffprobe).start()
        self.form.pack_forget()
        self.buttons.pack_forget()
        self.prog.pack(fill="x", padx=px(22), pady=(px(14), px(20)))
        self._set_prog_buttons([("Отменить", self._cancel, "normal")])
        self._poll()

    def _set_prog_buttons(self, items):
        for w in self.prog_btns.winfo_children():
            w.destroy()
        for text, cmd, kind in reversed(items):
            FlatButton(self.prog_btns, text, command=cmd, kind=kind).pack(side="right", padx=(px(8), 0))

    def _poll(self):
        j = self.job
        if j is None or not self.win.winfo_exists():
            return
        self.bar["value"] = int(j.progress * 1000)
        elapsed = time.time() - j.started
        if j.state == "running":
            eta = ""
            if j.progress > 0.03:
                eta = f" · осталось ≈ {fmt_short(elapsed / j.progress * (1 - j.progress))}"
            self.stage_lbl.configure(text=f"Сохраняем видео… {j.stage}")
            self.pct_lbl.configure(text=f"{j.progress * 100:.0f}% · прошло {fmt_short(elapsed)}{eta}")
            self.win.after(200, self._poll)
            return
        if j.state == "done":
            self.app.settings.set("lastExportDir", os.path.dirname(j.out))
            self.stage_lbl.configure(text=f"Готово! Видео сохранено:\n{j.out}")
            self.pct_lbl.configure(text=f"Заняло {fmt_short(elapsed)}")
            self._set_prog_buttons([("Открыть папку", lambda: reveal_in_explorer(j.out), "normal"),
                                    ("Готово", self.close, "primary")])
        elif j.state == "cancelled":
            self.close(force=True)
        else:
            self.stage_lbl.configure(text="Не удалось сохранить видео:\n" + (j.message or "неизвестная ошибка"),
                                     fg=C["danger"])
            self.pct_lbl.configure(text="")
            self._set_prog_buttons([("Назад", self._back, "normal"), ("Закрыть", self.close, "normal")])

    def _back(self):
        self.job = None
        self.prog.pack_forget()
        self.stage_lbl.configure(fg=C["text"])
        self.form.pack(fill="x", padx=px(22), pady=(px(12), 0))
        self.buttons.pack(fill="x", padx=px(22), pady=px(18))

    def _cancel(self):
        if self.job and self.job.state == "running":
            self.job.cancel()

    def running(self):
        return self.job is not None and self.job.state == "running"

    def close(self, force=False):
        if self.running() and not force:
            if not messagebox.askyesno("Экспорт", "Остановить экспорт?", parent=self.win):
                return
            self.job.cancel()
        try:
            self.win.grab_release()
        except tk.TclError:
            pass
        self.win.destroy()
        self.app.export_dialog = None


# --------------------------------------------------------- перетаскивание

def hook_file_drop(root, on_drop):
    """Принимает файлы, перетащенные из Проводника (WM_DROPFILES), без сторонних библиотек."""
    if not IS_WIN:
        return None
    try:
        import ctypes
        from ctypes import wintypes as wt
        user32, shell32 = ctypes.windll.user32, ctypes.windll.shell32
        LRESULT = ctypes.c_ssize_t
        WNDPROC = ctypes.WINFUNCTYPE(LRESULT, wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM)
        is64 = ctypes.sizeof(ctypes.c_void_p) == 8
        get_long = user32.GetWindowLongPtrW if is64 else user32.GetWindowLongW
        set_long = user32.SetWindowLongPtrW if is64 else user32.SetWindowLongW
        get_long.restype, get_long.argtypes = ctypes.c_void_p, [wt.HWND, ctypes.c_int]
        set_long.restype, set_long.argtypes = ctypes.c_void_p, [wt.HWND, ctypes.c_int, ctypes.c_void_p]
        user32.CallWindowProcW.restype = LRESULT
        user32.CallWindowProcW.argtypes = [ctypes.c_void_p, wt.HWND, wt.UINT, wt.WPARAM, wt.LPARAM]
        user32.GetParent.restype, user32.GetParent.argtypes = wt.HWND, [wt.HWND]
        user32.ClientToScreen.argtypes = [wt.HWND, ctypes.POINTER(wt.POINT)]
        shell32.DragQueryFileW.restype = wt.UINT
        shell32.DragQueryFileW.argtypes = [ctypes.c_void_p, wt.UINT, ctypes.c_wchar_p, wt.UINT]
        shell32.DragQueryPoint.argtypes = [ctypes.c_void_p, ctypes.POINTER(wt.POINT)]
        shell32.DragFinish.argtypes = [ctypes.c_void_p]
        shell32.DragAcceptFiles.argtypes = [wt.HWND, wt.BOOL]
        root.update_idletasks()
        hwnd = user32.GetParent(root.winfo_id()) or root.winfo_id()
        old_proc = get_long(hwnd, -4)

        def proc(h, msg, wparam, lparam):
            if msg == 0x0233:  # WM_DROPFILES
                try:
                    files = []
                    count = shell32.DragQueryFileW(wparam, 0xFFFFFFFF, None, 0)
                    for i in range(count):
                        size = shell32.DragQueryFileW(wparam, i, None, 0) + 1
                        buf = ctypes.create_unicode_buffer(size)
                        shell32.DragQueryFileW(wparam, i, buf, size)
                        files.append(buf.value)
                    pt = wt.POINT()
                    shell32.DragQueryPoint(wparam, ctypes.byref(pt))
                    user32.ClientToScreen(h, ctypes.byref(pt))
                    on_drop(files, pt.x, pt.y)
                except Exception:  # noqa: BLE001
                    log.exception("drop")
                finally:
                    shell32.DragFinish(wparam)
                return 0
            return user32.CallWindowProcW(old_proc, h, msg, wparam, lparam)

        callback = WNDPROC(proc)
        set_long(hwnd, -4, ctypes.cast(callback, ctypes.c_void_p))
        shell32.DragAcceptFiles(hwnd, True)
        return callback  # ссылку нужно хранить, иначе сборщик мусора удалит обработчик
    except Exception:  # noqa: BLE001
        log.exception("drag-and-drop недоступен")
        return None


def make_icon(size=32):
    """Значок окна: фиолетовый квадрат с белым треугольником (без файлов-картинок)."""
    bg, acc, white = (0x11, 0x12, 0x17), (0x7C, 0x5C, 0xFF), (0xFF, 0xFF, 0xFF)
    r = size * 0.22
    out = bytearray()
    for y in range(size):
        for x in range(size):
            cx = min(max(x + 0.5, r), size - r)
            cy = min(max(y + 0.5, r), size - r)
            inside = (x + 0.5 - cx) ** 2 + (y + 0.5 - cy) ** 2 <= r * r
            tri = size * 0.36 <= x + 0.5 <= size * 0.72 and \
                abs(y + 0.5 - size / 2) <= (size * 0.72 - (x + 0.5)) * 0.62
            out += bytes(white if inside and tri else acc if inside else bg)
    return ppm_header(size, size) + bytes(out)


# ------------------------------------------------------------- приложение

class App:
    def __init__(self, root, secondary=False):
        self.root = root
        self.secondary = secondary  # второе окно программы: без автосохранения, чтобы не затереть первое
        self.settings = Settings()
        self.ffmpeg = find_tool("ffmpeg")
        self.ffprobe = find_tool("ffprobe")
        self.media: dict[str, dict] = {}
        self.media_order: list[str] = []
        self.clips: list[dict] = []
        self.selection: set[str] = set()
        self.playhead = 0.0
        self.ratio = "16:9"
        self.name = "Мой проект"
        self.project_path = None
        self.undo_stack: list[str] = []
        self.redo_stack: list[str] = []
        self.ui_queue: queue.Queue = queue.Queue()
        self.quick_pool = concurrent.futures.ThreadPoolExecutor(2, thread_name_prefix="probe")
        self.asset_pool = concurrent.futures.ThreadPoolExecutor(2, thread_name_prefix="assets")
        self.export_dialog: ExportDialog | None = None
        self.pv_size = (640, 360)
        self.pv_photo = None
        self._pv_photo_size = None
        self._autosave_job = None
        self._still_job = None
        self._toast = None
        self._drop_cb = None
        self._ff_wait = 0
        self._autosave_ready = False  # автосохранение пишется только после восстановления прошлой работы
        self._load_gen = 0            # номер последней загрузки проекта: устаревшие загрузки отбрасываются
        self._loading = False
        self._loading_restored = False
        self._pending_imports = []
        self._saved_snap = None       # состояние на момент последнего сохранения/открытия проекта
        self._restart_job = None
        self._hint_text = ""
        self._ratio_var = None
        self.player = Player(self)
        self.grabber = Grabber(self)
        self._setup_style()
        self._build_ui()
        root.bind_all("<KeyPress>", self.on_key)
        root.bind_all("<ButtonPress>", self._click_focus, add="+")
        root.protocol("WM_DELETE_WINDOW", self.on_close)
        root.report_callback_exception = self._tk_error
        self._saved_snap = self._dirty_key()
        root.after(20, self._tick)
        root.after(60, self._after_start)

    # --- оформление
    def _setup_style(self):
        global UI_SCALE
        root = self.root
        UI_SCALE = max(1.0, root.winfo_fpixels("1i") / 96.0)
        fams = set(tkfont.families(root))
        ui = next((f for f in ("Segoe UI", "SF Pro Text", "Helvetica Neue", "DejaVu Sans") if f in fams),
                  tkfont.nametofont("TkDefaultFont").actual("family"))
        mono = next((f for f in ("Cascadia Mono", "Consolas", "Menlo", "DejaVu Sans Mono") if f in fams), "TkFixedFont")
        iconfam = next((f for f in ("Segoe Fluent Icons", "Segoe MDL2 Assets") if f in fams), None)
        sym = "Segoe UI Symbol" if "Segoe UI Symbol" in fams else ui
        F.update(
            ui=tkfont.Font(root, family=ui, size=10), small=tkfont.Font(root, family=ui, size=9),
            small_bold=tkfont.Font(root, family=ui, size=9, weight="bold"),
            tiny=tkfont.Font(root, family=ui, size=8), bold=tkfont.Font(root, family=ui, size=10, weight="bold"),
            title=tkfont.Font(root, family=ui, size=12, weight="bold"),
            brand=tkfont.Font(root, family=ui, size=13, weight="bold"),
            tc=tkfont.Font(root, family=mono, size=12), iconfam=iconfam,
            icon=tkfont.Font(root, family=iconfam or ui, size=11),
            icon_big=tkfont.Font(root, family=iconfam or ui, size=22), sym=tkfont.Font(root, family=sym, size=12),
        )
        st = ttk.Style(root)
        st.theme_use("clam")
        for orient in ("Horizontal", "Vertical"):
            name = f"Dark.{orient}.TScrollbar"
            st.layout(name, [(f"{orient}.Scrollbar.trough", {"sticky": "nswe", "children": [
                (f"{orient}.Scrollbar.thumb", {"expand": "1", "sticky": "nswe"})]})])
            st.configure(name, background=C["panel3"], troughcolor=C["panel"], bordercolor=C["panel"],
                         lightcolor=C["panel3"], darkcolor=C["panel3"], gripcount=0, arrowsize=px(10),
                         relief="flat")
            st.map(name, background=[("pressed", C["dim"]), ("active", C["faint"])])
        st.configure("Accent.Horizontal.TProgressbar", background=C["accent"], troughcolor=C["panel3"],
                     bordercolor=C["panel3"], lightcolor=C["accent"], darkcolor=C["accent"], thickness=px(10))
        root.option_add("*Menu.font", F["ui"])

    def dark_titlebar(self, win):
        if not IS_WIN:
            return
        try:
            import ctypes
            win.update_idletasks()
            hwnd = ctypes.windll.user32.GetParent(win.winfo_id())
            val = ctypes.c_int(1)
            for attr in (20, 19):  # DWMWA_USE_IMMERSIVE_DARK_MODE
                if ctypes.windll.dwmapi.DwmSetWindowAttribute(hwnd, attr, ctypes.byref(val),
                                                              ctypes.sizeof(val)) == 0:
                    break
        except Exception:  # noqa: BLE001
            pass

    def _build_ui(self):
        r = self.root
        r.title(APP)
        r.configure(bg=C["bg"])
        # размер окна не больше рабочей области экрана (иначе при масштабе 125–150 % таймлайн уходит вниз)
        left, top, right, bottom = work_area_at(r, r.winfo_screenwidth() // 2, r.winfo_screenheight() // 2)
        area_w, area_h = right - left, bottom - top
        caption = px(40)
        w = min(px(1360), area_w - px(20))
        h = min(px(860), area_h - caption - px(10))
        r.minsize(min(px(1060), w), min(px(660), h))
        r.geometry(f"{w}x{h}+{left + (area_w - w) // 2}+{top + max(0, (area_h - h - caption) // 2)}")
        if IS_WIN and (w < px(1360) * 0.85 or h < px(860) * 0.85):
            try:
                r.state("zoomed")
            except tk.TclError:
                pass
        try:
            self._icon = tk.PhotoImage(data=make_icon(), format="PPM")
            r.iconphoto(True, self._icon)
        except tk.TclError:
            pass

        # верхняя панель
        top = self.topbar = tk.Frame(r, bg=C["panel"], height=px(52))
        top.pack(fill="x")
        top.pack_propagate(False)
        glyph, fnt = icon_spec("cut")
        tk.Label(top, text=glyph, font=fnt, bg=C["panel"], fg=C["accent_hi"]).pack(side="left", padx=(px(16), px(6)))
        tk.Label(top, text=APP, font=F["brand"], bg=C["panel"], fg=C["text"]).pack(side="left", padx=(0, px(18)))
        FlatButton(top, "Импорт", icon="import", command=self.import_dialog,
                   tip="Добавить видео (Ctrl+I)").pack(side="left", pady=px(10))
        self.project_btn = FlatButton(top, "Проект", icon="menu", command=self._project_menu, kind="ghost",
                                      tip="Новый, открыть, сохранить")
        self.project_btn.pack(side="left", padx=px(6), pady=px(10))
        self.name_var = tk.StringVar(value=self.name)
        name_entry = tk.Entry(top, textvariable=self.name_var, bg=C["panel"], fg=C["text"], insertbackground=C["text"],
                              relief="flat", font=F["bold"], width=28, highlightthickness=1,
                              highlightbackground=C["panel"], highlightcolor=C["accent"])
        name_entry.pack(side="left", padx=px(12), ipady=px(4))
        name_entry.bind("<Return>", lambda e: self.root.focus_set())
        self.name_var.trace_add("write", self._on_name)
        self.export_btn = FlatButton(top, "Экспорт", icon="export", command=self.open_export, kind="primary",
                                     tip="Сохранить готовое видео (Ctrl+E)", padx=14)
        self.export_btn.pack(side="right", padx=(px(6), px(14)), pady=px(10))
        self.redo_btn = FlatButton(top, icon="redo", command=self.redo, kind="ghost", tip="Повторить (Ctrl+Y)")
        self.redo_btn.pack(side="right", pady=px(10))
        self.undo_btn = FlatButton(top, icon="undo", command=self.undo, kind="ghost", tip="Отменить (Ctrl+Z)")
        self.undo_btn.pack(side="right", pady=px(10))

        self.banner = tk.Frame(r, bg=C["warn"])

        # таймлайн снизу
        self.timeline = Timeline(r, self)
        self.timeline.frame.pack(side="bottom", fill="x")
        tk.Frame(r, bg=C["line"], height=1).pack(side="bottom", fill="x")

        mid = tk.Frame(r, bg=C["bg"])
        mid.pack(fill="both", expand=True)
        self.library = Library(mid, self)
        self.library.frame.pack(side="left", fill="y")
        self.props = Props(mid, self)
        self.props.frame.pack(side="right", fill="y")

        pv_wrap = tk.Frame(mid, bg=C["bg"])
        pv_wrap.pack(side="left", fill="both", expand=True)
        self.pv = tk.Canvas(pv_wrap, bg=C["preview"], highlightthickness=0, bd=0)
        self.pv.pack(fill="both", expand=True, padx=px(10), pady=(px(10), 0))
        self.pv_rect = self.pv.create_rectangle(0, 0, 0, 0, fill="#000000", outline="")
        self.pv_item = self.pv.create_image(0, 0, anchor="center")
        self.pv_hint = self.pv.create_text(0, 0, text="", fill=C["dim"], font=F["ui"], justify="center")
        self.pv.bind("<Configure>", lambda e: self._layout_preview())
        self.pv.bind("<Button-1>", lambda e: (self.pv.focus_set(), self.toggle_play()))

        tr = tk.Frame(pv_wrap, bg=C["bg"], height=px(52))
        tr.pack(fill="x", padx=px(10))
        tr.pack_propagate(False)
        self.tc_label = tk.Label(tr, text="00:00.00 / 00:00.00", font=F["tc"], bg=C["bg"], fg=C["text"])
        self.tc_label.pack(side="left")
        center = tk.Frame(tr, bg=C["bg"])
        center.place(relx=0.5, rely=0.5, anchor="center")
        FlatButton(center, icon="prev", command=lambda: self.seek(0.0), kind="ghost",
                   tip="В начало (Home)").pack(side="left")
        self.play_btn = FlatButton(center, icon="play", command=self.toggle_play, kind="primary", padx=16, pady=6,
                                   tip="Воспроизвести / пауза (Пробел)")
        self.play_btn.pack(side="left", padx=px(8))
        FlatButton(center, icon="next", command=lambda: self.seek(self.total()), kind="ghost",
                   tip="В конец (End)").pack(side="left")
        self.ratio_btn = FlatButton(tr, "16:9", icon="ratio", command=self._ratio_menu, tip="Формат кадра")
        self.ratio_btn.pack(side="right", pady=px(10))

        self.library.render()
        self.props.refresh()
        self._update_buttons()

    def _after_start(self):
        self.dark_titlebar(self.root)
        self._drop_cb = hook_file_drop(self.root, lambda files, x, y: self.post(self._on_drop, files, x, y))
        if not self.ffmpeg:
            self._show_ffmpeg_banner()  # восстановим прошлую работу, когда ffmpeg появится
        elif not self.secondary:
            self._restore_autosave()
        if self.secondary:
            self.toast("LiteCut уже открыт в другом окне — здесь автосохранение выключено", 6000)
        self.show_still()

    def _restore_autosave(self):
        data = None
        if os.path.isfile(AUTOSAVE_PATH):
            try:
                with open(AUTOSAVE_PATH, encoding="utf-8") as f:
                    data = json.load(f)
            except ValueError as e:
                log.warning("autosave повреждён: %s", e)
                try:  # не затираем — вдруг пригодится
                    os.replace(AUTOSAVE_PATH, AUTOSAVE_PATH + ".bad")
                except OSError:
                    pass
            except OSError as e:
                log.warning("autosave: %s", e)
        if isinstance(data, dict) and (data.get("media") or data.get("clips")):
            self.load_project(data, data.get("path"), restored=True)
        else:
            self._autosave_ready = True

    # --- служебное
    def post(self, fn, *args):
        """Передаёт вызов в поток интерфейса (tkinter можно трогать только из него)."""
        self.ui_queue.put((fn, args))

    def run_bg(self, fn, done=None, pool=None):
        def work():
            try:
                res = fn()
            except Exception as e:  # noqa: BLE001
                log.exception("background")
                self.post(self.toast, f"Ошибка: {e}", 5000, True)
                return
            if done:
                self.post(done, res)
        (pool or self.quick_pool).submit(work)

    def _tick(self):
        try:
            for _ in range(60):
                try:
                    fn, args = self.ui_queue.get_nowait()
                except queue.Empty:
                    break
                try:
                    fn(*args)
                except Exception:  # noqa: BLE001
                    log.exception("ui callback")
            if self.player.playing:
                res = self.player.poll()
                if res:
                    clk, frame = res
                    s = self.player.session
                    if frame is not None and s is not None:
                        self.show_frame(frame[1], s.pw, s.ph)
                        if frame[1] is None:  # идёт аудиофайл: подпись по времени самого кадра
                            e = self.entry_at(frame[0] + 1e-4)
                            m = self.media.get(e.clip["mid"]) if e else None
                            if m and not m["hasVideo"]:
                                self._set_hint("♪  " + m["name"])
                    T = self.total()
                    self.playhead = clamp(clk, 0.0, T)
                    self.timeline.follow()
                    self.timeline.draw_playhead()
                    self._update_timecode()
                    if clk >= T - 0.005:
                        self.player.stop()
                        self.playhead = T
                        self._update_play_button()
                        self.show_still()
        finally:
            self.root.after(8 if self.player.playing else 30, self._tick)

    def _tk_error(self, exc, val, tb):
        log.error("ошибка интерфейса", exc_info=(exc, val, tb))
        self.toast(f"Ошибка: {val}", 5000, True)

    def toast(self, text, ms=3000, error=False):
        if self._toast is not None:
            self._toast.destroy()
        lbl = tk.Label(self.root, text=text, bg=C["danger"] if error else C["panel3"], fg="#ffffff",
                       font=F["ui"], padx=px(16), pady=px(8))
        lbl.place(relx=0.5, rely=1.0, y=-(self.timeline.frame.winfo_height() + px(16)), anchor="s")
        self._toast = lbl

        def hide():
            if self._toast is lbl:
                lbl.destroy()
                self._toast = None
        self.root.after(ms, hide)

    def _need_ffmpeg(self):
        if self.ffmpeg:
            return True
        messagebox.showwarning(APP, "Не найден ffmpeg — без него нельзя открыть и сохранить видео.\n\n"
                                    "Нажмите «Установить ffmpeg» в жёлтой полосе вверху окна.", parent=self.root)
        return False

    def _show_ffmpeg_banner(self):
        b = self.banner
        for w in b.winfo_children():
            w.destroy()
        glyph, fnt = icon_spec("warn")
        tk.Label(b, text=glyph, font=fnt, bg=C["warn"], fg=C["warn_text"]).pack(side="left", padx=(px(14), px(6)))
        tk.Label(b, text="Не найден ffmpeg — без него нельзя открыть и сохранить видео.", bg=C["warn"],
                 fg=C["warn_text"], font=F["ui"]).pack(side="left", pady=px(8))
        FlatButton(b, "Проверить снова", command=self._recheck_ffmpeg, kind="ghost").pack(side="right", padx=px(10))
        if IS_WIN and shutil.which("winget"):
            FlatButton(b, "Установить ffmpeg", command=self._install_ffmpeg, kind="primary").pack(side="right")
        b.pack(fill="x", after=self.topbar)

    def _install_ffmpeg(self):
        subprocess.Popen('cmd /c "winget install -e --id Gyan.FFmpeg.Essentials -s winget & echo. & pause"',
                         creationflags=subprocess.CREATE_NEW_CONSOLE)
        self.toast("Установка ffmpeg идёт в отдельном окне…", 5000)
        self._ff_wait = 200
        self.root.after(3000, self._poll_ffmpeg)

    def _poll_ffmpeg(self):
        if self._recheck_ffmpeg(quiet=True):
            return
        self._ff_wait -= 1
        if self._ff_wait > 0:
            self.root.after(3000, self._poll_ffmpeg)

    def _recheck_ffmpeg(self, quiet=False):
        self.ffmpeg, self.ffprobe = find_tool("ffmpeg"), find_tool("ffprobe")
        if self.ffmpeg:
            self.banner.pack_forget()
            self.toast("ffmpeg найден — можно работать")
            if not self._autosave_ready and not self.secondary and not self._loading and not self.clips \
                    and not self.media_order:
                self._restore_autosave()
            return True
        if not quiet:
            self.toast("ffmpeg всё ещё не найден", 3000, True)
        return False

    # --- модель
    def layout(self):
        out, t = [], 0.0
        for i, c in enumerate(self.clips):
            d = c["out"] - c["in"]
            out.append(Entry(c, i, t, t + d))
            t += d
        return out

    def total(self):
        return sum(c["out"] - c["in"] for c in self.clips)

    def entry_at(self, t):
        L = self.layout()
        for e in L:
            if t < e.end - 1e-9:
                return e
        return L[-1] if L else None

    def first_video_media(self):
        for c in self.clips:
            m = self.media.get(c["mid"])
            if m and m["hasVideo"]:
                return m
        return next((self.media[i] for i in self.media_order if i in self.media and self.media[i]["hasVideo"]), None)

    def project_aspect(self):
        if self.ratio != "source":
            a, b = (float(x) for x in self.ratio.split(":"))
            return a / b
        m = self.first_video_media()
        return m["width"] / m["height"] if m else 16 / 9

    def _snapshot(self):
        return json.dumps({"clips": self.clips, "ratio": self.ratio})

    def _restore(self, snap):
        data = json.loads(snap)
        self.clips = data["clips"]
        self.ratio = data["ratio"]

    def checkpoint(self):
        self.props.flush_pending()  # незавершённое изменение громкости — раньше новой правки
        self._sync_playhead()
        self.undo_stack.append(self._snapshot())
        del self.undo_stack[:-200]
        self.redo_stack.clear()

    def begin_transient(self):
        return self._snapshot()

    def push_undo(self, snap):
        if snap != self._snapshot():
            self.undo_stack.append(snap)
            del self.undo_stack[:-200]
            self.redo_stack.clear()
            self._update_buttons()

    def commit_transient(self, snap):
        self.push_undo(snap)
        self.after_edit()

    def undo(self):
        self.props.flush_pending()
        if not self.undo_stack:
            self.toast("Нечего отменять")
            return
        self.redo_stack.append(self._snapshot())
        self._restore(self.undo_stack.pop())
        self.after_edit()

    def redo(self):
        self.props.flush_pending()
        if not self.redo_stack:
            self.toast("Нечего повторять")
            return
        self.undo_stack.append(self._snapshot())
        self._restore(self.redo_stack.pop())
        self.after_edit()

    def after_edit(self, structural=True):
        """Обновляет всё после изменения таймлайна."""
        self.playhead = clamp(self.playhead, 0.0, self.total())
        self.selection &= {c["uid"] for c in self.clips}
        self.ratio_btn.set_text(self.ratio if self.ratio != "source" else "Как у видео")
        self._layout_preview()
        self.timeline.on_model_change()
        self.props.refresh()
        self._update_buttons()
        self._update_timecode()
        self.schedule_autosave()
        if structural:
            if self.player.playing:
                # продолжаем с self.playhead: правка могла сама передвинуть курсор (например, «обрезать слева»)
                self.player.stop()
                self._resume()
            else:
                self.show_still()

    def _update_buttons(self):
        self.undo_btn.set_enabled(bool(self.undo_stack))
        self.redo_btn.set_enabled(bool(self.redo_stack))

    def _on_name(self, *_):
        self.name = self.name_var.get().strip() or "Мой проект"
        self.root.title(f"{self.name} — {APP}")
        self.schedule_autosave()

    # --- выделение
    def select(self, uids):
        self.selection = set(uids)
        self.timeline.redraw()
        self.props.refresh()

    def toggle_select(self, uid):
        self.selection ^= {uid}
        self.timeline.redraw()
        self.props.refresh()

    def select_all(self):
        self.select([c["uid"] for c in self.clips])

    # --- операции с клипами
    def add_to_timeline(self, mids, index=None):
        new = []
        for mid in mids:
            m = self.media.get(mid)
            if m:
                new.append({"uid": new_uid(), "mid": mid, "in": 0.0, "out": m["duration"], "volume": 1.0,
                            "muted": False})
        if not new:
            return
        self.checkpoint()
        was_empty = not self.clips
        if index is None or index > len(self.clips):
            index = len(self.clips)
        self.clips[index:index] = new
        if was_empty:
            self.timeline.auto_fit = True
            self.playhead = 0.0
        self.after_edit()

    def _inside_entry(self, t):
        for e in self.layout():
            if e.start + MIN_CLIP - 1e-6 <= t <= e.end - MIN_CLIP + 1e-6:
                return e
        return None

    def _sync_playhead(self):
        """Во время воспроизведения берёт точное текущее время (курсор обновляется раз в 8–30 мс)."""
        s = self.player.session
        if s is not None:
            self.playhead = clamp(s.clock(), 0.0, self.total())

    def split(self):
        self._sync_playhead()
        self.split_at(self.playhead)

    def split_at(self, t):
        e = self._inside_entry(t)
        if not e:
            self.toast("Поставьте курсор внутрь клипа, чтобы разрезать")
            return
        self.checkpoint()
        clip = e.clip
        cut = clip["in"] + (t - e.start)
        right = dict(clip)
        right["uid"] = new_uid()
        right["in"] = cut
        clip["out"] = cut
        self.clips.insert(e.index + 1, right)
        self.after_edit()

    def trim_start(self):
        self._sync_playhead()
        e = self._inside_entry(self.playhead)
        if not e:
            self.toast("Поставьте курсор внутрь клипа")
            return
        self.checkpoint()
        e.clip["in"] += self.playhead - e.start
        self.playhead = e.start
        self.after_edit()

    def trim_end(self):
        self._sync_playhead()
        e = self._inside_entry(self.playhead)
        if not e:
            self.toast("Поставьте курсор внутрь клипа")
            return
        self.checkpoint()
        e.clip["out"] = e.clip["in"] + (self.playhead - e.start)
        self.after_edit()

    def delete_selected(self):
        if not self.selection:
            self.toast("Сначала выберите клип на таймлайне")
            return
        self.checkpoint()
        self.clips = [c for c in self.clips if c["uid"] not in self.selection]
        self.selection.clear()
        self.after_edit()

    def duplicate(self):
        if not self.selection:
            self.toast("Сначала выберите клип на таймлайне")
            return
        self.checkpoint()
        out, copies = [], []
        for c in self.clips:
            out.append(c)
            if c["uid"] in self.selection:
                cp = dict(c)
                cp["uid"] = new_uid()
                out.append(cp)
                copies.append(cp["uid"])
        self.clips = out
        self.selection = set(copies)
        self.after_edit()

    def toggle_mute(self):
        sel = [c for c in self.clips if c["uid"] in self.selection]
        if not sel:
            self.toast("Сначала выберите клип на таймлайне")
            return
        self.checkpoint()
        state = not all(c["muted"] for c in sel)
        for c in sel:
            c["muted"] = state
        self.after_edit()

    def move_clip(self, uid, to):
        src = next((i for i, c in enumerate(self.clips) if c["uid"] == uid), None)
        if src is None:
            return False
        if to > src:
            to -= 1
        if to == src:
            return False
        self.checkpoint()
        self.clips.insert(to, self.clips.pop(src))
        self.after_edit()
        return True

    def remove_media(self, mid):
        used = any(c["mid"] == mid for c in self.clips)
        if used and not messagebox.askyesno(APP, "Файл используется на таймлайне.\nУбрать его вместе с клипами?",
                                            parent=self.root):
            return
        if mid in self.media_order:
            self.media_order.remove(mid)  # сам файл остаётся в памяти — для «Отменить»
        if used:
            self.checkpoint()
            self.clips = [c for c in self.clips if c["mid"] != mid]
            self.after_edit()
        self.library.render()
        self.schedule_autosave()

    def set_ratio(self, ratio):
        if ratio == self.ratio:
            return
        self.checkpoint()
        self.ratio = ratio
        self.after_edit()

    # --- воспроизведение и перемотка
    def build_segments(self, t0):
        segs = []
        for e in self.layout():
            if e.end <= t0 + 1e-6:
                continue
            m = self.media.get(e.clip["mid"])
            if not m:
                continue
            off = max(0.0, t0 - e.start)
            segs.append(Segment(m, e.clip["in"] + off, e.clip["out"], e.start + off,
                                e.clip["volume"], e.clip["muted"]))
        return segs

    def preview_fps(self):
        e = self.entry_at(self.playhead)
        m = self.media.get(e.clip["mid"]) if e else None
        f = m["fps"] if m and m["hasVideo"] else 25.0
        while f > 31:
            f /= 2
        return max(10.0, f)

    def play(self):
        """Кнопка «Пуск»: из самого конца начинает сначала."""
        if not self.clips:
            self._update_play_button()
            self.show_still()
            return
        if not self._need_ffmpeg():
            return
        if self.playhead >= self.total() - 0.04:
            self.playhead = 0.0
        self._start_playback()

    def _start_playback(self):
        if self._restart_job is not None:  # новая сессия и так берёт текущий размер кадра
            self.root.after_cancel(self._restart_job)
            self._restart_job = None
        pw, ph = self.pv_size
        T = self.total()
        self.player.start(self.playhead, self.build_segments(self.playhead), T, pw, ph, self.preview_fps())
        self._update_play_button()

    def _resume(self):
        """Продолжает воспроизведение с курсора после правки или перемотки; в конце — просто стоп."""
        T = self.total()
        if not self.clips or not self.ffmpeg or self.playhead >= T - 0.04:
            self.playhead = clamp(self.playhead, 0.0, T)
            self._update_play_button()
            self.timeline.draw_playhead()
            self._update_timecode()
            self.show_still()
            return
        self._start_playback()

    def pause(self):
        if not self.player.playing:
            return
        t = self.player.stop()
        self.playhead = clamp(t if t is not None else self.playhead, 0.0, self.total())
        self._update_play_button()
        self.timeline.draw_playhead()
        self._update_timecode()
        self.show_still()

    def toggle_play(self):
        if self.player.playing:
            self.pause()
        else:
            self.play()

    def seek(self, t):
        playing = self.player.playing
        if playing:
            self.player.stop()
        self.playhead = clamp(t, 0.0, self.total())
        self.timeline.draw_playhead()
        self._update_timecode()
        if playing:
            self._resume()
        else:
            self.show_still()

    def step(self, direction, big=False):
        e = self.entry_at(self.playhead)
        m = self.media.get(e.clip["mid"]) if e else None
        d = 1.0 if big else 1.0 / (m["fps"] if m else 30.0)
        self.seek(self.playhead + direction * d)

    def peek(self, mid, src_t):
        """Показывает кадр файла, пока тянут край клипа, не двигая курсор."""
        m = self.media.get(mid)
        if m and m["hasVideo"] and self.ffmpeg:
            pw, ph = self.pv_size
            self.grabber.request(m, src_t, pw, ph)

    def show_still(self):
        if self._still_job is not None:
            self.root.after_cancel(self._still_job)
        self._still_job = self.root.after(15, self._do_still)

    def _do_still(self):
        self._still_job = None
        if self.player.playing:
            return
        e = self.entry_at(self.playhead)
        if e is None:
            self.grabber.cancel()
            self.show_frame(None, 0, 0)
            self._set_hint("Нажмите «Импорт» или перетащите видео в окно" if not self.media_order
                           else "Добавьте видео на таймлайн: «+» в медиатеке")
            return
        m = self.media.get(e.clip["mid"])
        if not m:
            self.grabber.cancel()
            self.show_frame(None, 0, 0)
            return
        if not m["hasVideo"]:
            self.grabber.cancel()
            self.show_frame(None, 0, 0)
            self._set_hint("♪  " + m["name"])
            return
        if not self.ffmpeg:
            self.grabber.cancel()
            return
        local = clamp(e.clip["in"] + (self.playhead - e.start), e.clip["in"], max(e.clip["in"], e.clip["out"] - 0.001))
        pw, ph = self.pv_size
        self.grabber.request(m, local, pw, ph)

    def _set_hint(self, text):
        if text != self._hint_text:
            self._hint_text = text
            self.pv.itemconfigure(self.pv_hint, text=text)

    def show_frame(self, ppm, w, h):
        if ppm is None:
            self.pv.itemconfigure(self.pv_item, state="hidden")
            return
        if self._hint_text:
            self._set_hint("")
        try:
            if self._pv_photo_size != (w, h) or self.pv_photo is None:
                self.pv_photo = tk.PhotoImage(data=ppm, format="PPM")
                self._pv_photo_size = (w, h)
                self.pv.itemconfigure(self.pv_item, image=self.pv_photo)
            else:
                self.pv_photo.configure(data=ppm, format="PPM")
            self.pv.itemconfigure(self.pv_item, state="normal")
        except tk.TclError as e:
            log.warning("frame: %s", e)

    def _layout_preview(self):
        W, H = self.pv.winfo_width(), self.pv.winfo_height()
        if W < 20 or H < 20:
            return
        ar = self.project_aspect()
        fw, fh = W - px(16), (W - px(16)) / ar
        if fh > H - px(16):
            fh = H - px(16)
            fw = fh * ar
        s = min(1.0, math.sqrt(PREVIEW_AREA / max(1.0, fw * fh)))
        pw, ph = even(fw * s), even(fh * s)
        cx, cy = W / 2, H / 2
        self.pv.coords(self.pv_rect, cx - pw / 2, cy - ph / 2, cx + pw / 2, cy + ph / 2)
        self.pv.coords(self.pv_item, cx, cy)
        self.pv.coords(self.pv_hint, cx, cy)
        if (pw, ph) != self.pv_size:
            self.pv_size = (pw, ph)
            if not self.player.playing:
                self.show_still()
            else:  # окно изменили во время воспроизведения — перезапускаем с новым размером кадра
                if self._restart_job is not None:
                    self.root.after_cancel(self._restart_job)
                self._restart_job = self.root.after(250, self._restart_playback)

    def _restart_playback(self):
        self._restart_job = None
        s = self.player.session
        if s is not None and (s.pw, s.ph) != self.pv_size:
            t = self.player.stop()
            self.playhead = clamp(t if t is not None else self.playhead, 0.0, self.total())
            self._resume()

    def _update_play_button(self):
        self.play_btn.set_icon("pause" if self.player.playing else "play")

    def _update_timecode(self):
        self.tc_label.configure(text=f"{fmt_time(self.playhead)} / {fmt_time(self.total())}")

    # --- медиа
    def _probe_safe(self, path):
        try:
            return probe_media(self.ffmpeg, self.ffprobe, path), None
        except Exception as e:  # noqa: BLE001
            return None, str(e)

    def _register(self, info):
        mid = info["id"]
        if mid in self.media:
            m = self.media[mid]
            if mid not in self.media_order:
                self.media_order.append(mid)
            return m
        m = dict(info, lib_img=None, thumbs=None, thumb_w=0, peaks=None, loading=True)
        self.media[mid] = m
        self.media_order.append(mid)
        self.asset_pool.submit(self._load_assets, dict(info))
        return m

    def _load_assets(self, info):
        """Миниатюры и волна звука — в фоне, по мере готовности появляются в интерфейсе."""
        ff, mid = self.ffmpeg, info["id"]
        try:
            if info["hasVideo"]:
                ppm = extract_frame(ff, info, min(info["duration"] * 0.1, 5.0), self.library.TW, self.library.TH)
                self.post(self._set_lib_img, mid, ppm)
                th = self.timeline.STRIP_H - 2
                tw = int(clamp(round(th * info["width"] / max(1, info["height"])), px(28), px(100)))
                n = max(4, min(24, int(info["duration"] * 2)))
                times = [info["duration"] * (i + 0.5) / n for i in range(n)]
                with concurrent.futures.ThreadPoolExecutor(3) as ex:
                    frames = list(ex.map(lambda t: extract_frame(ff, info, t, tw, th), times))
                if any(frames):
                    for i in range(n):
                        if frames[i] is None:
                            frames[i] = next(frames[j] for j in sorted(range(n), key=lambda j: abs(j - i))
                                             if frames[j])
                    self.post(self._set_thumbs, mid, frames, tw)
            if info["hasAudio"]:
                self.post(self._set_peaks, mid, extract_peaks(ff, info))
        except Exception:  # noqa: BLE001
            log.exception("assets")
        finally:
            self.post(self._set_loaded, mid)

    def _set_lib_img(self, mid, ppm):
        m = self.media.get(mid)
        if m and ppm:
            m["lib_img"] = tk.PhotoImage(data=ppm, format="PPM")
            self.library.render()

    def _set_thumbs(self, mid, frames, tw):
        m = self.media.get(mid)
        if m:
            m["thumbs"] = [tk.PhotoImage(data=f, format="PPM") for f in frames]
            m["thumb_w"] = tw
            self.timeline.redraw()

    def _set_peaks(self, mid, peaks):
        m = self.media.get(mid)
        if m:
            m["peaks"] = peaks
            self.timeline.redraw()

    def _set_loaded(self, mid):
        m = self.media.get(mid)
        if m:
            m["loading"] = False
            self.library.render()

    def import_dialog(self):
        if not self._need_ffmpeg():
            return
        res = filedialog.askopenfilenames(parent=self.root, title="Импорт видео", filetypes=VIDEO_TYPES,
                                          initialdir=existing_dir(self.settings.get("lastMediaDir")) or videos_dir())
        paths = list(self.root.tk.splitlist(res)) if res else []
        if paths:
            self.settings.set("lastMediaDir", os.path.dirname(paths[0]))
            self.import_paths(paths)

    def import_paths(self, paths, index=None, to_timeline=None):
        if not self._need_ffmpeg():
            return
        if self._loading:  # проект ещё открывается — добавим файлы, когда он загрузится
            self._pending_imports.append((list(paths), index, to_timeline))
            self.toast("Файлы добавятся, когда откроется проект", 2500)
            return
        auto = (not self.clips) if to_timeline is None else to_timeline
        gen = self._load_gen
        self.toast(f"Открываем файлы: {len(paths)}…", 1500)
        self.run_bg(lambda: [(p, *self._probe_safe(p)) for p in paths],
                    done=lambda res: self._imported(res, auto, index, gen))

    def _imported(self, res, auto, index, gen=None):
        if gen is not None and gen != self._load_gen:
            log.info("импорт отброшен: за это время открыли другой проект")
            return
        ok, errors = [], []
        for path, info, err in res:
            if info:
                ok.append(self._register(info)["id"])
            else:
                errors.append(f"{os.path.basename(path)}: {err}")
        self.library.render()
        if ok and auto:
            self.add_to_timeline(ok, index)
        self.show_still()
        if errors:
            text = "Не удалось открыть:\n\n" + "\n".join(errors[:12]) + ("\n…" if len(errors) > 12 else "")
            # окно с сообщением открываем вне цикла обновления, иначе видео замрёт, пока оно открыто
            self.root.after_idle(lambda: messagebox.showwarning(APP, text, parent=self.root))
        elif ok:
            self.toast(f"Добавлено файлов: {len(ok)}")
        self.schedule_autosave()

    def _on_drop(self, files, x, y):
        if not files:
            return
        if self.export_dialog is not None:
            self.toast("Сначала закройте окно экспорта", 2500)
            return
        if self.timeline.over(x, y):
            self.import_paths(files, index=self.timeline.index_at(x - self.timeline.canvas.winfo_rootx()),
                              to_timeline=True)
        else:
            self.import_paths(files)

    # --- проект
    def project_data(self):
        order = [mid for mid in self.media_order if mid in self.media]
        for c in self.clips:  # файлы, убранные из медиатеки, но оставшиеся в истории
            if c["mid"] in self.media and c["mid"] not in order:
                order.append(c["mid"])
        index = {mid: i for i, mid in enumerate(order)}
        return {
            "app": APP, "v": 1, "name": self.name, "ratio": self.ratio, "path": self.project_path,
            "playhead": round(self.playhead, 3),
            "media": [self.media[mid]["path"] for mid in order],
            "library": [mid in self.media_order for mid in order],
            "clips": [{"m": index[c["mid"]], "in": round(c["in"], 4), "out": round(c["out"], 4),
                       "volume": c["volume"], "muted": c["muted"]} for c in self.clips if c["mid"] in index],
        }

    def schedule_autosave(self):
        if self._autosave_job is not None:
            self.root.after_cancel(self._autosave_job)
        self._autosave_job = self.root.after(1200, self.save_autosave)

    def save_autosave(self):
        self._autosave_job = None
        # пока прошлая работа не восстановлена (нет ffmpeg, идёт загрузка) — не затираем её пустым проектом
        if self.secondary or not self._autosave_ready or self._loading:
            return
        try:
            write_json_atomic(AUTOSAVE_PATH, self.project_data())
        except OSError as e:
            log.warning("autosave: %s", e)

    def _dirty_key(self):
        return json.dumps([self._snapshot(), self.name,
                           [self.media[mid]["path"] for mid in self.media_order if mid in self.media]])

    def _needs_confirm(self):
        """Есть работа, которую потеряем: не сохранена в файл проекта или изменена после сохранения."""
        if not self.clips and not self.media_order:
            return False
        return self.project_path is None or self._dirty_key() != self._saved_snap

    def _backup_project(self, data):
        try:
            path = unique_path(os.path.join(DATA_DIR, time.strftime("восстановление-%Y%m%d-%H%M%S.lcut")))
            write_json_atomic(path, dict(data, app=APP))
            return path
        except (OSError, TypeError, ValueError) as e:
            log.warning("backup: %s", e)
            return None

    @staticmethod
    def _valid_project(data):
        return isinstance(data, dict) and isinstance(data.get("media", []), list) and \
            isinstance(data.get("clips", []), list) and isinstance(data.get("library", []), list) and \
            isinstance(data.get("ratio", ""), (str, type(None))) and isinstance(data.get("path"), (str, type(None)))

    def _restore_pending(self):
        """Прошлая работа ещё не восстановлена (нет ffmpeg или файлы ещё проверяются)."""
        if self.secondary:
            return False
        if self._loading and self._loading_restored:
            return True
        return not self._autosave_ready and os.path.isfile(AUTOSAVE_PATH)

    def _backup_autosave_file(self):
        try:
            path = unique_path(os.path.join(DATA_DIR, time.strftime("восстановление-%Y%m%d-%H%M%S.lcut")))
            shutil.copyfile(AUTOSAVE_PATH, path)
            return path
        except OSError as e:
            log.warning("backup: %s", e)
            return None

    def _confirm_discard(self, question):
        """Спрашивает, можно ли отбросить текущую работу. False — пользователь передумал."""
        if self._restore_pending():
            if not messagebox.askyesno(APP, question + "\n\nПрошлая работа ещё не восстановлена. Её копия "
                                       "будет сохранена в папке программы.", parent=self.root):
                return False
            backup = self._backup_autosave_file()
            if backup:
                self.toast(f"Копия прошлой работы: {os.path.basename(backup)}", 5000)
            return True
        if self._needs_confirm():
            return messagebox.askyesno(APP, question + " Несохранённые изменения будут потеряны.", parent=self.root)
        return True

    def load_project(self, data, path=None, restored=False):
        if not self._need_ffmpeg():
            return
        if not self._valid_project(data):
            if restored:
                log.warning("autosave: неверная структура")
                try:
                    os.replace(AUTOSAVE_PATH, AUTOSAVE_PATH + ".bad")
                except OSError:
                    pass
                self._autosave_ready = True
            else:
                messagebox.showerror(APP, "Файл проекта повреждён — открыть его нельзя.", parent=self.root)
            return
        # позиции файлов сохраняем, даже если запись испорчена: на них ссылаются клипы
        paths = [p if isinstance(p, str) else None for p in data.get("media") or []]
        self._load_gen += 1
        gen = self._load_gen
        self._loading = True
        self._loading_restored = restored
        self.props.drop_pending()
        self.pause()

        def probe_all():
            return [(p, *self._probe_safe(p)) if p else (p, None, "неверная запись") for p in paths]

        def done(res):
            if gen != self._load_gen:  # пока файлы проверялись, начали другой проект
                return
            self._loading = False
            self.props.drop_pending()
            self.pause()
            self.media.clear()
            self.media_order.clear()
            self.clips = []
            self.selection.clear()
            self.undo_stack.clear()
            self.redo_stack.clear()
            in_lib = data.get("library") or []
            idx_to_mid, missing = {}, []
            for i, (p, info, err) in enumerate(res):
                if info:
                    m = self._register(info)
                    idx_to_mid[i] = m["id"]
                    if i < len(in_lib) and not in_lib[i] and m["id"] in self.media_order:
                        self.media_order.remove(m["id"])
                elif p:
                    missing.append(p)
            for c in data.get("clips") or []:
                ref = c.get("m") if isinstance(c, dict) else None
                mid = idx_to_mid.get(ref) if isinstance(ref, int) and not isinstance(ref, bool) else None
                if mid is None:
                    continue
                dur = self.media[mid]["duration"]
                a = clamp(to_float(c.get("in")), 0.0, dur)
                b = clamp(to_float(c.get("out"), dur), 0.0, dur)
                if b - a < MIN_CLIP / 2:
                    continue
                self.clips.append({"uid": new_uid(), "mid": mid, "in": a, "out": b,
                                   "volume": clamp(to_float(c.get("volume"), 1.0), 0.0, 2.0),
                                   "muted": bool(c.get("muted"))})
            self.name_var.set(str(data.get("name") or "Мой проект"))
            ratio = data.get("ratio")
            self.ratio = ratio if isinstance(ratio, str) and ratio in dict(RATIOS) else "16:9"
            self.project_path = path if path and os.path.isfile(path) else None
            backup = None
            if missing:
                if restored or not self.project_path:
                    backup = self._backup_project(data)  # прежняя версия со всеми клипами
                # не даём Ctrl+S перезаписать файл проекта без пропавших клипов
                self.project_path = None
            self.playhead = clamp(to_float(data.get("playhead")), 0.0, self.total())
            self.timeline.auto_fit = True
            self.library.render()
            self._autosave_ready = True
            self.after_edit()
            # восстановленная работа могла отличаться от файла проекта — считаем её несохранённой
            self._saved_snap = None if restored else self._dirty_key()
            if missing:
                text = "Эти файлы не найдены, их клипы пропущены:\n\n" + "\n".join(missing[:12])
                if len(missing) > 12:
                    text += "\n…"
                if backup:
                    text += f"\n\nПрежняя версия проекта сохранена в файл:\n{backup}"
                elif path:
                    text += "\n\nФайл проекта не изменён. Чтобы сохранить новую версию, выберите «Сохранить как…»."
                self.root.after_idle(lambda: messagebox.showwarning(APP, text, parent=self.root))
            elif restored and self.clips:
                self.toast("Восстановлен последний проект")
            pending, self._pending_imports = self._pending_imports, []
            for args in pending:
                self.import_paths(*args)

        def failed():
            if gen == self._load_gen:
                self._loading = False
                self._autosave_ready = True

        def work():
            try:
                res = probe_all()
            except Exception as e:  # noqa: BLE001
                log.exception("load")
                self.post(self.toast, f"Ошибка: {e}", 5000, True)
                self.post(failed)
                return
            self.post(done, res)
        self.quick_pool.submit(work)

    def new_project(self):
        if not self._confirm_discard("Начать новый проект?"):
            return
        self.props.drop_pending()
        self._load_gen += 1  # отменяем загрузку, если она ещё идёт
        self._loading = False
        self._pending_imports = []
        self._autosave_ready = True
        self.pause()
        self.media.clear()
        self.media_order.clear()
        self.clips = []
        self.selection.clear()
        self.undo_stack.clear()
        self.redo_stack.clear()
        self.playhead = 0.0
        self.project_path = None
        self.ratio = "16:9"
        self.name_var.set("Мой проект")
        self.timeline.auto_fit = True
        self.library.render()
        self.after_edit()
        self._saved_snap = self._dirty_key()

    def open_project(self):
        if not self._need_ffmpeg():
            return
        if not self._confirm_discard("Открыть другой проект?"):
            return
        path = filedialog.askopenfilename(parent=self.root, title="Открыть проект",
                                          filetypes=[("Проект LiteCut", "*.lcut"), ("Все файлы", "*.*")],
                                          initialdir=existing_dir(self.settings.get("lastProjectDir")) or videos_dir())
        if not path:
            return
        try:
            with open(path, encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError) as e:
            messagebox.showerror(APP, f"Не удалось открыть проект:\n{e}", parent=self.root)
            return
        if not isinstance(data, dict) or data.get("app") != APP:
            messagebox.showerror(APP, "Это не файл проекта LiteCut.", parent=self.root)
            return
        if not self._valid_project(data):
            messagebox.showerror(APP, "Файл проекта повреждён — открыть его нельзя.", parent=self.root)
            return
        self.settings.set("lastProjectDir", os.path.dirname(path))
        self.load_project(data, path)

    def save_project(self, save_as=False):
        path = self.project_path
        if save_as or not path:
            path = filedialog.asksaveasfilename(
                parent=self.root, title="Сохранить проект", defaultextension=".lcut",
                filetypes=[("Проект LiteCut", "*.lcut")], initialfile=sanitize_filename(self.name, "Проект") + ".lcut",
                initialdir=existing_dir(self.settings.get("lastProjectDir")) or videos_dir())
            if not path:
                return False
        path = os.path.normpath(path)
        try:
            write_json_atomic(path, dict(self.project_data(), path=path))
        except OSError as e:
            messagebox.showerror(APP, f"Не удалось сохранить проект:\n{e}", parent=self.root)
            return False
        self.project_path = path  # только после успешной записи
        self._saved_snap = self._dirty_key()
        self.settings.set("lastProjectDir", os.path.dirname(self.project_path))
        self.schedule_autosave()
        self.toast("Проект сохранён")
        return True

    def open_export(self):
        if not self.clips:
            self.toast("Сначала добавьте видео на таймлайн")
            return
        if not self._need_ffmpeg():
            return
        self.pause()
        if self.export_dialog is not None and self.export_dialog.win.winfo_exists():
            self.export_dialog.win.lift()
            return
        self.export_dialog = ExportDialog(self)

    # --- меню
    def _project_menu(self):
        def build(m):
            m.add_command(label="Новый проект", command=self.new_project)
            m.add_command(label="Открыть проект…", accelerator="Ctrl+O", command=self.open_project)
            m.add_command(label="Сохранить проект", accelerator="Ctrl+S", command=self.save_project)
            m.add_command(label="Сохранить как…", accelerator="Ctrl+Shift+S", command=lambda: self.save_project(True))
            m.add_separator()
            m.add_command(label="Импорт видео…", accelerator="Ctrl+I", command=self.import_dialog)
            m.add_command(label="Экспорт видео…", accelerator="Ctrl+E", command=self.open_export)
            m.add_separator()
            m.add_command(label="Выход", command=self.on_close)
        b = self.project_btn
        popup_menu(b, build, b.winfo_rootx(), b.winfo_rooty() + b.winfo_height())

    def _ratio_menu(self):
        if self._ratio_var is None:
            self._ratio_var = tk.StringVar(self.root)
        self._ratio_var.set(self.ratio)

        def build(m):
            for value, label in RATIOS:
                m.add_radiobutton(label=label, value=value, variable=self._ratio_var,
                                  command=lambda v=value: self.set_ratio(v))
        b = self.ratio_btn
        popup_menu(b, build, b.winfo_rootx(), b.winfo_rooty() - px(8) - len(RATIOS) * px(26))

    # --- клавиатура
    VK = {83: "S", 81: "Q", 87: "W", 77: "M", 68: "D", 90: "Z", 89: "Y", 65: "A", 69: "E", 73: "I", 79: "O"}

    def _click_focus(self, ev):
        """Щелчок мимо поля ввода (ползунок, полоса прокрутки) снимает с него фокус,
        иначе Пробел и буквы продолжат печататься в название проекта."""
        try:
            if self.root.grab_current() is not None:  # открыто окно экспорта — фокус не трогаем
                return
            f = self.root.focus_get()
            w = ev.widget
            if isinstance(f, (tk.Entry, tk.Scale)) and isinstance(w, tk.Misc) and w is not f \
                    and not isinstance(w, tk.Entry) and f.winfo_toplevel() is self.root \
                    and w.winfo_toplevel() is self.root:
                self.root.focus_set()
        except (tk.TclError, KeyError):
            pass

    def _letter(self, ev):
        if IS_WIN:  # код клавиши не зависит от раскладки (русская / английская)
            return self.VK.get(ev.keycode)
        ks = ev.keysym
        return ks.upper() if len(ks) == 1 and ks.isascii() and ks.isalpha() else None

    def on_key(self, ev):
        w = ev.widget
        try:
            if not isinstance(w, tk.Misc) or w.winfo_toplevel() is not self.root:
                return None  # клавиши в других окнах (экспорт, меню) — не наши
        except (tk.TclError, KeyError):
            return None
        if self.timeline.drag or self.library.drag or self.props.pressed:
            return None  # во время перетаскивания правки с клавиатуры испортят клипы и историю
        if isinstance(w, tk.Entry):
            if ev.keysym == "Escape":
                self.root.focus_set()
            return None
        if self.export_dialog is not None:
            return None
        ctrl, shift = bool(ev.state & 0x4), bool(ev.state & 0x1)
        ks, letter = ev.keysym, self._letter(ev)
        if isinstance(w, tk.Scale) and ks in ("Left", "Right", "Up", "Down", "Home", "End", "Prior", "Next"):
            return None
        if ks == "space":
            self.toggle_play()
        elif ctrl:
            action = {"Z": self.redo if shift else self.undo, "Y": self.redo, "D": self.duplicate,
                      "A": self.select_all, "E": self.open_export, "I": self.import_dialog,
                      "S": lambda: self.save_project(shift), "O": self.open_project}.get(letter)
            if not action:
                return None
            action()
        elif letter == "S":
            self.split()
        elif letter == "Q":
            self.trim_start()
        elif letter == "W":
            self.trim_end()
        elif letter == "M":
            self.toggle_mute()
        elif ks in ("Delete", "BackSpace"):
            self.delete_selected()
        elif ks in ("Left", "Right"):
            self.step(-1 if ks == "Left" else 1, big=shift)
        elif ks == "Home":
            self.seek(0.0)
        elif ks == "End":
            self.seek(self.total())
        elif ks == "Escape":
            self.select([])
        elif ks in ("plus", "equal", "KP_Add") or (IS_WIN and ev.keycode == 187):
            self.timeline.zoom(1.3)
        elif ks in ("minus", "KP_Subtract") or (IS_WIN and ev.keycode == 189):
            self.timeline.zoom(1 / 1.3)
        elif ks == "backslash" or (IS_WIN and ev.keycode == 220):
            self.timeline.fit()
        else:
            return None
        return "break"

    # --- выход
    def on_close(self):
        if self.secondary and self._needs_confirm():
            ans = messagebox.askyesnocancel(APP, "Сохранить проект перед закрытием?\n\nВ этом окне "
                                                 "автосохранение выключено.", parent=self.root)
            if ans is None or (ans and not self.save_project()):
                return
        d = self.export_dialog
        if d is not None and d.running():
            if not messagebox.askyesno(APP, "Идёт экспорт. Прервать его и выйти?", parent=self.root):
                return
            d.job.cancel()
        self.player.stop()
        if self._autosave_job is not None:
            self.root.after_cancel(self._autosave_job)
        self.save_autosave()
        job = d.job if d is not None else None
        if job is not None and job.thread is not None and job.thread.is_alive():
            job.thread.join(5.0)  # дожидаемся, пока экспорт уберёт временные файлы
            job.cleanup()
        for pool in (self.quick_pool, self.asset_pool):
            pool.shutdown(wait=False, cancel_futures=True)
        self.root.destroy()


def first_instance():
    """True, если других окон LiteCut нет. Мьютекс живёт, пока жив процесс."""
    global _INSTANCE_MUTEX
    if not IS_WIN:
        return True
    try:
        import ctypes
        from ctypes import wintypes as wt
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        k32.CreateMutexW.restype = wt.HANDLE
        k32.CreateMutexW.argtypes = [ctypes.c_void_p, wt.BOOL, wt.LPCWSTR]
        h = k32.CreateMutexW(None, False, "Local\\LiteCut-instance")
        if h and ctypes.get_last_error() == 183:  # ERROR_ALREADY_EXISTS
            k32.CloseHandle(wt.HANDLE(h))  # держит мьютекс только первое окно
            return False
        _INSTANCE_MUTEX = h
        return True
    except Exception:  # noqa: BLE001
        return True


_INSTANCE_MUTEX = None


def main():
    os.makedirs(DATA_DIR, exist_ok=True)
    primary = first_instance()
    log_name = "litecut.log" if primary else "litecut-2.log"
    handlers = [logging.FileHandler(os.path.join(DATA_DIR, log_name), mode="w", encoding="utf-8")]
    if sys.stderr is not None:  # при запуске через pythonw консоли нет
        try:
            sys.stderr.reconfigure(errors="replace")  # русский текст в консоли с кодировкой cp1252
        except (AttributeError, ValueError):
            pass
        handlers.append(logging.StreamHandler())
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s", handlers=handlers)
    if IS_WIN:
        try:
            import ctypes
            ctypes.windll.shcore.SetProcessDpiAwareness(1)  # чёткий текст на экранах с масштабом
        except Exception:  # noqa: BLE001
            pass
    root = tk.Tk()
    if not primary:
        root.withdraw()
        if not messagebox.askyesno(APP, "LiteCut уже открыт.\n\nОткрыть ещё одно окно? В нём не будет "
                                        "автосохранения, чтобы не затереть работу в первом окне.", parent=root):
            root.destroy()
            return
        root.deiconify()
    app = App(root, secondary=not primary)
    log.info("%s %s, ffmpeg: %s, ffprobe: %s, звук: %s", APP, VERSION, app.ffmpeg, app.ffprobe, bool(WINMM))
    root.mainloop()
    os._exit(0)  # не ждём фоновые задачи (миниатюры и т. п.)


if __name__ == "__main__":
    main()
