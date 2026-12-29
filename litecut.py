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
import bisect
import collections
import concurrent.futures
import glob
import hashlib
import json
import logging
import math
import os
import queue
import random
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
VERSION = "1.4"
IS_WIN = os.name == "nt"
NO_WINDOW = getattr(subprocess, "CREATE_NO_WINDOW", 0) if IS_WIN else 0
if IS_WIN:
    DATA_DIR = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"), APP)
else:
    DATA_DIR = os.path.join(os.path.expanduser("~"), ".litecut")
AUTOSAVE_PATH = os.path.join(DATA_DIR, "autosave.lcut")
SETTINGS_PATH = os.path.join(DATA_DIR, "settings.json")

MIN_CLIP = 0.1            # минимальная длина клипа, с
TRIM_END = "дальше в файле ничего нет"
MAX_PPS = 400.0           # максимальный масштаб таймлайна, пикселей в секунду
PEAKS_PER_SEC = 50        # точность волны звука на таймлайне
AUDIO_RATE = 48000
AUDIO_BPS = 4             # 16 бит × 2 канала
PREVIEW_AREA = 960 * 540  # предел размера кадра в окне предпросмотра
STILL_DEFAULT = 5.0       # длина картинки по умолчанию, с
TEXT_DEFAULT = 3.0        # длина текста по умолчанию, с
MAX_STILL = 3600.0        # самая длинная картинка или текст, с
PREVIEW_MIN_REGION = 0.1  # края наложений ближе этого при воспроизведении сливаются
EPS_T = 1e-3              # допуск перекрытия на свободных дорожках (время в файле округлено до 4 знаков)
MAX_V, MAX_A = 4, 3       # сколько дорожек можно поверх видео и для звука
TEXT_MAX = 500            # самый длинный текст, символов
SPEEDS = (0.25, 0.3, 0.4, 0.5, 0.6, 0.7, 0.75, 0.8, 0.9, 1.0, 1.1, 1.25, 1.5, 1.75, 2.0, 2.5, 3.0, 3.5, 4.0)
REV_CHUNK_PREVIEW = 1.0   # регион с обратным видео при воспроизведении не длиннее этого, с
REV_BUDGET = 250e6        # память на кадры обратного куска при экспорте, байт
AUDIO_REV_CHUNK = 30.0    # обратный звук без видео режется на куски такой длины (секунды файла)
SEAM_FADE = 0.005         # предпросмотр: короткое затухание на стыках ускоренного звука
ATEMPO_EXTRA = 0.25       # atempo не выдаёт последние 0,05–0,16 с: ему дают столько секунд файла сверх нужного
KF_EPS = 0.01             # курсор «на ключевом кадре», если ближе этого
KF_CHUNK = 24             # регион охватывает не больше стольких ключевых кадров клипа: длина команды ffmpeg ограничена
ANIM_KEYS = {"video": ("x", "y", "w"), "image": ("x", "y", "w"), "text": ("x", "y", "size")}
TRANSITIONS = {  # переход в начале клипа главной дорожки: ключ -> название
    "fade": "Плавная смена", "black": "Через чёрный",
    "blinds": "Жалюзи", "checker": "Шашки", "comb": "Гребёнка", "bars": "Случайные полосы",
    "dissolve": "Растворение", "clock": "Часы", "wheel": "Колесо", "diamond": "Ромб",
    "push": "Выталкивание", "doors": "Двери", "cube": "Куб", "flip": "Переворот",
    "news": "Срочные новости", "vortex": "Вихрь", "fly": "Улёт", "bounce": "Плюх",
}
TR_DEFAULT, TR_MIN, TR_MAX = 1.0, 0.2, 3.0  # длина перехода, с
FADE_MAX = 3.0            # самое длинное появление и затухание клипа, с
IMAGE_FORMATS = {"image2", "png_pipe", "jpeg_pipe", "bmp_pipe", "webp_pipe", "tiff_pipe", "gif", "webp_anim"}
FONTS = {  # ключ: (название в интерфейсе, файл в %WINDIR%\Fonts, семейство Tk, насыщенность Tk)
    "segoeuib": ("Segoe UI", "segoeuib.ttf", "Segoe UI", "bold"),
    "impact": ("Impact", "impact.ttf", "Impact", "normal"),
    "georgia": ("Georgia", "georgia.ttf", "Georgia", "normal"),
}
TEXT_COLORS = ["#ffffff", "#000000", "#ffd400", "#ff3b30", "#ff9500", "#34c759", "#0a84ff", "#7c5cff"]
LANES_FULL = f"Больше дорожек нельзя: до {MAX_V} поверх видео и до {MAX_A} для звука"

_VIDEO_EXT = "*.mp4 *.mov *.m4v *.mkv *.webm *.avi *.wmv *.flv *.mts *.m2ts *.ts *.3gp *.mpg *.mpeg *.ogv"
_AUDIO_EXT = "*.mp3 *.wav *.m4a *.aac *.flac *.ogg *.opus"
_IMAGE_EXT = "*.png *.jpg *.jpeg *.jfif *.jpe *.bmp *.webp *.gif *.tif *.tiff"
VIDEO_TYPES = [
    ("Все поддерживаемые", f"{_VIDEO_EXT} {_AUDIO_EXT} {_IMAGE_EXT}"),
    ("Видео", _VIDEO_EXT),
    ("Аудио", _AUDIO_EXT),
    ("Картинки", _IMAGE_EXT),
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
    "ovl": "#1e3550", "ovl_line": "#35608f", "txt": "#1d4642", "txt_line": "#2f7d73", "aud": "#14273a",
    "aud_line": "#2b5a85", "wave_aud": "#5ab0ff", "drop": "#24304a",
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
    "join": ("\uE71B", "∪"), "text": ("\uE8D2", "T"), "picture": ("\uE8B9", "▣"),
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


def frame_gaps(ffprobe, path, vindex, start):
    """Места, где кадр стоит на экране дольше 0,1 с (запись экрана без движения): [(начало, конец)] в секундах."""
    try:
        r = run_text([ffprobe, "-v", "error", "-select_streams", str(vindex), "-show_entries", "packet=pts_time",
                      "-of", "csv=p=0", path], timeout=60)
    except (OSError, subprocess.SubprocessError):
        return []
    pts = sorted(float(x) - start for x in re.findall(r"-?\d+\.\d+", r.stdout))
    return [(a, b) for a, b in zip(pts, pts[1:]) if b - a > 0.1]


def probe_media(ffmpeg, ffprobe, path):
    """Читает длительность, размеры и дорожки файла. Ошибки — ValueError с понятным текстом."""
    path = os.path.abspath(path)
    if not os.path.isfile(path):
        raise ValueError("файл не найден")
    info = {
        "id": os.path.normcase(path), "path": path, "name": os.path.basename(path), "duration": 0.0,
        "hasVideo": False, "hasAudio": False, "vindex": 0, "aindex": 0, "width": 0, "height": 0,
        "fps": 0.0, "vcodec": "", "acodec": "", "container": "", "start": 0.0, "sar": False,
        "pix_fmt": "", "profile": "", "image": False, "gaps": [],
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
            top, avg = parse_rate(v.get("r_frame_rate")), parse_rate(v.get("avg_frame_rate"))
            if top > 0 and avg > 0 and abs(top - avg) > 0.1 * top:  # частота кадров переменная
                info["gaps"] = frame_gaps(ffprobe, path, int(v.get("index", 0)), info["start"])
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
    if set(str(info["container"]).split(",")) & IMAGE_FORMATS:
        if not info["hasVideo"] or info["width"] <= 0 or info["height"] <= 0:
            raise ValueError("не удалось прочитать картинку")
        info.update(image=True, hasAudio=False, duration=STILL_DEFAULT, fps=25.0, start=0.0)
        # ffmpeg поворачивает снимок по метке EXIF, а ffprobe сообщает размер как в файле. Столбик шириной
        # в 1 пиксель из готового кадра (оттенки серого) занимает ровно «высоту на экране» байт.
        # Заодно проверяем, что картинка вообще читается.
        try:
            r = subprocess.run([ffmpeg, "-hide_banner", "-nostdin", "-v", "error"] + image_args(info)
                               + ["-frames:v", "1", "-vf", "format=gray,crop=1:ih", "-f", "rawvideo", "-"],
                               stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                               timeout=60, creationflags=NO_WINDOW)
        except (OSError, subprocess.SubprocessError):
            raise ValueError("не удалось прочитать картинку")
        hd = len(r.stdout)
        if hd <= 0:
            raise ValueError("не удалось прочитать картинку")
        if hd != info["height"]:  # снимок повёрнут на 90°
            info["width"], info["height"] = info["height"], info["width"]
        return info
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


def image_args(m):
    """Вход ffmpeg для картинки. Без -ss и -loop: картинка читается один раз, повторяет её фильтр loop."""
    if "webp_anim" in str(m.get("container")):
        return ["-f", "webp_anim", "-i", m["path"]]
    codec = ["-c:v", m["vcodec"]] if m.get("vcodec") else []  # декодер по содержимому, а не по расширению
    return ["-f", "image2", "-pattern_type", "none"] + codec + ["-i", m["path"]]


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


def vtrim(skip, cut=True, speed=1.0):
    """Сдвиг на skip секунд назад; cut — ещё и выбросить кадры раньше этой точки (как -ss).
    speed — скорость клипа: время сжимается (2 — вдвое быстрее) до выборки кадров фильтром fps."""
    if speed == 1:
        if skip <= 0:
            return ""
        trim = f"trim=start={max(0.0, skip - 0.0005):.6f}," if cut else ""
        return f"{trim}setpts=PTS-{skip:.6f}/TB,"
    if skip <= 0:
        return f"setpts=PTS/{speed:.6g},"
    trim = f"trim=start={max(0.0, skip - 0.0005):.6f}," if cut else ""
    return f"{trim}setpts=(PTS-{skip:.6f}/TB)/{speed:.6g},"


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
    if m.get("image"):
        cmd += image_args(m) + ["-frames:v", "1", "-an", "-vf", fit_filter(w, h, m=m), "-pix_fmt", "rgb24",
                                "-f", "rawvideo", "-"]
    else:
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
    if m.get("image"):
        return extract_frame(ffmpeg, m, t, w, h)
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


# ------------------------------------------- дорожки, текст и сборка кадра

def speed_of(c):
    return float(c.get("speed", 1.0))


def is_rev(c):
    return bool(c.get("rev"))


def clen(c):
    """Длина клипа на таймлайне (главная дорожка или свободная): in/out — секунды файла."""
    return (c["out"] - c["in"]) / speed_of(c)


def ilen(it):
    return clen(it)


def item_end(it):
    return it["start"] + ilen(it)


def tr_len(c):
    """Сколько секунд идёт переход в начале клипа главной дорожки (0 — перехода нет). Не дольше самого клипа;
    огрызок короче MIN_CLIP после перехода не остаётся."""
    tr = c.get("tr")
    if not tr:
        return 0.0
    n = clen(c)
    return n if n - tr["dur"] < MIN_CLIP else tr["dur"]


def fades(c):
    """(появление, затухание) клипа, секунды таймлайна: "fin" и "fout" в модели, не длиннее самого клипа."""
    n = clen(c)
    return min(c.get("fin", 0.0), n), min(c.get("fout", 0.0), n)


def fade_on(c, a, b):
    """(появление, затухание, длина клипа) для куска клипа [a, b) в секундах от его начала; часть, которая
    этот кусок не задевает, — 0. None — кусок целиком виден и слышен как обычно."""
    (fin, fout), n = fades(c), clen(c)
    fin, fout = fin if a < fin - 1e-6 else 0.0, fout if b > n - fout + 1e-6 else 0.0
    return (fin, fout, n) if fin or fout else None


def fade_level(fade, u, F):
    """Яркость (непрозрачность) кадра в момент u от начала клипа, 0..1. Первый кадр появления и последний кадр
    затухания — ровно 0: ролик начинается и кончается чёрным, а не почти чёрным."""
    fin, fout, n = fade
    return (clamp(u / fin, 0.0, 1.0) if fin else 1.0) * (clamp((n - 1.0 / F - u) / fout, 0.0, 1.0) if fout else 1.0)


def fade_ramps(fade, F):
    """То же для фильтра fade: [("in" | "out", начало от начала клипа, длина)]."""
    fin, fout, n = fade
    return ([("in", 0.0, fin)] if fin else []) + ([("out", n - fout - 1.0 / F, fout)] if fout else [])


def fade_vf(ramps, u0, fps):
    """Фильтры ffmpeg для ramps на куске, который начинается через u0 секунд от их нуля. Меняется непрозрачность
    (кадр уже yuva420p): затемнение самой яркости у видео с полным диапазоном кончается серым. fade не умеет
    начинаться раньше нуля, поэтому время кадров сдвигается вперёд и обратно (секунда сверху — запас)."""
    f = ",".join(f"fade=t={t}:st={st + 1:.6f}:d={d:.6f}:alpha=1" for t, st, d in ramps)
    return (f"settb=AVTB,setpts=PTS+{u0 + 1:.6f}/TB,{f},setpts=PTS-{u0 + 1:.6f}/TB,settb=1/({fps})")


def src_at(c, u):
    """Секунда файла через u секунд таймлайна от начала клипа (с учётом скорости и «Назад»)."""
    return c["out"] - u * speed_of(c) if is_rev(c) else c["in"] + u * speed_of(c)


JOIN_EPS = 0.002  # с такой точностью (секунды) части клипа считаются разрезанными встык


def can_join(a, b):
    """Можно ли склеить клип a с идущим сразу за ним b: это соседние части одного файла без вырезанного между
    ними, с одной скоростью и направлением. Картинка — та же самая, текст — тот же самый."""
    kind = a.get("kind", "main")
    if kind != b.get("kind", "main") or a.get("mid") != b.get("mid"):
        return False
    if kind != "main" and (a["track"] != b["track"] or abs(item_end(a) - b["start"]) > JOIN_EPS):
        return False
    if kind in ("text", "image"):
        return a.get("text") == b.get("text") and ilen(a) + ilen(b) <= MAX_STILL
    if speed_of(a) != speed_of(b) or is_rev(a) != is_rev(b):
        return False
    return abs(a["in"] - b["out"] if is_rev(a) else a["out"] - b["in"]) <= JOIN_EPS


def join_kf(a, b, d):
    """Ключевые кадры склейки a и b (d — длина a). Если части не меняли после разреза, это прежние кадры целого
    клипа; если меняли, на стыке добавляются два кадра, чтобы каждая часть осталась там, где была."""
    right = [dict(k, t=k["t"] + d) for k in b.get("kf") or [] if k["t"] >= -KF_EPS - 1e-6]
    left = [k for k in a.get("kf") or [] if k["t"] <= d + KF_EPS and all(abs(k["t"] - q["t"]) > 0.002 for q in right)]
    kf = sorted(left + right, key=lambda k: k["t"])
    # движение — прямые между кадрами, поэтому хватает сравнить его в самих кадрах и на краях частей
    both = [(a, 0.0, u) for u in [0.0, d - 1e-4] + [k["t"] for k in a.get("kf") or [] if 0 < k["t"] < d - 1e-4]] + \
        [(b, d, u) for u in [0.0, clen(b)] + [k["t"] for k in b.get("kf") or [] if 0 < k["t"] < clen(b)]]
    if kf and all(abs(v - kf_at(dict(a, kf=kf), t0 + u)[q]) < 1e-3 for c, t0, u in both for q, v in kf_at(c, u).items()):
        return kf
    e = d - 2 * KF_EPS
    return [k for k in a.get("kf") or [] if k["t"] < e - KF_EPS] + [dict(kf_at(a, e), t=e), dict(kf_at(b, 0.0), t=d)] + \
        [k for k in right if k["t"] > d + KF_EPS]


def join_into(a, b):
    """Продлевает a до конца b (сам b потом убирает вызывающий) — обратное разрезу: появление и переход
    остаются от a, затухание — от b, движение — от каждой части своё, остальные свойства — от a."""
    d = clen(a)
    if a.get("kf") or b.get("kf"):
        a["kf"] = join_kf(a, b, d)
    if a.get("kind") in ("text", "image"):
        a["out"] = d + clen(b)
    elif is_rev(a):
        a["in"] = b["in"]
    else:
        a["out"] = b["out"]
    a.pop("fout", None)
    if b.get("fout"):
        a["fout"] = b["fout"]


def src_span(c, u0, u1):
    """(меньшая, большая) секунда файла для отрезка таймлайна [u0, u1] от начала клипа."""
    a, b = src_at(c, u0), src_at(c, u1)
    return (a, b) if a <= b else (b, a)


def speed_label(s):
    return f"{s:g}".replace(".", ",") + "×"  # 0,5×  1×  1,25×


def speed_suffix(c):
    """Хвост подписи клипа на таймлайне: « · 0,5× · назад»."""
    s = speed_of(c)
    return (f" · {speed_label(s)}" if abs(s - 1) > 1e-9 else "") + (" · назад" if is_rev(c) else "")


def atempo_chain(s):
    """Фильтры atempo для скорости s (с запятой в конце; пусто для 1×). Каждый множитель в [0.5, 2]:
    так звук смешивается, а не выбрасывается кусками."""
    if abs(s - 1) < 1e-9:
        return ""
    n = max(1, math.ceil(abs(math.log2(s)) - 1e-9))
    return ",".join([f"atempo={s ** (1 / n):.6f}"] * n) + ","


def rev_chunk(w, h, fps, cap=2.0):
    """Длина региона с обратным слоем w×h при экспорте, с: reverse держит в памяти все кадры куска
    (около 2,5 байта на пиксель кадра), так что кусок — в пределах REV_BUDGET."""
    return clamp(REV_BUDGET / (w * h * 2.5 * max(parse_rate(fps), 1.0)), 0.25, cap)


def clone(d):
    """Глубокая копия клипа (только простые значения): у копии свои списки."""
    return json.loads(json.dumps(d))


# Ключевые кадры картинки, видео поверх и текста: {"t", "x", "y", "w"} или {"t", "x", "y", "size"},
# t — секунды таймлайна от начала клипа (клип переносят — движение едет вместе с ним), по возрастанию.
# Пока кадры есть, обычные x, y, w | size для картинки не используются: это запас на случай, если кадры уберут.

def kf_at(it, u):
    """x, y, w|size в момент u (секунды от начала клипа): линейно между кадрами, до первого и после
    последнего — постоянно; без кадров — обычные значения."""
    keys, kf = ANIM_KEYS[it["kind"]], it.get("kf") or []
    if not kf:
        return {k: it[k] for k in keys}
    if u <= kf[0]["t"]:
        return {k: kf[0][k] for k in keys}
    for a, b in zip(kf, kf[1:]):
        if u <= b["t"]:
            r = (u - a["t"]) / (b["t"] - a["t"])
            return {k: a[k] + (b[k] - a[k]) * r for k in keys}
    return {k: kf[-1][k] for k in keys}


def kf_on(it, u):
    """Курсор на клипе: u секунд от его начала, клип виден в кадре на паузе."""
    return 0.0 <= u < ilen(it)


def kf_find(it, u):
    """Номер ключевого кадра не дальше KF_EPS от u (ближайшего) или None."""
    best = min(((abs(k["t"] - u), i) for i, k in enumerate(it.get("kf") or [])), default=None)
    return best[1] if best is not None and best[0] <= KF_EPS else None


def kf_set(it, u, **vals):
    """Ключевой кадр в момент u (уже стоящий рядом или новый — со значениями, которые там сейчас),
    затем в него пишутся vals."""
    kf = it.setdefault("kf", [])
    i = kf_find(it, u)
    if i is None:
        k = {"t": round(u, 4), **kf_at(it, u)}
        i = bisect.bisect_left([q["t"] for q in kf], k["t"])
        kf.insert(i, k)
    kf[i].update(vals)
    return kf[i]


def kf_remove(it, i):
    """Убирает кадр i; после последнего клип остаётся там, где этот кадр его держал."""
    k = it["kf"].pop(i)
    if not it["kf"]:
        it.update({q: k[q] for q in ANIM_KEYS[it["kind"]]})
        it["kf"] = []


def kf_clear(it, u):
    """Убирает все кадры; клип остаётся таким, каким был в момент u."""
    it.update(kf_at(it, clamp(u, 0.0, ilen(it))))
    it["kf"] = []


def kf_inside(it):
    """Сколько ключевых кадров лежит на самом клипе (их рисует таймлайн)."""
    n = ilen(it)
    return sum(1 for k in it.get("kf") or [] if -KF_EPS <= k["t"] <= n + KF_EPS)


def kf_prune(it):
    """После обрезки или разреза: кадры за краями клипа не нужны, кроме ближайшего с каждой стороны
    (движение внутри не меняется). Если на клипе кадров не осталось и все лежат по одну сторону —
    клип и так стоит на месте: кадры убираются."""
    kf = it.get("kf")
    if not kf:
        return
    n = ilen(it)
    before = [k for k in kf if k["t"] < -KF_EPS]
    after = [k for k in kf if k["t"] > n + KF_EPS]
    inside = [k for k in kf if -KF_EPS <= k["t"] <= n + KF_EPS]
    if not inside and not (before and after):
        kf_clear(it, 0.0)
        return
    keep = before[-1:] + inside + after[:1]
    if len(keep) != len(kf):
        it["kf"] = keep


def kf_fs_ref(it, h):
    """Текст с ключевыми кадрами: размер шрифта для обводки и промежутка между строками — один на весь
    клип (drawtext не меняет их по ходу), средний между самым маленьким и самым большим."""
    sizes = [k["size"] for k in it["kf"]]
    return max(4, int(round(h * (min(sizes) + max(sizes)) / 2)))


def kf_expr(kf, key, off, dur, mul=1.0):
    """ffmpeg-выражение от t (секунды от начала региона) для mul × значение key в момент off + t.
    Берутся только отрезки, задевающие [0, dur]."""
    def lin(a, b):
        q = (b[key] - a[key]) / (b["t"] - a["t"])
        return f"{(a[key] + q * (off - a['t'])) * mul:.6f}{q * mul:+.6f}*t"
    pieces = []  # (конец в секундах региона или None, выражение)
    if off < kf[0]["t"]:
        pieces.append((kf[0]["t"] - off, f"{kf[0][key] * mul:.6f}"))
    for a, b in zip(kf, kf[1:]):
        if b["t"] - off > 0 and a["t"] - off < dur:
            pieces.append((b["t"] - off, lin(a, b)))
    pieces.append((None, f"{kf[-1][key] * mul:.6f}"))
    out = []
    for end, e in pieces:
        if end is not None and end <= 0:
            continue
        out.append((end, e))
        if end is None or end >= dur:
            break
    expr = out[-1][1]
    for end, e in reversed(out[:-1]):
        expr = f"if(lt(t,{end:.6f}),{e},{expr})"
    return expr


def group(it):
    """«v» — дорожки поверх видео, «a» — дорожки звука."""
    return "v" if it["kind"] in ("video", "image", "text") else "a"


def audible(m, c):
    return bool(m.get("hasAudio")) and not c.get("muted") and c.get("volume", 1.0) > 0.001


_DRAWTEXT_OK: dict = {}


def drawtext_ok(ffmpeg):
    """drawtext с text_align есть (FFmpeg 6.1 и новее, собранный с libfreetype)."""
    if not ffmpeg:
        return False
    if ffmpeg not in _DRAWTEXT_OK:
        try:
            out = run_text([ffmpeg, "-hide_banner", "-h", "filter=drawtext"], timeout=20).stdout
            _DRAWTEXT_OK[ffmpeg] = "text_align" in (out or "")
        except (OSError, subprocess.SubprocessError):
            _DRAWTEXT_OK[ffmpeg] = False
    return _DRAWTEXT_OK[ffmpeg]


def font_file(key):
    d = os.path.join(os.environ.get("WINDIR", r"C:\Windows"), "Fonts")
    for f in (FONTS.get(key, FONTS["segoeuib"])[1], "segoeui.ttf", "arial.ttf"):
        p = os.path.join(d, f)
        if os.path.isfile(p):
            return p
    return None  # шрифта нет — текст не рисуется


def ff_quote_path(p):
    """Путь внутри '...' в графе фильтров: fontfile='C\\:/Windows/Fonts/a.ttf'."""
    return p.replace("\\", "/").replace(":", "\\:")


def text_file(dirpath, text):
    """Файл с текстом для drawtext. Имя — хеш текста, ffmpeg запускается в этой папке (cwd), поэтому
    ни текст, ни путь к профилю пользователя (кириллица, кавычки) в граф фильтров не попадают."""
    name = "t_" + hashlib.sha1(text.encode("utf-8")).hexdigest()[:16] + ".txt"
    path = os.path.join(dirpath, name)
    if not os.path.isfile(path):
        tmp = f"{path}.{os.getpid()}.{threading.get_ident()}.tmp"
        with open(tmp, "w", encoding="utf-8", newline="\n") as f:  # UTF-8 без BOM
            f.write(text)
        try:
            os.replace(tmp, path)
        except OSError:  # тот же файл уже записал другой поток или процесс, и ffmpeg держит его открытым
            try:
                os.remove(tmp)
            except OSError:
                pass
            if not os.path.isfile(path):
                raise
    return name


def drawtext_args(it, w, h, text_dir, vals=None, anim=None):
    """vals — x, y, size в этот момент (kf_at; без них — из самого клипа); anim — (кадры, u0, dur):
    положение и размер меняются по ходу региона (выражения от t)."""
    text = str(it.get("text") or "").replace("\r\n", "\n").replace("\r", "\n").rstrip("\n")
    font = font_file(it.get("font"))
    if not text.strip() or not font:
        return ""  # рисовать нечего — слой пропускается
    v = vals or it
    fs = max(4, int(round(v["size"] * h)))
    ref = kf_fs_ref(it, h) if it.get("kf") else fs  # обводка и промежуток строк — постоянные (целые числа)
    if anim:
        kf, u0, dur = anim
        size = f"fontsize='max(4,round({kf_expr(kf, 'size', u0, dur, mul=h)}))'"
    else:
        size = f"fontsize={fs}"
    o = [f"fontfile='{ff_quote_path(font)}'", f"textfile={text_file(text_dir, text)}", "expansion=none",
         "text_align=C", size, f"line_spacing={round(ref * 0.1)}", f"fontcolor=0x{it['color'][1:]}"]
    if it.get("outline"):
        o += [f"borderw={max(1, round(ref / 14))}", "bordercolor=black"]
    if anim:
        o += [f"x='round({kf_expr(kf, 'x', u0, dur, mul=w)})-text_w/2'",
              f"y='round({kf_expr(kf, 'y', u0, dur, mul=h)})-text_h/2'"]
    else:
        o += [f"x={round(v['x'] * w)}-text_w/2", f"y={round(v['y'] * h)}-text_h/2"]
    return "drawtext=" + ":".join(o)


def _tr_hash(v):
    """Псевдослучайное число 0..1 от номера полоски или квадратика (выражение ffmpeg)."""
    return f"mod(abs(sin({v})*43758.5453),1)"


TR_MASKS = {  # переходы-маски: в какой момент (0..1) точка кадра переключается на новый клип
    "blinds": "mod(Y*8/H,1)",
    "checker": "mod(X*4/W+0.5*mod(floor(Y*6/H),2),1)",
    "comb": "if(mod(floor(Y*12/H),2),X/W,1-X/W)",
    "bars": _tr_hash("floor(Y*54/H)*12.9898+4.1"),
    "dissolve": _tr_hash("floor(X*32/W)*12.9898+floor(Y*18/H)*78.233+1.7"),
    "clock": "mod(atan2(X-W/2,H/2-Y)/(2*PI)+1,1)",
    "wheel": "mod(atan2(X-W/2,H/2-Y)*4/PI+8,1)",
    "diamond": "abs(X/W-0.5)+abs(Y/H-0.5)",
}


def transition_graph(kind, a, b, out, w, h, fps, u0, d, fast=False):
    """Части графа ffmpeg: переход от кадра [a] к кадру [b] (оба w×h, частота fps, время с нуля) -> [out].
    u0 — сколько секунд перехода прошло к началу куска, d — его длина; fast — быстрее, но грубее
    (предпросмотр). Всё считается от времени, поэтому переход, разрезанный на куски, выглядит так же, как целый."""
    p = f"clip((t+{u0:.6f})/{d:.6f},0,1)"
    if kind in TR_MASKS:
        # Карта считается один раз: чем точка светлее, тем раньше на ней новый клип. Дальше карта только
        # светлеет со временем (eq), и lut делает из неё чёрно-белую маску — это в 10–20 раз быстрее,
        # чем считать выражение для каждой точки каждого кадра.
        return [f"color=c=black:s={w}x{h}:r={fps},format=gray,trim=end_frame=1,geq=lum='254*(1-({TR_MASKS[kind]}))',"
                f"loop=loop=-1:size=1:start=0,setpts=N,eq=brightness='{p}-0.5':eval=frame,"
                f"lut=y='if(gt(val,127),255,0)'[{out}m]",
                f"[{b}][{out}m]alphamerge[{out}b]",
                f"[{a}][{out}b]overlay=eof_action=pass:shortest=0:format=yuv420[{out}]"]
    if kind == "fade":  # новый кадр постепенно проступает сквозь старый
        return [f"[{a}]format=yuv420p,settb=AVTB[{out}a]", f"[{b}]format=yuv420p,settb=AVTB[{out}b]",
                f"[{out}a][{out}b]xfade=transition=fade:duration={d:.6f}:offset={-u0:.6f}[{out}]"]
    if kind == "black":  # старый гаснет до чёрного, затем из чёрного выходит новый
        half = d / 2
        ov = "overlay=eof_action=pass:shortest=0:format=yuv420"
        return [f"color=c=black:s={w}x{h}:r={fps}[{out}k]",
                f"[{a}]format=yuva420p,{fade_vf([('out', 0.0, half)], u0, fps)}[{out}a]",
                f"[{b}]format=yuva420p,{fade_vf([('in', half, half)], u0, fps)}[{out}b]",
                f"[{out}k][{out}a]{ov}[{out}m]", f"[{out}m][{out}b]{ov}[{out}]"]
    if kind == "push":
        return [f"[{a}]format=yuv444p,settb=AVTB[{out}a]", f"[{b}]format=yuv444p,settb=AVTB[{out}b]",
                f"[{out}a][{out}b]xfade=transition=slideleft:duration={d:.6f}:offset={-u0:.6f},format=yuv420p[{out}]"]
    ov = "eval=frame:eof_action=pass:shortest=0:format=yuv420"
    resize = "eval=frame:flags=" + ("fast_bilinear" if fast else "bilinear")

    def size(v):
        return f"max(2,2*round(({v})/2))"

    if kind == "doors":  # старый кадр разъезжается половинами
        hw = w // 4 * 2
        return [f"[{a}]split[{out}l][{out}r]", f"[{out}l]crop={hw}:{h}:0:0[{out}lc]",
                f"[{out}r]crop={w - hw}:{h}:{hw}:0[{out}rc]",
                f"[{b}][{out}lc]overlay=x='-{hw}*{p}':y=0:{ov}[{out}m]",
                f"[{out}m][{out}rc]overlay=x='{hw}+{w - hw}*{p}':y=0:{ov}[{out}]"]
    if kind == "bounce":  # новый кадр падает сверху и дважды подпрыгивает
        y = (f"if(lt({p},0.4),-1+pow({p}/0.4,2),if(lt({p},0.75),-0.25*(1-pow(({p}-0.575)/0.175,2)),"
             f"-0.07*(1-pow(({p}-0.875)/0.125,2))))")
        return [f"[{a}][{b}]overlay=x=0:y='{h}*({y})':{ov}[{out}]"]
    if kind in ("cube", "flip"):
        if kind == "cube":  # две соседние грани поворачивающегося куба
            c, s = f"cos({p}*PI/2)", f"sin({p}*PI/2)"
            wa, wb, hh = f"{w}*{c}/({c}+{s})", f"{w}*{s}/({c}+{s})", f"{h}/({c}+{s})"
            xa, xb = "0", f"{w}-overlay_w"
        else:
            wa, wb, hh = f"{w}*max(0,cos({p}*PI))", f"{w}*max(0,-cos({p}*PI))", f"{h}"
            xa = xb = f"({w}-overlay_w)/2"
        yy = "(main_h-overlay_h)/2"
        # слой тоньше 4 точек (грань повёрнута ребром) уезжает за кадр
        return [f"[{a}]split[{out}a][{out}c]", f"[{out}c]drawbox=c=black:t=fill[{out}k]",
                f"[{out}a]scale=w='{size(wa)}':h='{size(hh)}':{resize}[{out}s]",
                f"[{b}]scale=w='{size(wb)}':h='{size(hh)}':{resize}[{out}t]",
                f"[{out}k][{out}s]overlay=x='if(lt(overlay_w,4),-9,{xa})':y='{yy}':{ov}[{out}m]",
                f"[{out}m][{out}t]overlay=x='if(lt(overlay_w,4),-9,{xb})':y='{yy}':{ov}[{out}]"]
    # вращение: кадр ложится на прозрачный квадрат со стороной в диагональ кадра, поворачивается и сжимается
    side = int(math.ceil(math.hypot(w, h) / 2)) * 2
    cx, cy = f"{w / 2}", f"{h / 2}"
    if kind == "news":  # новый кадр вылетает из центра, как газета
        top, base, zoom, ang = b, a, p, f"-6*PI*(1-{p})"
    elif kind == "vortex":  # старый закручивается в точку
        top, base, zoom, ang = a, b, f"pow(1-{p},1.3)", f"5*PI*{p}*{p}"
    else:  # fly: старый сжимается и улетает по дуге в правый верхний угол
        top, base, zoom, ang = a, b, f"max(0.12,1-1.6*{p})", f"2.5*PI*{p}*{p}"
        cx, cy = f"{w}*(0.5-0.25*sin(PI*{p})+0.75*{p}*{p})", f"{h}*(0.5+0.3*sin(PI*{p})-0.75*{p}*{p})"
    sz = size(f"{side}*({zoom})")
    return [f"[{top}]format=yuva420p,rotate=a='{ang}':ow={side}:oh={side}:c=black@0:bilinear={0 if fast else 1},"
            f"scale=w='{sz}':h='{sz}':{resize}[{out}s]",
            f"[{base}][{out}s]overlay=x='{cx}-overlay_w/2':y='{cy}-overlay_h/2':{ov}[{out}]"]


def _cout(m, cin, cout):
    return cout if cout is not None else float((m or {}).get("duration") or cin)


class Layer:
    """Один видимый клип внутри региона."""
    __slots__ = ("kind", "m", "uid", "start", "cin", "it", "cout", "speed", "rev", "fade")

    def __init__(self, kind, m, uid, start, cin, it, cout=None, speed=1.0, rev=False, fade=None):
        # kind: main | video | image | text; m: файл (у текста None); start: начало клипа на таймлайне;
        # cin, cout: его «in» и «out» (секунды файла); it: копия элемента (у главной дорожки None);
        # speed, rev: скорость и «Назад»; fade: появление и затухание в этом регионе (fade_on) или None
        self.kind, self.m, self.uid, self.start, self.cin, self.it = kind, m, uid, start, cin, it
        self.fade = fade
        self.cout, self.speed, self.rev = _cout(m, cin, cout), float(speed), bool(rev)


class Sound:
    """Один источник звука внутри региона."""
    __slots__ = ("m", "uid", "start", "cin", "volume", "cout", "speed", "rev", "proxy", "fade")

    def __init__(self, m, uid, start, cin, volume, cout=None, speed=1.0, rev=False, fade=None):
        self.m, self.uid, self.start, self.cin, self.volume = m, uid, start, cin, volume
        self.cout, self.speed, self.rev = _cout(m, cin, cout), float(speed), bool(rev)
        self.fade = fade
        self.proxy = None  # экспорт: звук с изменённой скоростью, заранее собранный в файл (s16le)


def x_src(x, u):
    """Секунда файла через u секунд таймлайна от начала клипа (для Layer и Sound)."""
    return x.cout - u * x.speed if x.rev else x.cin + u * x.speed


def still_src(x, u, F):
    """Секунда файла для кадра на паузе в момент u от начала клипа — тот же кадр, что показывает
    воспроизведение с частотой F. У обычного клипа (1×, вперёд) — как раньше."""
    if x.speed == 1 and not x.rev:
        return x_src(x, u)
    v = u + 0.5 / F
    t = x.cout - v * x.speed if x.rev else x.cin + v * x.speed
    return clamp(t, x.cin, max(x.cin, x.cout - 1.0 / (x.m.get("fps") or 30.0)))


def hold_src(x, F):
    """Секунда файла внутри последнего кадра клипа x при частоте вывода F: на нём он замирает во время перехода."""
    n = (x.cout - x.cin) / x.speed
    gap = 0.5 * x.speed / F if x.rev or x.m.get("gaps") else max(0.5 * x.speed / F, 0.5 / (x.m.get("fps") or 30.0))
    return clamp(x_src(x, n) + (gap if x.rev else -gap), x.cin, x.cout)


class Region:
    """Участок таймлайна, на котором набор клипов не меняется и каждый клип занимает его целиком."""
    __slots__ = ("t0", "t1", "visual", "sounds", "hint", "pf", "tr")

    def __init__(self, t0, t1, visual, sounds, hint):
        self.t0, self.t1, self.visual, self.sounds, self.hint = t0, t1, visual, sounds, hint  # visual: снизу вверх
        self.pf = 25.0  # частота кадров предпросмотра (для кадра на паузе)
        # переход к клипу главной дорожки (visual[0]): (вид, длина, уходящий клип или None — из чёрного)
        self.tr = None

    @property
    def dur(self):
        return self.t1 - self.t0

    def local(self, x):
        """Секунды таймлайна от начала клипа до начала региона (для Layer и Sound)."""
        return max(0.0, self.t0 - x.start)

    def src(self, x):
        """Секунда файла в начале региона (для Layer и Sound)."""
        return x_src(x, self.local(x))

    def cut(self, t):
        rg = Region(t, self.t1, self.visual, self.sounds, self.hint)
        rg.pf, rg.tr = self.pf, self.tr
        return rg

    @property
    def simple(self):
        """Хватает старого пути с одним файлом."""
        return (len(self.visual) == 1 and self.visual[0].kind == "main" and self.visual[0].speed == 1
                and not self.visual[0].rev and not self.tr and not self.visual[0].fade and not self.visual[0].m.get("gaps"))

    def key(self):
        """Ключ для кэша кадров на паузе: только простые значения, никаких словарей файлов."""
        out = []
        if self.tr:
            kind, d, old = self.tr
            out.append({"tr": kind, "d": d, "u": round(self.local(self.visual[0]), 3),
                        "m": old.m["id"] if old else None, "s": round(hold_src(old, self.pf), 3) if old else 0})
        for ly in self.visual:
            d = {"k": ly.kind, "m": ly.m["id"] if ly.m else None,
                 "s": round(still_src(ly, self.local(ly), self.pf), 3) if ly.kind in ("main", "video") else 0}
            if ly.it:
                d.update({k: ly.it[k] for k in ("x", "y", "w", "text", "font", "size", "color", "outline")
                          if k in ly.it})
                kf = ly.it.get("kf")
                if kf:  # движется: положение и размер в этот момент (у текста ещё и обводка от всех кадров)
                    d.update({k: round(v, 4) for k, v in kf_at(ly.it, self.local(ly)).items()})
                    if ly.kind == "text":
                        d["ref"] = [min(k["size"] for k in kf), max(k["size"] for k in kf)]
            if ly.fade:
                d["fade"] = round(fade_level(ly.fade, self.local(ly), self.pf), 4)
            out.append(d)
        return json.dumps(out, sort_keys=True, ensure_ascii=False)


def regions_from_segs(segs):
    """Регионы из старого списка кусков главной дорожки (ExportJob, вызванный без регионов)."""
    out, t = [], 0.0
    for i, s in enumerate(segs):
        m, d, uid = s["m"], clen(s), f"seg{i}"
        sp, rv = speed_of(s), is_rev(s)
        rg = Region(t, t + d, [], [], "")
        if m["hasVideo"]:
            rg.visual.append(Layer("main", m, uid, t, s["in"], None, cout=s["out"], speed=sp, rev=rv))
        if audible(m, s):
            rg.sounds.append(Sound(m, uid, t, s["in"], s["volume"], cout=s["out"], speed=sp, rev=rv))
        out.append(rg)
        t += d
    return out


class Inputs:
    """Входы ffmpeg для одного региона: один -i на клип, общий для картинки и звука."""

    def __init__(self, fps, exact=False, still=False, threads=None):
        self.fps, self.exact, self.still, self.threads = fps, exact, still, threads
        self.args, self.keys = [], {}

    def add(self, m, src, span, pre=None):
        """-> (номер входа, head): сколько секунд отрезать фильтром от начала этого входа.
        src — первая нужная секунда файла, span — сколько секунд файла нужно (с учётом скорости);
        pre — на сколько секунд раньше начать (обычно подбирается само)."""
        key = (m["id"], "img") if m.get("image") else (m["id"], round(src, 6), round(span, 6), pre)
        if key in self.keys:
            return self.keys[key]
        th = ["-threads", str(self.threads)] if self.threads else []
        if m.get("image"):
            a, head = th + image_args(m), 0.0
        else:
            src = max(src, 0.0)
            # Читаем чуть раньше и лишнее отрезаем фильтром: сразу после -ss в MP3/AAC 20–60 мс тишины
            # (декодер разогревается). Для кадра на паузе окно больше: у конца файла кадр в t может не найтись.
            # Не меньше кадра файла: продолжению клипа нужен кадр, который стоит чуть раньше src.
            pre = pre or (0.6 if self.still else max(0.1, 1.2 / (m.get("fps") or 30.0)))
            for a, b in m.get("gaps") or ():
                if a < src < b + 0.05:  # нужный кадр появился давно — читаем с него
                    pre = max(pre, src - a + 0.05)
            pre = min(src, pre)
            ss, skip = seek_plan(m, src - pre, exact=self.exact)
            head = skip + pre
            a = th + ["-ss", ss, "-t", f"{head + span + 0.1:.6f}", "-i", m["path"]]
        self.args += a
        self.keys[key] = (len(self.keys), head)
        return self.keys[key]

    def add_raw(self, path, off, dur):
        """Звук без сжатия (s16le, 48 кГц, стерео) с секунды off -> номер входа. Поиск в нём точный до сэмпла."""
        key = ("raw", path, round(off, 6))
        if key not in self.keys:
            self.args += ["-f", "s16le", "-ar", "48000", "-ac", "2", "-ss", f"{off:.6f}", "-t", f"{dur + 0.1:.6f}",
                          "-i", path]
            self.keys[key] = (len(self.keys), 0.0)
        return self.keys[key][0]


def region_video_graph(rg, local_of, w, h, fps, nframes, dur, inp, text_dir, fast, out_fmt):
    """Кадр региона: чёрный фон нужной длины, главное видео, затем наложения по номеру дорожки.
    local_of(ly) — секунды таймлайна от начала клипа до начала региона."""
    F = parse_rate(fps)
    flags = ":flags=fast_bilinear" if fast else ""
    nfr = int(math.ceil(dur * F - 1e-6)) + 1  # сколько кадров должна дать повторяемая картинка
    parts = [f"color=c=black:s={w}x{h}:r={fps}:d={dur + 0.5 / F:.6f}[b0]"]
    b = 0
    Fp = rg.pf if inp.still else F  # частота кадров, для которой считается затухание
    for k, ly in enumerate(rg.visual):
        if ly.kind == "text":
            kf = ly.it.get("kf")
            if kf and not inp.still:  # движется: положение и размер — выражения от времени региона
                dt = drawtext_args(ly.it, w, h, text_dir, anim=(kf, local_of(ly), dur))
            else:
                dt = drawtext_args(ly.it, w, h, text_dir, vals=kf_at(ly.it, local_of(ly)) if kf else None)
            if dt and ly.fade:  # текст рисуется на копии кадра, и проступает уже она: так буквы не темнеют из-за обводки
                parts.append(f"[b{b}]split[u{k}][t{k}]")
                parts.append(f"[t{k}]{dt},format=yuva420p,{fade_vf(fade_ramps(ly.fade, Fp), local_of(ly), fps)}[l{k}]")
                parts.append(f"[u{k}][l{k}]overlay=eof_action=pass:shortest=0:format=yuv420[b{b + 1}]")
                b += 1
            elif dt:
                parts.append(f"[b{b}]{dt}[b{b + 1}]")
                b += 1
            continue
        m = ly.m
        u0 = local_of(ly)
        rev = ""
        if m.get("image"):
            idx, _head = inp.add(m, 0.0, dur)
            pre = f"[{idx}:{m['vindex']}]"
            tail = f",loop=loop=-1:size=1:start=0,fps={fps}:start_time=0,trim=end_frame={nfr}"
        elif ly.rev and not inp.still:
            # Обратный ход без памяти на весь клип: кадры региона берутся вперёд с частотой вывода (их ровно
            # nframes), и reverse переворачивает только их. top — секунда файла в начале региона, A — в конце.
            s = ly.speed
            top = ly.cout - u0 * s
            A = top - nframes * s / F
            lo = max(A, 0.0)
            idx, head = inp.add(m, lo, nframes * s / F)
            shift = head - (lo - A)
            # tpad: если top дальше конца видеопотока (звук длиннее видео), кадров всё равно ровно nframes —
            # перевёрнутый клип начинается с последнего кадра, в такт со своим звуком
            pre = (f"[{idx}:{m['vindex']}]setpts=(PTS-{shift:.6f}/TB)/{s:.6g},fps={fps}:start_time=0,"
                   f"tpad=stop_mode=clone:stop_duration={nframes / F + 1:.3f},trim=end_frame={nframes},")
            tail, rev = "", ",reverse"  # reverse — после масштабирования: в памяти кадры размера слоя
        else:
            # Первый кусок клипа начинается с его первого кадра (как -ss). В продолжении кадры перед src
            # не выбрасываются: fps сам отбросит лишние и возьмёт на каждое место тот же кадр, что и при
            # непрерывном чтении, — на стыке кусков кадр не пропадает и не повторяется. При переменной частоте
            # кадров так читается и первый кусок: на экране должен быть кадр, который длится в этот момент.
            s = 1.0 if inp.still else ly.speed
            src = still_src(ly, u0, rg.pf) if inp.still else x_src(ly, u0)
            idx, head = inp.add(m, src, dur * s)
            vfr = bool(m.get("gaps"))
            if inp.still and (ly.speed != 1 or ly.rev or vfr):
                # кадр, внутри которого src, — как при воспроизведении: fps берёт последний кадр, начавшийся
                # раньше середины своего места, а src сдвинут ровно на эту середину
                move = f"setpts=PTS-({head + (0.001 if vfr else 0.0):.6f}-{0.5 / F:.6f})/TB,"
            else:
                move = vtrim(head, (inp.still or u0 <= 1e-9) and not vfr, s)
            # tpad: видео в файле часто чуть короче звука — в конце клипа держится последний кадр, а не чёрный
            pre = (f"[{idx}:{m['vindex']}]tpad=stop_mode=clone:stop_duration={1 if inp.still else 0.6},"
                   + move + f"fps={fps}:start_time=0,")
            tail = ""
        fd = ""  # появление и затухание — прозрачностью; под клипом главной дорожки чёрный фон
        if ly.fade:
            fd = ",format=yuva420p," + fade_vf(fade_ramps(ly.fade, Fp), u0, fps)
        if ly.kind == "main":
            parts.append(f"{pre}{fit_filter(w, h, fast=fast, m=m)}{tail}{rev}{fd}[l{k}]")
            parts.append(f"[b{b}][l{k}]overlay=eof_action=pass:shortest=0:format=yuv420[b{b + 1}]")
        else:
            it = ly.it
            kf = it.get("kf")
            mw, mh = max(1, m["width"]), m["height"]
            if kf and not inp.still:
                # Движется: картинка один раз сжимается до самого большого размера в регионе, затем каждый кадр —
                # до своего. Ширина, высота и угол считаются так же, как в неподвижном случае (even, round).
                we = kf_expr(kf, "w", u0, dur, mul=w)
                sw = f"max(2,2*round(({we})/2))"
                sh = f"max(2,2*round(ow*{mh}/{mw}/2))"
                xe = f"round({kf_expr(kf, 'x', u0, dur, mul=w)}-({sw})/2)"
                ye = f"round({kf_expr(kf, 'y', u0, dur, mul=h)}-max(2,2*round(({sw})*{mh}/{mw}/2))/2)"
                big = max([kf_at(it, u0)["w"], kf_at(it, u0 + dur)["w"]] +
                          [q["w"] for q in kf if u0 < q["t"] < u0 + dur])
                maxw = even(big * w)
                maxh = even(maxw * mh / mw)
                parts.append(f"{pre}{sar_fix(m)}scale={maxw}:{maxh}{flags}{tail}{rev}{fd},"
                             f"scale=w='{sw}':h='{sh}':eval=frame{flags}[l{k}]")
                parts.append(f"[b{b}][l{k}]overlay=x='{xe}':y='{ye}':eval=frame:eof_action=pass:shortest=0:"
                             f"format=yuv420[b{b + 1}]")
            else:
                v = kf_at(it, u0) if kf else it  # кадр на паузе: положение и размер в этот момент
                ow = even(v["w"] * w)
                oh = even(ow * mh / mw)
                x, y = round(v["x"] * w - ow / 2), round(v["y"] * h - oh / 2)
                parts.append(f"{pre}{sar_fix(m)}scale={ow}:{oh}{flags}{tail}{rev}{fd}[l{k}]")
                parts.append(f"[b{b}][l{k}]overlay=x={x}:y={y}:eof_action=pass:shortest=0:format=yuv420[b{b + 1}]")
        b += 1
        if ly.kind == "main" and rg.tr:  # наложения и текст рисуются уже поверх перехода
            kind, d, old = rg.tr
            back = f"color=c=black:s={w}x{h}:r={fps}:d={dur + 0.5 / F:.6f}"
            if old:  # уходящий клип замер на последнем кадре
                idx, head = inp.add(old.m, hold_src(old, rg.pf if inp.still else F), 1 / F, pre=0.6)
                parts.append(f"[{idx}:{old.m['vindex']}]tpad=stop_mode=clone:stop_duration=1,"
                             f"setpts=PTS-({head:.6f}-{0.5 / F:.6f})/TB,fps={fps}:start_time=0,trim=end_frame=1,"
                             f"{fit_filter(w, h, fast=fast, m=old.m)},loop=loop=-1:size=1:start=0,setpts=N,"
                             f"trim=end_frame={nfr}[told]")
                parts += [f"{back}[tback]", "[tback][told]overlay=eof_action=pass:shortest=0:format=yuv420[ta]"]
            else:
                parts.append(f"{back},format=yuv420p[ta]")
            parts += transition_graph(kind, "ta", f"b{b}", f"b{b + 1}", w, h, fps, u0, d, fast)
            b += 1
    # trim — последний фильтр, после всех наложений: так кадров ровно nframes
    parts.append(f"[b{b}]trim=end_frame={nframes},setpts=PTS-STARTPTS,format={out_fmt},setsar=1[v]")
    return ";".join(parts)


def region_audio_graph(rg, local_of, dur, inp):
    """Звук региона: каждый источник ровно dur секунд, несколько — простая сумма (amix normalize=0).
    local_of(s) — секунды таймлайна от начала клипа до начала региона."""
    parts, labels = [], []
    fmt = "aformat=sample_fmts=fltp:sample_rates=48000:channel_layouts=stereo,"
    for j, s in enumerate(rg.sounds):
        u0 = local_of(s)
        env = ""  # появление и затухание: как в fade_vf, afade тоже не начинается раньше нуля
        if s.fade:
            fin, fout, n = s.fade
            env = (f"asetpts=PTS+{u0 + 1:.6f}/TB," + (f"afade=t=in:st=1:d={fin:.6f}," if fin else "")
                   + (f"afade=t=out:st={n - fout + 1:.6f}:d={fout:.6f}," if fout else "")
                   + f"asetpts=PTS-{u0 + 1:.6f}/TB,")
        end = f"volume={s.volume:.4f},{env}apad,atrim=duration={dur:.6f}[s{j}]"
        if s.proxy:  # экспорт: звук с другой скоростью уже собран целиком — стыки регионов совпадают бит в бит
            idx = inp.add_raw(s.proxy, u0, dur)
            parts.append(f"[{idx}:a]{fmt}{end}")
            labels.append(f"[s{j}]")
            continue
        sp = s.speed
        if s.rev:  # с другой скоростью — чуть дальше вниз по файлу: хвост atempo уйдёт в обрезку
            top = s.cout - u0 * sp
            lo = max(0.0, top - dur * sp - (ATEMPO_EXTRA if abs(sp - 1) > 1e-9 else 0.0))
            span = top - lo
        else:
            lo, span = x_src(s, u0), dur * sp
        idx, head = inp.add(s.m, lo, span)
        # aresample до обрезки начала: так стык совпадает с непрерывным чтением файла бит в бит.
        # min_comp: после -ss в .m4a первый кусок звука бывает на доли миллисекунды позже нужного места;
        # без него swr дополняет тишиной только разрыв от 1 мс, и весь кусок съезжает раньше.
        cut = f"atrim=start={head:.6f},asetpts=PTS-STARTPTS," if head > 0 else ""
        # «Назад»: apad до обрезки — если звук кончается раньше top, кусок начинается с тишины, а не раньше времени
        back = f"apad,atrim=duration={span:.6f},asetpts=PTS-STARTPTS,areverse," if s.rev else ""
        # предпросмотр с другой скоростью: atempo на каждом стыке начинается заново — короткое затухание
        # вместо щелчка (в экспорте такого звука нет: там он собран заранее)
        fade = (f"afade=t=in:d={SEAM_FADE},afade=t=out:st={max(0.0, dur - SEAM_FADE):.6f}:d={SEAM_FADE},"
                if abs(sp - 1) > 1e-9 else "")
        tempo = f"apad=pad_dur={ATEMPO_EXTRA},{atempo_chain(sp)}" if abs(sp - 1) > 1e-9 else ""
        parts.append(f"[{idx}:{s.m['aindex']}]aresample=48000:first_pts=0:min_comp=0.00001,{cut}"
                     f"{fmt}{back}{tempo}{fade}{end}")
        labels.append(f"[s{j}]")
    if not labels:
        return f"anullsrc=r=48000:cl=stereo,atrim=duration={dur:.6f}[a]"
    if len(labels) == 1:
        return parts[0][:-len(labels[0])] + "[a]"
    return ";".join(parts) + ";" + "".join(labels) + \
        f"amix=inputs={len(labels)}:duration=first:dropout_transition=0:normalize=0[a]"


def region_video_cmd(ffmpeg, rg, pw, ph, fps, text_dir):
    """Кадры региона для предпросмотра (rgb24). Одна главная дорожка — прежний простой путь через -vf."""
    base = [ffmpeg, "-hide_banner", "-nostdin", "-v", "error"]
    if rg.simple:
        ly = rg.visual[0]
        m = ly.m
        ss, skip = seek_plan(m, rg.src(ly))
        # start_time=0: если первый кадр позже начала куска, он повторяется, а не сдвигается вперёд
        return base + ["-ss", ss, "-t", f"{rg.dur + skip:.3f}", "-i", m["path"], "-map", f"0:{m['vindex']}", "-an",
                       "-vf", vtrim(skip) + f"fps={fps:.4f}:start_time=0," + fit_filter(pw, ph, fast=True, m=m),
                       "-pix_fmt", "rgb24", "-f", "rawvideo", "-"]
    # по два потока декодера на вход: процесс с тремя HD-файлами занимает ~170 МБ, а не ~415 МБ
    inp = Inputs(f"{fps:.4f}", threads=2)
    n = max(1, int(math.ceil(rg.dur * fps - 1e-6)))
    g = region_video_graph(rg, rg.local, pw, ph, f"{fps:.4f}", n, rg.dur, inp, text_dir, True, "rgb24")
    return base + inp.args + ["-filter_complex", g, "-map", "[v]", "-pix_fmt", "rgb24", "-f", "rawvideo", "-"]


def region_audio_cmd(ffmpeg, rg):
    """Звук региона для предпросмотра (s16le, 48 кГц, стерео). Всегда через граф: на каждом стыке есть разгон."""
    inp = Inputs("25", threads=2)
    g = region_audio_graph(rg, rg.local, rg.dur, inp)
    return [ffmpeg, "-hide_banner", "-nostdin", "-v", "error"] + inp.args + \
        ["-filter_complex", g, "-map", "[a]", "-acodec", "pcm_s16le", "-f", "s16le", "-"]


def extract_composite(ffmpeg, rg, w, h, text_dir):
    """Кадр на паузе со всеми наложениями и текстом (PPM). У конца файла берётся его последний кадр (tpad)."""
    if not ffmpeg:
        return None
    inp = Inputs("25", still=True, threads=2)
    try:
        g = region_video_graph(rg, rg.local, w, h, "25", 1, rg.dur, inp, text_dir, False, "rgb24")
    except OSError as e:  # не удалось записать файл с текстом
        log.warning("кадр: %s", e)
        return None
    cmd = [ffmpeg, "-hide_banner", "-nostdin", "-v", "error"] + inp.args + \
        ["-filter_complex", g, "-map", "[v]", "-frames:v", "1", "-pix_fmt", "rgb24", "-f", "rawvideo", "-"]
    try:
        r = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                           cwd=text_dir if os.path.isdir(text_dir) else None, timeout=60, creationflags=NO_WINDOW)
    except (OSError, subprocess.SubprocessError):
        return None
    size = w * h * 3
    if len(r.stdout) < size:
        return None
    return ppm_header(w, h) + r.stdout[:size]


# -------------------------------------------------------------- плеер

class PlaybackSession:
    """Одно воспроизведение с позиции t0: поток кадров и поток звука из ffmpeg.

    Часы — сколько звука реально проиграла звуковая карта, поэтому картинка
    не уходит от звука. Если звукового устройства нет, часы идут по системному времени.
    """
    CHUNK = AUDIO_RATE * AUDIO_BPS // 20  # 50 мс звука за раз

    def __init__(self, ffmpeg, regions, t0, t_end, pw, ph, fps, cwd):
        self.ffmpeg, self.regions = ffmpeg, regions
        self.t0, self.t_end = t0, t_end
        self.pw, self.ph, self.fps = pw, ph, fps
        self.cwd = cwd  # папка с файлами текста: ffmpeg запускается в ней (drawtext textfile=имя)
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
            cwd = self.cwd if self.cwd and os.path.isdir(self.cwd) else None  # без папки текста видео всё равно идёт
            p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                 creationflags=NO_WINDOW, bufsize=1 << 20, cwd=cwd)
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

    def _vcmd(self, rg):
        return region_video_cmd(self.ffmpeg, rg, self.pw, self.ph, self.fps, self.cwd)

    def _acmd(self, rg):
        return region_audio_cmd(self.ffmpeg, rg)

    @staticmethod
    def _wants_video(rg):
        return bool(rg.visual) and rg.dur >= 0.02

    @staticmethod
    def _wants_sound(rg):
        return bool(rg.sounds)

    def _prespawn(self, pre, i, wanted, make):
        """Следующие регионы (до двух, пока впереди меньше 0.5 с) запускаются заранее: процесс стартует
        0.1–0.4 с, и без этого на коротких регионах картинка и звук запинались бы."""
        R = self.regions
        j, ahead = i + 1, 0.0
        while j < len(R) and j - i <= 2 and ahead < 0.5:
            if j not in pre and wanted(R[j]):
                p = self._spawn(make(R[j]))
                if p is not None:
                    pre[j] = p
            ahead += R[j].dur
            j += 1

    def _video(self):
        pre = {}
        try:
            dt = 1.0 / self.fps
            fsize = self.pw * self.ph * 3
            for i, rg in enumerate(self.regions):
                if self.stop_ev.is_set():
                    return
                end_t = rg.t1
                if not rg.visual:  # картинки нет (только звук или пусто) — чёрный кадр с подписью
                    self._prespawn(pre, i, self._wants_video, self._vcmd)
                    for k in range(max(1, int(math.ceil(rg.dur * self.fps - 1e-6)))):
                        self.ready.set()
                        if not self._put((rg.t0 + k * dt, None, rg.hint)):
                            return
                    continue
                if rg.dur < 0.02:
                    kill_proc(pre.pop(i, None))
                    continue
                proc = pre.pop(i, None) or self._spawn(self._vcmd(rg))
                self._prespawn(pre, i, self._wants_video, self._vcmd)
                tl = rg.t0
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
                            if not self._put((t, self.header + data, None)):
                                return
                    finally:
                        kill_proc(proc)
                    if jump_to is None or jump_to >= end_t - 0.05:
                        break
                    tl = jump_to
                    proc = self._spawn(self._vcmd(rg.cut(jump_to)))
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
            for i, rg in enumerate(self.regions):
                if self.stop_ev.is_set():
                    return
                need = int(round(rg.dur * AUDIO_RATE)) * AUDIO_BPS
                sent = 0
                proc = None
                if rg.sounds:
                    proc = pre.pop(i, None) or self._spawn(self._acmd(rg))
                    if proc is None:
                        return
                self._prespawn(pre, i, self._wants_sound, self._acmd)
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
                while sent < need and not self.stop_ev.is_set():  # тишина до конца региона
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

    def start(self, t0, regions, t_end, pw, ph, fps):
        self.stop()
        self.session = PlaybackSession(self.app.ffmpeg, regions, t0, t_end, pw, ph, fps, self.app.text_dir)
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
        self.live = None  # (файл, ширина, высота), пока тянут край: тогда показываем и запоздавшие — видно, где край
        self.cache: collections.OrderedDict = collections.OrderedDict()

    def request(self, m, t, w, h, live=False):
        """Кадр одного файла: главная дорожка без наложений и край клипа, пока его тянут."""
        ff = self.app.ffmpeg

        def grab():  # у самого конца файла кадра ровно в t может не быть — берём последний
            return extract_frame(ff, m, t, w, h, accurate=True) or extract_last_frame(ff, m, t, w, h)
        self.request_fn((m["id"], round(t, 3), w, h), grab, w, h, (m["id"], w, h) if live else None)

    def request_fn(self, key, fn, w, h, live=None):
        """fn() в фоне возвращает PPM (или None); key — для кэша и чтобы не показать устаревший кадр."""
        self.want, self.live = key, live
        if key in self.cache:
            self.live = None  # нужный кадр уже на экране: запоздавший его не заменит
            self.cache.move_to_end(key)
            with self.lock:
                self.job = None
            self.app.show_frame(self.cache[key], w, h)
            return
        with self.lock:
            self.job = (key, fn, w, h)
            if self.busy:
                return
            self.busy = True
        threading.Thread(target=self._run, daemon=True, name="grab").start()

    def cancel(self):
        self.want = self.live = None
        with self.lock:
            self.job = None

    def _run(self):
        while True:
            with self.lock:
                job, self.job = self.job, None
                if job is None:
                    self.busy = False
                    return
            key, fn, w, h = job
            try:
                ppm = fn()
            except Exception:  # noqa: BLE001  (поток не должен упасть с busy=True: кадры на паузе пропали бы)
                log.exception("grab")
                ppm = None
            self.app.post(self._done, key, ppm, w, h)

    def _done(self, key, ppm, w, h):
        if ppm is not None:
            self.cache[key] = ppm
            while len(self.cache) > 48:
                self.cache.popitem(last=False)
        late = key != self.want
        if self.app.player.playing or late and (ppm is None or (key[0], *key[2:]) != self.live):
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
DISCORD_LIMIT = 20 * 1000 * 1000  # бесплатный Discord принимает файлы до 20 МБ (с августа 2026)
MIN_VIDEO_KBPS = 100  # ниже этого видео превращается в кашу — такое сжатие не предлагаем
FORCE_MIN_VIDEO_KBPS = 24  # нижний предел, когда пользователь всё равно решил сжать длинное видео
SIZE_MARGIN = 0.962  # доля лимита на видео и звук; остальное — запас на неточность кодировщика


def rate_arg(f):
    """Частота кадров для ffmpeg: 29.97 → 30000/1001, 25.0 → 25."""
    for nominal in (24, 30, 60, 120):
        if abs(f - nominal * 1000 / 1001) < 0.01:
            return f"{nominal * 1000}/1001"
    f = min(f, 120.0)
    return str(int(round(f))) if abs(f - round(f)) < 0.01 else f"{f:.3f}"


def size_fps(src_fps):
    """Частота кадров для сжатия: не больше 30 и ровно в целое число раз меньше исходной (50 → 25, 60 → 30),
    чтобы движение оставалось плавным."""
    f = src_fps if src_fps and src_fps > 0 else 30.0
    if f > 30.5:
        f /= math.ceil(f / 30.5)
    return rate_arg(f)


def mp4_overhead(total, fps):
    """Примерный размер оглавления MP4 (растёт с числом кадров и звуковых блоков) плюс заголовки, байт."""
    return total * (fps + 48000 / 1024) * 14 + 64 * 1024


def size_plan(total, aspect, src_short, src_fps, limit=DISCORD_LIMIT, src_kbps=None, force=False):
    """Разрешение, частота кадров и битрейты, чтобы видео длиной total секунд уложилось в limit байт.

    Возвращает None, если видео слишком длинное и в такой размер помещается только каша.
    force — пользователь всё равно хочет сжать: тогда мелкая картинка, 15 к/с и моно-звук.
    src_kbps — битрейт исходников: короткое видео не раздуваем больше него.
    """
    total = max(total, 0.1)
    fps = size_fps(src_fps)
    budget = (limit * SIZE_MARGIN - mp4_overhead(total, parse_rate(fps))) * 8 / 1000 / total  # кбит/с на всё
    ak = 128 if budget >= 1000 else 96 if budget >= 500 else 64
    vk = int(budget - ak)
    if vk < MIN_VIDEO_KBPS:
        if not force:
            return None
        ak = 48 if budget >= 120 else 32
        vk = max(int(budget - ak), FORCE_MIN_VIDEO_KBPS)
        k = math.ceil(parse_rate(fps) / 15.5)  # вдвое меньше кадров — каждый получает вдвое больше битов
        if k > 1:
            num, _, den = fps.partition("/")
            fps = f"{num}/{int(den or 1) * k}"
        short = 240 if vk >= 60 else 144
        if src_short:
            short = max(16, min(short, int(src_short)))
        if aspect >= 1:
            w, h = even(short * aspect), even(short)
        else:
            w, h = even(short), even(short / aspect)
        return {"w": w, "h": h, "fps": fps, "vk": vk, "ak": ak, "force": True, "mono": True}
    vk = min(vk, 8000)
    short = next(s for lim, s in ((3500, 1080), (1600, 720), (900, 540), (600, 480), (0, 360)) if vk >= lim)
    if src_short:
        short = max(16, min(short, int(src_short)))  # больше исходного не увеличиваем
    if src_kbps:
        vk = min(vk, max(int(src_kbps), 500))  # «сжать» не должно делать файл больше исходников
    if aspect >= 1:
        w, h = even(short * aspect), even(short)
    else:
        w, h = even(short), even(short / aspect)
    return {"w": w, "h": h, "fps": fps, "vk": vk, "ak": ak}


def size_plan_max_total(limit=DISCORD_LIMIT, src_fps=30.0):
    """Самое длинное видео (в целых секундах), которое ещё можно сжать в limit байт."""
    fps = parse_rate(size_fps(src_fps))
    per_sec = (MIN_VIDEO_KBPS + 64) * 1000 / 8 + (fps + 48000 / 1024) * 14
    t = int((limit * SIZE_MARGIN - 64 * 1024) / per_sec)
    while t > 0 and size_plan(t, 16 / 9, 360, src_fps, limit) is None:
        t -= 1
    return t


class ExportCancelled(Exception):
    pass


class ExportJob:
    """Экспорт в отдельном потоке; прогресс читается из окна экспорта.

    ffmpeg пишет во временный файл рядом с итоговым; итоговый файл заменяется только после
    успешного завершения, так что отмена или ошибка никогда не портят существующий файл.
    """

    def __init__(self, ffmpeg, segs, out, mode, w, h, fps, quality, ffprobe=None, target=None, regions=None):
        self.ffmpeg, self.ffprobe, self.segs, self.out, self.mode = ffmpeg, ffprobe, segs, out, mode
        self.w, self.h, self.fps, self.quality = w, h, fps, quality
        self.target = target  # {"bytes", "vk", "ak"} — сжать под размер файла (для Discord)
        self.prog_span = (0.0, 1.0)  # какую часть общей полосы занимает текущий шаг
        self.out_bytes = 0
        if regions is None and mode != "copy":  # вызов без регионов: только главная дорожка
            regions = regions_from_segs(segs)
        self.regions = regions  # с перекодированием всё собирается по регионам; segs — для «без перекодирования»
        self.durs = [r.dur for r in regions] if regions else [clen(s) for s in segs]
        self.total = max(sum(self.durs), 0.001)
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

    def _ffmpeg(self, cmd, p0, p1, span, cwd=None):
        log.info("ffmpeg: %s", subprocess.list2cmdline(cmd))
        a, b = self.prog_span
        p0, p1 = a + (b - a) * p0, a + (b - a) * p1
        with self.lock:
            if self.cancelled:
                raise ExportCancelled()
            self.proc = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                                         stderr=subprocess.PIPE, creationflags=NO_WINDOW, text=True,
                                         encoding="utf-8", errors="replace", bufsize=1, cwd=cwd)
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
        for d in self.durs:
            t += d
            n = max(prev + 1, int(round(t * F)))
            frames = n - prev
            plan.append((frames, float(frames / F)))
            prev = n
        return plan

    def _region_cmd(self, rg, local_of, nframes, sdur, venc, aenc, out_args, out_path):
        # Видео ложится на чёрный фон нужной длины: если кадры файла кончились раньше (звук длиннее
        # видео), кусок досчитывается чёрным. Текст пишется в workdir, ffmpeg запускается в нём (cwd).
        inp = Inputs(self.fps, exact=True)
        gv = region_video_graph(rg, local_of, self.w, self.h, self.fps, nframes, sdur, inp, self.workdir, False,
                                "yuv420p")
        ga = region_audio_graph(rg, local_of, sdur, inp)
        return self._base() + inp.args + ["-filter_complex", gv + ";" + ga, "-map", "[v]", "-map", "[a]"] \
            + venc + aenc + out_args + [out_path]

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

    def _prepare_audio(self, workdir):
        """Звук с изменённой скоростью собирается заранее, целиком, в файл без сжатия: atempo, начатый заново
        на стыке кусков, щёлкает, а куски, прочитанные из готового файла, стыкуются бит в бит."""
        snds = {}
        for rg in self.regions or []:
            for x in rg.sounds:
                if abs(x.speed - 1) > 1e-9:
                    snds.setdefault(x.uid, []).append(x)
        if not snds:
            return
        lens = {uid: (xs[0].cout - xs[0].cin) / xs[0].speed for uid, xs in snds.items()}
        total, done = max(sum(lens.values()), 1e-3), 0.0
        self.prog_span = (0.0, 0.04)
        try:
            for n, (uid, xs) in enumerate(snds.items(), 1):
                self.stage = f"Подготовка звука {n} из {len(snds)}"
                path = os.path.join(workdir, f"snd{n:03d}.raw")
                self._audio_proxy(xs[0], path, done / total, (done + lens[uid]) / total, lens[uid], workdir)
                for x in xs:
                    x.proxy = path
                done += lens[uid]
        finally:
            self.prog_span = (0.0, 1.0)

    def _audio_proxy(self, x, path, p0, p1, span, workdir):
        """Звук клипа x от его начала до конца (секунды таймлайна) -> path (s16le, 48 кГц, стерео), ровно
        span секунд. atempo получает ATEMPO_EXTRA секунд файла сверх клипа (настоящий звук за краем клипа,
        иначе тишину): последние доли секунды он не выдаёт, и без запаса конец клипа звучал бы тишиной."""
        m, R = x.m, AUDIO_RATE
        n_out = int(round(span * R))
        tempo = atempo_chain(x.speed) + f"atrim=end_sample={n_out}"

        def cmd(lo, hi, tail, out):
            pre = min(lo, 0.1)  # после -ss декодер разогревается: читаем чуть раньше и отрезаем
            ss, skip = seek_plan(m, lo - pre, exact=True)
            head = skip + pre
            # apad: файл с готовым звуком всегда полной длины, даже если звук в файле кончается раньше
            g = (f"[0:{m['aindex']}]aresample=48000:first_pts=0:min_comp=0.00001,atrim=start={head:.6f},"
                 f"asetpts=PTS-STARTPTS,aformat=sample_fmts=s16:sample_rates=48000:channel_layouts=stereo,"
                 f"apad,{tail}[a]")
            return self._base() + ["-ss", ss, "-t", f"{head + hi - lo + 0.2:.6f}", "-i", m["path"],
                                   "-filter_complex", g, "-map", "[a]", "-f", "s16le", out]

        if not x.rev:
            ext = x.cout - x.cin + ATEMPO_EXTRA
            self._ffmpeg(cmd(x.cin, x.cin + ext, f"atrim=duration={ext:.6f},{tempo}", path), p0, p1, span, cwd=workdir)
            return
        # «Назад»: куски по AUDIO_REV_CHUNK секунд с конца к началу (areverse держит в памяти весь кусок),
        # у каждого ровно его число сэмплов, последний — запас для atempo из файла перед началом клипа;
        # затем один проход atempo по их склейке
        names, top, bottom = [], int(round(x.cout * R)), int(round(x.cin * R))
        floor = int(round(max(0.0, x.cin - ATEMPO_EXTRA) * R))
        try:
            while top > floor:
                lo = max(bottom if top > bottom else floor, top - int(AUDIO_REV_CHUNK * R))
                name = f"r{len(names):03d}.raw"
                names.append(name)
                self._ffmpeg(cmd(lo / R, top / R, f"atrim=end_sample={top - lo},areverse", name), p0, p0,
                             (top - lo) / R, cwd=workdir)
                top = lo
            self._ffmpeg(self._base() + ["-f", "s16le", "-ar", "48000", "-ac", "2", "-i", "concat:" + "|".join(names),
                                         "-af", f"apad=pad_dur={ATEMPO_EXTRA},{tempo}", "-f", "s16le", path],
                         p0, p1, span, cwd=workdir)
        finally:
            for name in names:
                try:
                    os.remove(os.path.join(workdir, name))
                except OSError:
                    pass

    def _reencode(self, workdir, out=None, intermediate=False):
        out = out or self.tmp_out
        crf, preset, abr = QUALITY.get(self.quality, QUALITY["standard"])
        if intermediate:  # промежуточный файл перед сжатием под размер: почти без потерь, звук без сжатия
            crf, preset = 14, "veryfast"
        venc = ["-c:v", "libx264", "-preset", preset, "-crf", str(crf), "-pix_fmt", "yuv420p", "-profile:v", "high"]
        aenc = ["-c:a", "flac"] if intermediate else ["-c:a", "aac", "-b:a", abr]
        fmt = ["-f", "matroska"] if intermediate else self._mov_flags()
        plan = self._frame_plan()
        F = self._fps_frac()
        # Клип, который идёт через несколько кусков, продолжается ровно с того места, где кончился
        # предыдущий кусок: время считается по целым кадрам, уже записанным до этого куска.
        first = {}
        # В файле клип занимает целое число кадров: затухание кончается на последнем из них
        span = {}
        for rg, (nf, _) in zip(self.regions, plan):
            for uid in {x.uid for x in rg.visual + rg.sounds}:
                span[uid] = span.get(uid, 0) + nf
        for rg in self.regions:
            for x in rg.visual + rg.sounds:
                if x.fade:
                    x.fade = x.fade[:2] + (float(span[x.uid] / F),)

        def source(q0):  # -> секунды таймлайна от начала клипа до начала куска
            return lambda x: max(0.0, q0 - first.setdefault(x.uid, q0))

        if len(self.regions) == 1:
            self.stage = "Кодирование"
            nframes, sdur = plan[0]
            self._ffmpeg(self._region_cmd(self.regions[0], source(0.0), nframes, sdur, venc, aenc, fmt, out),
                         0.0, 1.0, sdur, cwd=workdir)
            return
        # Каждый кусок кодируется отдельно (память не растёт с числом клипов), звук пока
        # без сжатия; затем куски склеиваются без перекодирования видео, а звук сжимается
        # один раз — так на стыках нет щелчков и рассинхрона.
        items, done, frames_before = [], 0.0, 0
        total = sum(sd for _, sd in plan)
        # Если есть кусок короче 3 кадров, все куски кодируются без B-кадров: иначе при склейке время
        # кадров на стыке сминается и часть программ (и сам ffmpeg) теряет или повторяет кадры.
        part_venc = venc + (["-bf", "0"] if any(fr < 3 for fr, _ in plan) else [])
        n = len(self.regions)
        for i, (rg, (nframes, sdur)) in enumerate(zip(self.regions, plan)):
            part = os.path.join(workdir, f"part{i:04d}.mov")
            self.stage = f"Фрагмент {i + 1} из {n}"
            cmd = self._region_cmd(rg, source(float(frames_before / F)), nframes, sdur, part_venc,
                                   ["-c:a", "pcm_s16le"], ["-f", "mov"], part)
            self._ffmpeg(cmd, 0.96 * done / total, 0.96 * (done + sdur) / total, sdur, cwd=workdir)
            items.append((part, sdur))
            done += sdur
            frames_before += nframes
        listfile = os.path.join(workdir, "list.ffconcat")
        self._write_list(listfile, items)
        self.stage = "Склейка"
        self._ffmpeg(self._base() + ["-f", "concat", "-safe", "0", "-i", listfile, "-map", "0:v:0", "-map", "0:a:0",
                                     "-c:v", "copy"] + aenc + fmt + [out], 0.96, 1.0, total)
        if intermediate:  # куски больше не нужны — освобождаем место на диске до двух проходов сжатия
            for file, _ in items:
                try:
                    os.remove(file)
                except OSError:
                    pass

    def _target(self, workdir):
        """Сжатие под размер (для Discord): точный монтаж во временный файл, затем два прохода x264."""
        t = self.target
        mid = os.path.join(workdir, "mid.mkv")
        self.prog_span = (0.0, 0.30)
        self._reencode(workdir, mid, intermediate=True)
        dur = sum(sd for _, sd in self._frame_plan())
        vk = int(t["vk"])
        # журнал проходов — относительный путь внутри workdir: libx264 может не открыть путь с кириллицей
        enc = ["-i", mid, "-map", "0:v:0", "-c:v", "libx264", "-preset", "medium", "-pix_fmt", "yuv420p",
               "-profile:v", "high", "-passlogfile", "lc2pass"]
        self.stage = "Сжатие: анализ"
        self.prog_span = (0.30, 0.55)
        self._ffmpeg(self._base() + enc + ["-b:v", f"{vk}k", "-pass", "1", "-an", "-f", "null", "-"],
                     0.0, 1.0, dur, cwd=workdir)
        limit_mb = f"{t['bytes'] / 1e6:.0f}"
        for attempt in range(3):
            self.stage = "Сжатие" if attempt == 0 else f"Сжатие: уменьшаем, чтобы уложиться в {limit_mb} МБ"
            self.prog_span = (0.55, 0.92) if attempt == 0 else (0.92, 0.99)
            mono = ["-ac", "1"] if t.get("mono") else []
            self._ffmpeg(self._base() + enc + ["-map", "0:a:0", "-b:v", f"{vk}k", "-pass", "2", "-c:a", "aac",
                                               "-b:a", f"{t['ak']}k"] + mono + self._mov_flags() + [self.tmp_out],
                         0.0, 1.0, dur, cwd=workdir)
            size = os.path.getsize(self.tmp_out)
            log.info("export: сжатие %d кбит/с -> %.2f МБ (лимит %.2f МБ)", vk, size / 1e6, t["bytes"] / 1e6)
            if size <= t["bytes"] * 0.985:
                return
            new_vk = int(vk * t["bytes"] * 0.95 / size)
            if t.get("force"):  # «всё равно сжать»: уменьшаем до нижнего предела, дальше — какой получится
                new_vk = max(new_vk, FORCE_MIN_VIDEO_KBPS)
                if new_vk >= vk:
                    return
            elif new_vk < MIN_VIDEO_KBPS // 2:
                break
            vk = new_vk
        if t.get("force"):
            return
        raise RuntimeError(f"Не получилось уложиться в {limit_mb} МБ — попробуйте укоротить видео.")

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
        log.info("export: %d фрагм., %.2f с, %s %sx%s@%s %s%s -> %s", len(self.durs), self.total, self.mode,
                 self.w, self.h, self.fps, self.quality, f" сжатие {self.target}" if self.target else "", self.out)
        try:
            if self.mode == "copy":
                self._copy(workdir)
            else:
                self._prepare_audio(workdir)
                if self.target:
                    self._target(workdir)
                else:
                    self._reencode(workdir)
            self._check_output()
            if self.cancelled:
                raise ExportCancelled()
            try:
                os.replace(self.tmp_out, self.out)
            except OSError as e:
                raise RuntimeError(f"Не удалось записать «{os.path.basename(self.out)}» — возможно, файл открыт "
                                   f"в другой программе.\n{e}") from e
            try:
                self.out_bytes = os.path.getsize(self.out)
            except OSError:
                self.out_bytes = 0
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
                   tip="Добавить видео, звук или картинки (Ctrl+I)").pack(side="right")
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
            c.create_text(W / 2, H * 0.32 + px(40), text="Перетащите видео, звук или картинки в окно\n"
                                                         "или нажмите «Импорт»",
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
                glyph, fnt = icon_spec("picture" if m.get("image") else "music" if not m["hasVideo"] else "video")
                c.create_text(tx + self.TW / 2, ty + self.TH / 2, text=glyph, font=fnt, fill=C["faint"])
            if not m.get("image"):  # у картинки длительности нет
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
            elif m.get("image"):
                sub = f"картинка · {m['width']}×{m['height']}"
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
            self.app.add_media(mid)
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
            self.app.timeline.drag_hover(ev.x_root, ev.y_root, d["id"])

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
            self.app.add_media(mid)

    def _context(self, ev):
        mid = self._row(ev)
        if not mid:
            return
        self.selected = mid
        self.render()
        m = self.app.media[mid]

        def build(menu):
            menu.add_command(label="Добавить на таймлайн", command=lambda: self.app.add_media(mid))
            if m["hasVideo"] and not m.get("image"):  # картинка и так ложится поверх видео
                menu.add_command(label="Наложить поверх видео", command=lambda: self.app.add_media(mid, "over"))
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
        # тело панели прокручивается, когда не помещается по высоте; полоса прокрутки — только тогда
        self.canvas = tk.Canvas(self.frame, bg=C["panel"], highlightthickness=0, bd=0, yscrollincrement=px(22))
        self.sb = ttk.Scrollbar(self.frame, orient="vertical", command=self.canvas.yview,
                                style="Dark.Vertical.TScrollbar")
        self.canvas.configure(yscrollcommand=self.sb.set)
        self.canvas.pack(side="left", fill="both", expand=True)
        self.inner = tk.Frame(self.canvas, bg=C["panel"])
        self._win = self.canvas.create_window(0, 0, window=self.inner, anchor="nw")
        self.body = tk.Frame(self.inner, bg=C["panel"])
        self.body.pack(fill="x", padx=px(16), pady=px(12))
        self._sb_on = False
        self.canvas.bind("<Configure>", self._on_resize)
        self.inner.bind("<Configure>", lambda e: self._update_scroll())
        for w in (self.canvas, self.inner, self.body):
            w.bind("<MouseWheel>", self._wheel)
        self._snap = None
        self._building = False
        self._sig = None
        self._shown = None         # выделение, для которого собрана панель
        self._before_clear = None  # поле текста: применить набранное, пока виджет ещё существует
        self._text_box = None
        # Переменные шрифта и обводки живут вместе с панелью. Переменная пересобранной панели освобождалась
        # сборщиком мусора в любом потоке, а её __del__ обращается к Tcl («main thread is not in main loop»).
        self._font_var = tk.StringVar(self.frame)
        self._outline_var = tk.BooleanVar(self.frame)
        self._rev_var = tk.BooleanVar(self.frame)
        self.pressed = False  # кнопка мыши зажата на ползунке
        self._anim = None     # «Движение» показанного клипа: виджеты, которые следуют за курсором (on_playhead)
        self._applying = False  # ползунок как раз применяет новое значение

    def _on_resize(self, e):
        self.canvas.itemconfigure(self._win, width=e.width)
        self._update_scroll()

    def _update_scroll(self):
        c = self.canvas
        h, ch = self.inner.winfo_reqheight(), c.winfo_height()
        c.configure(scrollregion=(0, 0, c.winfo_width(), max(h, ch)))
        need = h > ch + 1
        if need != self._sb_on:
            self._sb_on = need
            if need:
                self.sb.pack(side="right", fill="y", before=c)
            else:
                self.sb.pack_forget()
                c.yview_moveto(0)

    def _wheel(self, ev):
        if not self._sb_on:
            return None
        self.canvas.yview_scroll(int(-ev.delta / 40), "units")
        return "break"

    def _bind_wheel(self, w):
        for ch in w.winfo_children():
            ch.bind("<MouseWheel>", self._wheel, add="+")
            self._bind_wheel(ch)

    def flush_pending(self):
        """Незавершённое изменение (ползунок, набранный текст) — отдельным шагом в истории."""
        if self._before_clear:
            self._before_clear()  # текст, который ещё ждёт задержки, попадает в модель сейчас
        if self._snap is not None:
            snap, self._snap = self._snap, None
            self.app.push_undo(snap)
            self.app.schedule_autosave()  # после набора текста и щелчка по другому клипу правок может не быть

    def drop_pending(self):
        self._snap = None
        self.pressed = False

    def focus_text(self):
        """Фокус в поле текста выбранного текстового клипа, весь текст выделен."""
        box = self._text_box
        if box is None:
            return
        self.canvas.yview_moveto(0)  # поле — в самом верху панели
        try:
            box.focus_set()
            box.tag_add("sel", "1.0", "end-1c")
            box.mark_set("insert", "end-1c")
            box.see("insert")
        except tk.TclError:
            pass

    def _clear(self):
        f, self._before_clear = self._before_clear, None
        if f:
            f()
        self._text_box = None
        self._anim = None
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
        sel = self.app.selected()
        if sel:
            return ("sel", json.dumps(sel, sort_keys=True))
        return ("project", self.app.ratio, round(self.app.total(), 2), len(self.app.clips), len(self.app.items))

    def _resync(self):
        """После живой правки из самой панели: она по-прежнему показывает то, что в модели.
        Если выделение уже другое (правку применили перед пересборкой), панель должна пересобраться."""
        if frozenset(self.app.selection) == self._shown:
            self._sig = self._signature()

    def refresh(self, force=False):
        # Панель пересобирается только когда показанные данные изменились: так ползунок
        # не уничтожается посреди собственного события, а поле текста не теряет фокус.
        if self._before_clear:
            self._before_clear()  # набранный текст — в модель раньше, чем панель сравнит данные
        sig = self._signature()
        if not force and sig == self._sig and self.body.winfo_children():
            return
        self.flush_pending()
        self.pressed = False
        self._sig = sig
        shown = frozenset(self.app.selection)  # то же выделение — панель остаётся прокрученной, где была
        top = self.canvas.canvasy(0) if shown == self._shown else 0.0
        self._shown = shown
        self._clear()
        clips = [c for c in self.app.clips if c["uid"] in self.app.selection]
        items = [i for i in self.app.items if i["uid"] in self.app.selection]
        if len(clips) == 1 and not items:
            self._clip_view(clips)
        elif len(items) == 1 and not clips:
            kind = items[0]["kind"]
            if kind == "text":
                self._text_view(items[0])
            elif kind == "audio":
                self._audio_view(items[0])
            else:
                self._overlay_view(items[0])
        elif clips and not items:
            self._multi_view(clips)
        elif items:
            self._mixed_view(len(clips) + len(items))
        else:
            self._project_view()
        self._bind_wheel(self.body)
        self.canvas.yview_moveto(0.0)
        if top > 0:  # высота новой панели известна только после раскладки
            self.canvas.update_idletasks()
            self._update_scroll()
            self.canvas.yview_moveto(top / max(1, self.inner.winfo_reqheight()))

    def _slider(self, label, lo, hi, value, on_set, fmt=lambda v: f"{v}%", visual=False, rebuild=False, mixed=False):
        """Ползунок с подписью. on_set(v) меняет выбранное (найденное заново по uid) и возвращает False,
        если менять нечего или нельзя (ползунок тогда возвращается). Одно перетаскивание — один шаг
        в истории. visual — меняется кадр (воспроизведение при этом ставится на паузу); rebuild — после
        перетаскивания панель пересобирается (меняются и другие строки). mixed — у выбранных клипов значения
        разные: ползунок ничего не показывает, пока его не тронут. -> {"scale", "show", "enable"}."""
        self._section(label)
        row = tk.Frame(self.body, bg=C["panel"])
        row.pack(fill="x")
        val_lbl = tk.Label(row, text="разное" if mixed else fmt(value), font=F["small"], bg=C["panel"], fg=C["dim"],
                           width=6 if mixed else 5, anchor="e")
        val_lbl.pack(side="right")
        scale = dark_scale(row, from_=lo, to=hi, resolution=1, length=px(170))
        self._building = True
        scale.set(value)
        self._building = False
        state = {"value": None if mixed else value}  # значение, которое сейчас показывает ползунок

        def show(v):  # показать значение, ничего не меняя (отложенный command ползунка увидит, что менять нечего)
            state["value"] = v
            self._building = True
            try:
                scale.set(v)
            except tk.TclError:
                pass
            finally:
                self._building = False
            val_lbl.configure(text=fmt(v))

        def enable(on):
            scale.configure(state="normal" if on else "disabled")

        def apply(v):
            if v == state["value"]:
                return
            # пока правка применяется, on_playhead (его вызывают пауза и смена скорости) не трогает значения
            # ползунков: иначе отложенный command ползунка вернул бы старое значение
            self._applying = True
            try:
                if visual:  # курсор стоит на месте всё перетаскивание: кадр и правка относятся к одному моменту
                    self.app.pause()
                snap = self._snap if self._snap is not None else self.app.begin_transient()
                if not on_set(v):
                    if state["value"] is not None:
                        show(state["value"])
                    return
                self._snap = snap
                state["value"] = v
            finally:
                self._applying = False
            val_lbl.configure(text=fmt(v))
            self._resync()
            self.app.timeline.redraw()
            if visual:
                self.app.show_still()
                self.app._draw_pv_selection()
                self.on_playhead()  # ◆ «Обновить…» и число кадров, если правка создала ключевой кадр

        def live(v):
            v = int(round(float(v)))
            if not self._building and not (state["value"] is None and v == value):  # это ещё не правка, а показ панели
                apply(v)

        def press(_e=None):
            self.pressed = True

        def commit(_e=None):
            self.pressed = False
            if state["value"] is None and _e is not None and _e.keysym not in ("Left", "Right", "Up", "Down", "Home", "End",
                                                                              "Prior", "Next", "??"):
                return  # «разное», а через ползунок просто прошли клавишей Tab
            # Tk вызывает command ползунка с задержкой, поэтому значение берём прямо из него;
            # простой щелчок или Tab без изменения значения ничего не меняют
            try:
                v = int(round(float(scale.get())))
            except tk.TclError:
                return
            if v != state["value"]:
                apply(v)
            if self._snap is not None:
                snap, self._snap = self._snap, None
                if rebuild:
                    self._sig = None
                self.app.root.after_idle(lambda: self.app.commit_transient(snap))

        scale.configure(command=live)
        for b in (1, 2, 3):  # в Windows ползунок двигается и средней, и правой кнопкой
            scale.bind(f"<ButtonPress-{b}>", press, add="+")
            scale.bind(f"<ButtonRelease-{b}>", commit, add="+")
        scale.bind("<KeyRelease>", commit)
        scale.pack(side="left", fill="x", expand=True)
        return {"scale": scale, "show": show, "enable": enable}

    def _speed_controls(self, obj, has_video):
        """«Скорость» и «Назад» для клипа главной дорожки, видео поверх или звука."""
        uid = obj["uid"]
        cur_s = speed_of(obj)
        idx = min(range(len(SPEEDS)), key=lambda i: abs(SPEEDS[i] - cur_s))

        def set_speed(i):
            cur = self.app.find(uid)
            return cur is not None and self.app.set_speed(cur, SPEEDS[i])

        self._slider("Скорость", 0, len(SPEEDS) - 1, idx, set_speed, fmt=lambda i: speed_label(SPEEDS[i]),
                     visual=True, rebuild=True)
        rev = self._rev_var
        rev.set(is_rev(obj))

        def toggle():
            cur = self.app.find(uid)
            if cur is None or is_rev(cur) == bool(rev.get()):
                return
            self.app.checkpoint()
            cur["rev"] = bool(rev.get())
            self.app.after_edit()

        tk.Checkbutton(self.body, text="Назад", variable=rev, font=F["ui"], bg=C["panel"], fg=C["text"],
                       selectcolor=C["panel3"], activebackground=C["panel"], activeforeground=C["text"],
                       highlightthickness=0, bd=0, cursor="hand2", command=toggle).pack(anchor="w", pady=(px(10), 0))
        tk.Label(self.body, text="Видео и звук задом наперёд" if has_video else "Звук задом наперёд",
                 font=F["tiny"], bg=C["panel"], fg=C["faint"]).pack(anchor="w")

    def _transition_button(self, uids):
        """Кнопка с названием перехода: открывает список."""
        kinds = {(c.get("tr") or {}).get("kind") for c in self.app._tr_clips(uids)}
        name = "Разные переходы" if len(kinds) > 1 else TRANSITIONS.get(next(iter(kinds), None), "Без перехода")

        def pick():  # меню живёт на канве панели: сама кнопка пропадёт, когда панель пересоберётся
            popup_menu(self.canvas, lambda menu: self.app.transition_menu(menu, uids), btn.winfo_rootx(),
                       btn.winfo_rooty() + btn.winfo_height())
        btn = FlatButton(self.body, f"{name}  ▾", command=pick)
        btn.pack(fill="x", pady=px(2))

    def _transition_controls(self, c):
        """Переход в начале клипа главной дорожки."""
        uid = c["uid"]
        self._section("Переход")
        self._transition_button({uid})
        tk.Label(self.body, text="В начале этого клипа. Предыдущий замирает на последнем кадре, звук не меняется",
                 font=F["tiny"], bg=C["panel"], fg=C["faint"], wraplength=px(225), justify="left").pack(anchor="w")
        if not c.get("tr"):
            return

        def set_dur(v):
            cur = self.app.find(uid)
            if cur is None or not cur.get("tr"):
                return False
            cur["tr"]["dur"] = v / 10
            return True

        self._slider("Длительность перехода", int(TR_MIN * 10), int(TR_MAX * 10), int(round(c["tr"]["dur"] * 10)),
                     set_dur, fmt=lambda v: f"{v / 10:.1f} с".replace(".", ","), visual=True)
        FlatButton(self.body, "Показать переход", icon="play",
                   command=lambda: self.app.show_transition(uid)).pack(fill="x", pady=(px(8), px(2)))
        FlatButton(self.body, "Применить ко всем клипам", icon="copy",
                   command=lambda: self.app.spread_transition(uid)).pack(fill="x", pady=px(2))

    def _volume_controls(self, objs):
        uids = [o["uid"] for o in objs]

        def set_volume(v):
            cur = [o for o in map(self.app.find, uids) if o is not None]
            for o in cur:
                o["volume"] = v / 100.0
            return bool(cur)

        self._slider("Громкость", 0, 200, int(round(objs[0]["volume"] * 100)), set_volume)
        muted = all(o["muted"] for o in objs)
        FlatButton(self.body, "Включить звук" if muted else "Выключить звук", icon="volume" if muted else "mute",
                   command=self.app.toggle_mute, tip="M").pack(fill="x", pady=(px(8), 0))

    def _fade_controls(self, objs, visual, note):
        """«Появление» и «Затухание» клипов objs; note — что именно при этом происходит."""
        uids = [o["uid"] for o in objs]

        def setter(key):
            def set_fade(v):
                cur = [o for o in map(self.app.find, uids) if o is not None]
                for o in cur:
                    if v:
                        o[key] = v / 10
                    else:
                        o.pop(key, None)
                return bool(cur)
            return set_fade

        for key, name in (("fin", "Появление"), ("fout", "Затухание")):
            self._slider(name, 0, int(FADE_MAX * 10), int(round(objs[0].get(key, 0.0) * 10)), setter(key), visual=visual,
                         fmt=lambda v: f"{v / 10:.1f} с".replace(".", ",") if v else "нет",
                         mixed=len({o.get(key, 0.0) for o in objs}) > 1)
        tk.Label(self.body, text=note, font=F["tiny"], bg=C["panel"], fg=C["faint"], wraplength=px(225),
                 justify="left").pack(anchor="w")

    def _size_now(self, it):
        """«Размер» клипа в момент под курсором (с ключевыми кадрами — по ним), %."""
        key = ANIM_KEYS[it["kind"]][2]
        return int(round(kf_at(it, self.app._pv_t() - it["start"])[key] * 100))

    def _set_size(self, cur, v):
        """Новый размер (доля): с ключевыми кадрами — в кадр под курсором (если его нет, он появляется)."""
        key = ANIM_KEYS[cur["kind"]][2]
        if not cur.get("kf"):
            cur[key] = v
            return True
        u = self.app._pv_t() - cur["start"]
        if not kf_on(cur, u):
            return False
        kf_set(cur, u, **{key: v})
        return True

    def _motion_controls(self, it, size, full=None):
        """«Движение»: ◆ запоминает положение и размер клипа в этот момент, ✕ убирает такой кадр.
        size — ползунок «Размер», full — кнопка «Во весь кадр»: их состояние тоже следует за курсором."""
        self._section("Движение")
        row = tk.Frame(self.body, bg=C["panel"])
        row.pack(fill="x")
        rm = FlatButton(row, "✕", kind="danger", tip="Убрать этот ключевой кадр", command=self.app.remove_keyframe,
                        padx=7)
        rm.pack(side="right", padx=(px(4), 0))
        add = FlatButton(row, "◆  Ключевой кадр", command=self.app.add_keyframe,
                         tip="Запомнить положение и размер в этот момент (K)", padx=6)
        add.pack(side="left", fill="x", expand=True)
        cap = tk.Label(self.body, text="", font=F["tiny"], bg=C["panel"], fg=C["faint"], wraplength=px(210),
                       justify="left")
        cap.pack(anchor="w", pady=(px(4), 0))
        self._anim = {"uid": it["uid"], "add": add, "rm": rm, "cap": cap, "size": size, "full": full, "state": None}
        self.on_playhead()

    def on_playhead(self):
        """Курсор сдвинулся (и при воспроизведении): ◆ / ✕, подпись и «Размер» — для этого момента.
        Виджеты меняются, только когда что-то из этого стало другим."""
        an = self._anim
        if an is None:
            return
        it = self.app.find(an["uid"])
        if it is None or it.get("kind") not in ANIM_KEYS:
            return
        u = self.app._pv_t() - it["start"]
        kf = it.get("kf") or []
        inside = kf_on(it, u)
        i = kf_find(it, u) if inside and kf else None
        # во время воспроизведения и пока ползунок тянут или он применяет значение, значение «Размера» не трогаем
        val = None if self.app.player.playing or self.pressed or self._applying else self._size_now(it)
        st = (inside, i, kf_inside(it), bool(kf), val)
        if st == an["state"]:
            return
        an["state"] = st
        n = st[2]
        try:
            an["add"].set_text("◆  Обновить ключевой кадр" if i is not None else "◆  Ключевой кадр")
            an["add"].set_enabled(inside)
            an["rm"].set_enabled(i is not None)
            resize = inside or not kf  # с ключевыми кадрами размер меняется только в момент на клипе
            an["size"]["enable"](resize)
            if an["full"] is not None:
                an["full"].set_enabled(resize)
            if val is not None:
                an["size"]["show"](val)
            an["cap"].configure(text="Поставьте курсор на этот клип" if not inside else
                                "Нажмите ◆, перейдите к другому моменту и сдвиньте клип — он поедет" if not kf else
                                f"Ключевых кадров: {n}" if n else "Клип движется: ключевые кадры за его краями")
        except tk.TclError:  # панель уже пересобрана
            self._anim = None

    def _file_label(self, m):
        tk.Label(self.body, text=m.get("name", "?"), font=F["small"], bg=C["panel"], fg=C["dim"],
                 wraplength=px(210), justify="left").pack(anchor="w", pady=(px(2), px(4)))

    def _item_times(self, it):
        tk.Frame(self.body, bg=C["panel"], height=px(10)).pack()
        self._kv("Начало", fmt_time(it["start"]))
        self._kv("Длительность", fmt_time(ilen(it)))

    def _actions(self, join=False):
        self._section("Действия")
        if join:
            FlatButton(self.body, "Склеить", icon="join", command=self.app.join, tip="J").pack(fill="x", pady=px(2))
        FlatButton(self.body, "Дублировать", icon="copy", command=self.app.duplicate,
                   tip="Ctrl+D").pack(fill="x", pady=px(2))
        FlatButton(self.body, "Удалить", icon="delete", command=self.app.delete_selected, kind="danger",
                   tip="Delete").pack(fill="x", pady=px(2))

    def _text_view(self, it):
        uid = it["uid"]
        self._title("Текст")
        box = tk.Text(self.body, width=1, height=3, wrap="none", undo=True, bg=C["panel2"], fg=C["text"],
                      insertbackground=C["text"], relief="flat", font=F["ui"], highlightthickness=1,
                      highlightbackground=C["panel2"], highlightcolor=C["accent"], padx=px(4), pady=px(2))
        box.insert("1.0", it["text"])
        box.edit_reset()  # Ctrl+Z в поле не стирает исходный текст
        box.pack(fill="x", pady=(px(8), 0))
        tk.Label(self.body, text="Enter — новая строка", font=F["tiny"], bg=C["panel"],
                 fg=C["faint"]).pack(anchor="w")
        st = {"job": None, "last": box.get("1.0", "end-1c")}  # last — текст, который уже в модели

        def apply():
            try:
                text = box.get("1.0", "end-1c")[:TEXT_MAX]
            except tk.TclError:  # поле уже уничтожено
                return
            if text == st["last"]:
                return
            cur = self.app.find(uid)
            if cur is None:
                return
            if self._snap is None:
                self._snap = self.app.begin_transient()
            cur["text"] = text
            st["last"] = text
            self._resync()
            self.app.timeline.redraw()
            self.app.show_still()

        def cancel():
            if st["job"] is not None:
                try:
                    box.after_cancel(st["job"])
                except tk.TclError:
                    pass
                st["job"] = None

        def flush():
            cancel()
            apply()

        def fire():
            st["job"] = None
            apply()

        def key(_e=None):
            cancel()
            st["job"] = box.after(250, fire)

        def focus_out(_e=None):
            flush()
            if self._snap is not None:  # весь набор текста — один шаг в истории
                # сразу, а не после простоя: шаг щелчка, который увёл фокус, должен лечь в историю позже
                snap, self._snap = self._snap, None
                self.app.push_undo(snap)
                self.app.schedule_autosave()

        box.bind("<KeyRelease>", key)
        box.bind("<FocusOut>", focus_out)
        self._before_clear = flush
        self._text_box = box

        def set_prop(k, v):  # шрифт, цвет, обводка: каждое изменение — шаг в истории
            cur = self.app.find(uid)
            if cur is None or cur.get(k) == v:
                return
            self.app.checkpoint()
            cur[k] = v
            self.app.after_edit()

        self._section("Шрифт")
        font_var = self._font_var
        font_var.set(it["font"])
        seg = Segmented(self.body, [(k, v[0]) for k, v in FONTS.items()], font_var,
                        command=lambda: set_prop("font", font_var.get()))
        seg.pack(anchor="w")

        def set_size(v):
            cur = self.app.find(uid)
            return cur is not None and self._set_size(cur, v / 100.0)

        size = self._slider("Размер", 2, 40, self._size_now(it), set_size, visual=True)

        self._section("Цвет")
        row = tk.Frame(self.body, bg=C["panel"])
        row.pack(anchor="w")
        for col in TEXT_COLORS:
            sw = tk.Frame(row, width=px(22), height=px(22), bg=col, cursor="hand2", highlightthickness=2,
                          highlightbackground=C["accent"] if col == it["color"].lower() else C["panel3"])
            sw.pack(side="left")
            sw.bind("<Button-1>", lambda e, v=col: set_prop("color", v))

        outline = self._outline_var
        outline.set(bool(it["outline"]))
        cb = tk.Checkbutton(self.body, text="Обводка", variable=outline, font=F["ui"], bg=C["panel"], fg=C["text"],
                            selectcolor=C["panel3"], activebackground=C["panel"], activeforeground=C["text"],
                            highlightthickness=0, bd=0, cursor="hand2",
                            command=lambda: set_prop("outline", bool(outline.get())))
        cb.pack(anchor="w", pady=(px(12), 0))
        self._motion_controls(it, size)
        self._fade_controls([it], True, "Текст плавно проступает и исчезает")
        self._item_times(it)
        self._actions()

    def _overlay_view(self, it):
        uid = it["uid"]
        m = self.app.media.get(it.get("mid"), {})
        self._title("Картинка" if it["kind"] == "image" else "Видео поверх")
        self._file_label(m)

        def set_w(v):
            cur = self.app.find(uid)
            return cur is not None and self._set_size(cur, v / 100.0)

        size = self._slider("Размер", 5, 200, self._size_now(it), set_w, visual=True)

        def full():
            cur = self.app.find(uid)
            mm = self.app.media.get(cur.get("mid")) if cur else None
            if not mm:
                return
            w = self.app.fit_w(mm)
            if cur.get("kf"):  # движется: во весь кадр — в этот момент (ключевой кадр под курсором)
                self.app.pause()
                u = self.app._pv_t() - cur["start"]
                if not kf_on(cur, u):
                    return
                self.flush_pending()
                snap = self.app.begin_transient()
                kf_set(cur, u, w=w, x=0.5, y=0.5)
                self.app.push_undo(snap)
                self.app.after_edit()
                return
            if abs(cur["w"] - w) < 1e-9 and cur["x"] == 0.5 and cur["y"] == 0.5:
                return
            self.app.checkpoint()
            cur.update(w=w, x=0.5, y=0.5)
            self.app.after_edit()

        full_btn = FlatButton(self.body, "Во весь кадр", icon="fit", command=full)
        full_btn.pack(fill="x", pady=(px(8), 0))
        tk.Label(self.body, text="Перетащите на просмотре, чтобы сдвинуть", font=F["tiny"], bg=C["panel"],
                 fg=C["faint"], wraplength=px(210), justify="left").pack(anchor="w", pady=(px(4), 0))
        self._motion_controls(it, size, full_btn)
        if it["kind"] == "video":
            self._speed_controls(it, True)
        snd = it["kind"] == "video" and m.get("hasAudio")
        if snd:
            self._volume_controls([it])
        self._fade_controls([it], True, "Картинка плавно проступает и исчезает" + (", звук — вместе с ней" if snd else ""))
        self._item_times(it)
        self._actions()

    def _audio_view(self, it):
        self._title("Звук")
        self._file_label(self.app.media.get(it.get("mid"), {}))
        self._speed_controls(it, False)
        self._volume_controls([it])
        self._fade_controls([it], False, "Звук плавно нарастает и затихает")
        self._item_times(it)
        self._actions()

    def _mixed_view(self, n):
        self._title(f"Выбрано: {n}")
        self._actions(join=True)

    def _clip_view(self, sel):
        c = sel[0]
        m = self.app.media.get(c["mid"], {})
        self._title("Клип")
        tk.Label(self.body, text=m.get("name", "?"), font=F["small"], bg=C["panel"], fg=C["dim"],
                 wraplength=px(225), justify="left").pack(anchor="w", pady=(px(2), px(8)))
        self._kv("Начало в файле", fmt_time(c["in"]))
        self._kv("Конец в файле", fmt_time(c["out"]))
        self._kv("Длительность", fmt_time(clen(c)))
        self._speed_controls(c, bool(m.get("hasVideo")))
        self._volume_controls(sel)
        self._fade_controls(sel, bool(m.get("hasVideo")), "Из чёрного и в чёрный, звук — вместе с картинкой"
                            if m.get("hasVideo") else "Звук плавно нарастает и затихает")
        if m.get("hasVideo"):
            self._transition_controls(c)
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
        self._kv("Общая длительность", fmt_time(sum(clen(c) for c in sel)))
        self._volume_controls(sel)
        self._fade_controls(sel, True, "У каждого из выбранных клипов: из чёрного и в чёрный, вместе со звуком")
        uids = {c["uid"] for c in sel}
        if self.app._tr_clips(uids):
            self._section("Переход")
            self._transition_button(uids)
        self._section("Действия")
        FlatButton(self.body, "Склеить", icon="join", command=self.app.join, tip="J").pack(fill="x", pady=px(2))
        FlatButton(self.body, "Дублировать", icon="copy", command=self.app.duplicate).pack(fill="x", pady=px(2))
        FlatButton(self.body, "Удалить", icon="delete", command=self.app.delete_selected,
                   kind="danger").pack(fill="x", pady=px(2))

    def _project_view(self):
        self._title("Проект")
        ratio_label = dict(RATIOS).get(self.app.ratio, self.app.ratio)
        tk.Frame(self.body, bg=C["panel"], height=px(6)).pack()
        self._kv("Формат кадра", ratio_label.split(" — ")[0])
        self._kv("Длительность", fmt_time(self.app.total()))
        self._kv("Клипов", str(len(self.app.clips) + len(self.app.items)))
        self._section("Горячие клавиши")
        keys = [
            ("Пробел", "пуск / пауза"), ("S", "разрезать"), ("J", "склеить обратно"), ("Q", "обрезать слева до курсора"),
            ("W", "обрезать справа от курсора"), ("Delete", "удалить выбранное (в медиатеке — убрать файл)"),
            ("Ctrl+D", "дублировать"),
            ("M", "звук клипа вкл/выкл"), ("T", "добавить текст"), ("K", "ключевой кадр (движение)"),
            ("← →", "на кадр (Shift — на 1 с)"),
            ("Home / End", "в начало / конец"), ("Ctrl+Z / Y", "отменить / повторить"),
            ("Ctrl+колесо", "масштаб таймлайна"),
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
        self.RULER_H = px(26)
        self.TOP = self.RULER_H + px(4)
        self.ZONE_H, self.ZONE_EMPTY_H = px(10), px(22)  # полоска «новая дорожка»; пока наложений нет — с подписью
        self.VIS_H, self.AUD_H, self.GAP = px(28), px(28), px(2)
        self.STRIP_H, self.WAVE_H = px(50), px(24)
        self.TRACK_H = self.STRIP_H + self.WAVE_H
        self.PAD, self.EDGE = px(16), px(7)
        self.frame = tk.Frame(parent, bg=C["panel"])
        bar = tk.Frame(self.frame, bg=C["panel"])
        bar.pack(fill="x", padx=px(10), pady=(px(8), px(4)))
        FlatButton(bar, "Текст", icon="text", command=app.add_text, kind="ghost", tip="Добавить текст (T)",
                   padx=8).pack(side="left", padx=(0, px(2)))
        for text, icon, tip, cmd in [
            ("Разрезать", "cut", "Разрезать клип в позиции курсора (S)", app.split),
            ("Склеить", "join", "Склеить разрезанный клип обратно (J)", app.join),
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
        self.zoomout_btn = FlatButton(bar, icon="zoomout", command=lambda: self.zoom(1 / 1.3), kind="ghost", padx=6,
                                      tip="Отдалить (−)")
        self.zoomout_btn.pack(side="right")
        self.info = tk.Label(bar, text="", bg=C["panel"], fg=C["dim"], font=F["small"])
        self.info.pack(side="right", padx=px(14))
        self.bar = bar
        bar.bind("<Configure>", lambda e: self._fit_bar())

        self._canvas_h = self.rows()[-1][2] + px(4)
        self.canvas = tk.Canvas(self.frame, bg=C["track"], height=self._canvas_h, highlightthickness=0, bd=0)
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
        self.drop_ghost = None   # (дорожка или None, начало, длина, группа) — файл тянут из медиатеки на дорожку
        self.trim_tip = None
        self.boxes = []          # (Entry или клип дорожки, строка, x0, x1, y0, y1)
        self._redraw_job = None
        self._autoscroll_job = None
        self._last_x = self._last_y = None
        self._press_x = 0
        self._autoscroll_t0, self._autoscroll_dir = 0.0, 0  # когда и в какую сторону началась автопрокрутка
        c = self.canvas
        c.bind("<Configure>", lambda e: self.on_model_change())
        c.bind("<ButtonPress-1>", self._press)
        c.bind("<B1-Motion>", self._motion)
        c.bind("<ButtonRelease-1>", self._release)
        c.bind("<Motion>", self._hover)
        c.bind("<Leave>", lambda e: c.configure(cursor=""))
        c.bind("<Button-3>", self._context)
        c.bind("<MouseWheel>", self._wheel)

    def _fit_bar(self):
        """В узком окне ползунок масштаба уступает место подписи «N клип(ов) · время»
        (масштаб остаётся на кнопках − / +, «Вписать» и Ctrl+колесе), а в самом узком прячется и подпись."""
        sc, info = self.zoom_scale, self.info
        room = self.bar.winfo_width() - px(60)  # px(60) — отступы кнопок
        room -= sum(w.winfo_reqwidth() for w in self.bar.pack_slaves() if w not in (sc, info)) + info.winfo_reqwidth()
        if room >= 0 and not info.winfo_manager():
            info.pack(side="right", padx=px(14), after=self.zoomout_btn)
        elif room < 0 and info.winfo_manager():
            info.pack_forget()
        show = room >= sc.winfo_reqwidth()
        if show and not sc.winfo_manager():
            sc.pack(side="right", padx=px(4), before=self.zoomout_btn)
        elif not show and sc.winfo_manager():
            sc.pack_forget()

    # --- координаты и масштаб
    def width(self):
        return max(self.canvas.winfo_width(), 100)

    def x_of(self, t):
        return self.PAD + t * self.pps - self.scroll_x

    def t_of(self, x):
        return (x - self.PAD + self.scroll_x) / self.pps

    def _left_drag(self):
        """Перетаскивание, если сейчас тянут левый край клипа, иначе None."""
        return self.drag if self.drag and self.drag.get("side") == "l" else None

    def content_w(self):
        d = self._left_drag()  # правый край клипа при этом стоит на месте — ширина прежняя, как при нажатии
        return 2 * self.PAD + (d["total"] if d else self.app.total()) * self.pps + self.width() * 0.3

    def _fit_pps(self):
        return clamp((self.width() - 2 * self.PAD - px(30)) / max(self.app.total(), 1.0), 0.01, MAX_PPS)

    def min_pps(self):
        return min(self._fit_pps(), 20.0)

    def _scroll_min(self):
        """Обычно 0. Пока тянут левый край клипа — место, дальше которого он не вытянется. У главной дорожки оно
        бывает и левее начала таймлайна: иначе первый клип, стоящий у края окна, влево не удлинить."""
        d = self._left_drag()
        return min(d["scroll0"], d["least"] * self.pps) if d else 0.0

    def _clamp_scroll(self):
        lo = self._scroll_min()
        self.scroll_x = clamp(self.scroll_x, lo, max(lo, 0.0, self.content_w() - self.width()))

    def rows(self):
        """Строки сверху вниз: (ключ, y0, y1) в координатах холста, y1 без промежутка. Ключи: «new_v»,
        дорожки поверх видео n..1, «main», дорожки звука −1..−m, «new_a»."""
        nv, na = self.app.track_counts()
        out, y = [], self.TOP
        for key, hh in ([("new_v", self.ZONE_EMPTY_H if nv == 0 else self.ZONE_H)]
                        + [(k, self.VIS_H) for k in range(nv, 0, -1)]
                        + [("main", self.TRACK_H)] + [(-k, self.AUD_H) for k in range(1, na + 1)]
                        + [("new_a", self.ZONE_H)]):
            out.append((key, y, y + hh))
            y += hh + self.GAP
        return out

    def row_at(self, y, rows=None):
        """Строка под y: строке принадлежит [y0, y1 + GAP); выше первой — «new_v», ниже последней — «new_a»."""
        rows = rows or self.rows()
        for key, _y0, y1 in rows:
            if y < y1 + self.GAP:
                return key
        return rows[-1][0]

    def on_model_change(self):
        h = self.rows()[-1][2] + px(4)
        if h != self._canvas_h:  # высота меняет размер предпросмотра — только когда число дорожек изменилось
            self._canvas_h = h
            self.canvas.configure(height=h)
        if self.drag and self.drag.get("side"):
            pass  # тянут край клипа: масштаб не меняется, пока мышь не отпустят
        elif self.auto_fit:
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
        if self.drag and self.drag.get("side"):
            self._sync_zoom()
            return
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
        if self.drag and self.drag.get("side"):  # тянут край клипа — он бы оторвался от мыши
            return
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
        rows = self.rows()
        rmap = {key: (ry0, ry1) for key, ry0, ry1 in rows}
        y0, y1 = rmap["main"]
        d = self.drag
        dragged = d["it"] if d and d["type"] == "item" and d["moved"] else None

        def zone(k, g):  # строка, куда ляжет клип: дорожка или полоска новой дорожки (и при отказе)
            return k if k in rmap else "new_v" if g == "v" else "new_a"

        ghost = None  # (строка, начало, конец, отказ)
        if dragged is not None:
            k = self._landing(d)
            ghost = (zone(k, group(dragged)), dragged["start"], item_end(dragged), k is None)
        elif self.drop_ghost is not None:
            k, t, n, g = self.drop_ghost
            ghost = (zone(k, g), t, t + n, k is None)
        self._draw_ruler(W)
        # фон строк: дорожки — цвета дорожки, полоски «новая дорожка» и промежутки — темнее
        c.create_rectangle(0, self.RULER_H + 1, W, H, fill=C["bg"], outline="")
        for key, ry0, ry1 in rows:
            if key not in ("new_v", "new_a"):
                c.create_rectangle(0, ry0, W, ry1, fill=C["track"], outline="")
            elif ghost and ghost[0] == key:
                c.create_rectangle(0, ry0, W, ry1, fill=C["drop"], outline="")
            elif key == "new_v" and not any(isinstance(k, int) and k > 0 for k in rmap):  # наложений ещё нет
                c.create_text(W / 2, (ry0 + ry1) / 2, fill=C["faint"], font=F["tiny"],
                              text="Перетащите сюда картинку или видео, чтобы наложить поверх")
        L = app.layout()
        if not L and not app.items:
            c.create_text(W / 2, (y0 + y1) / 2, fill=C["faint"], font=F["ui"],
                          text="Перетащите сюда видео из медиатеки или из Проводника")
        gap_idx, gap_px = self.gap if self.gap else (None, 0.0)
        main_boxes = []
        for e in L:
            off = gap_px if gap_idx is not None and e.index >= gap_idx else 0.0
            x0, x1 = self.x_of(e.start) + off, self.x_of(e.end) + off
            main_boxes.append((e, x0, x1))
            if x1 < 0 or x0 > W:
                continue
            m = app.media.get(e.clip["mid"])
            c.create_rectangle(x0, y0, x1, y1, fill=C["clip"], outline="")
            if m:
                self._draw_thumbs(e.clip, m, x0, x1, y0, W)
                self._draw_wave(e.clip, m, x0, x1, y0 + self.STRIP_H, y1, W)
        # прячем кадры, вылезшие за край клипа (в промежутках и после конца)
        prev = None
        for e, x0, x1 in main_boxes:
            if prev is not None and x0 > prev + 0.5:
                c.create_rectangle(prev, y0, x0, y1, fill=C["track"], outline="")
            prev = x1
        if prev is not None and prev < W:
            c.create_rectangle(prev, y0, W, y1, fill=C["track"], outline="")
        for e, x0, x1 in main_boxes:
            if x1 < 0 or x0 > W:
                continue
            self._draw_clip_overlay(e, x0, x1, y0, y1)
        boxes = [(e, "main", x0, x1, y0, y1) for e, x0, x1 in main_boxes]
        # клипы остальных дорожек (перетаскиваемый рисуется только призраком там, куда ляжет)
        for it in app.items:
            r = rmap.get(it["track"])
            if it is dragged or r is None:
                continue
            x0, x1 = self.x_of(it["start"]), self.x_of(item_end(it))
            if x1 < 0 or x0 > W:
                continue
            self._draw_item(it, x0, x1, r[0], r[1], W)
            boxes.append((it, it["track"], x0, x1, r[0], r[1]))
        if self.insert_at is not None:
            idx = self.insert_at
            t = L[idx].start if idx < len(L) else app.main_total()
            x = self.x_of(t)
            c.create_line(x, y0 - px(4), x, y1 + px(4), fill=C["accent"], width=px(3))
            if self.ghost_x is not None:
                gw = px(70)
                c.create_rectangle(self.ghost_x - gw / 2, y0 + px(6), self.ghost_x + gw / 2, y1 - px(6),
                                   fill=C["accent"], stipple="gray50", outline=C["accent"])
        if ghost:
            key, a, b, refused = ghost
            gy0, gy1 = rmap[key]
            gx0, gx1 = self.x_of(a), self.x_of(b)
            c.create_rectangle(gx0, gy0, gx1, gy1, fill=C["accent"], stipple="gray50",
                               outline=C["danger"] if refused else C["accent"], width=px(2))
            if key in ("new_v", "new_a") and not refused:
                c.create_text(clamp(max(gx1, 0) + px(8), px(8), W - px(100)), (gy0 + gy1) / 2, anchor="w",
                              text="Новая дорожка", fill=C["text"], font=F["tiny"])
        if self.trim_tip:
            tx, text = self.trim_tip
            tid = c.create_text(tx, self.RULER_H / 2, text=text, fill="#ffffff", font=F["small"])
            half = (c.bbox(tid)[2] - c.bbox(tid)[0]) / 2 + px(10)  # подсказка видна целиком и у самого края
            c.coords(tid, clamp(tx, half, max(half, W - half)), self.RULER_H / 2)
            bb = c.bbox(tid)
            c.create_rectangle(bb[0] - px(6), bb[1] - px(2), bb[2] + px(6), bb[3] + px(2), fill=C["accent"],
                               outline="")
            c.tag_raise(tid)
        self.boxes = boxes
        self.draw_playhead()
        cw = self.content_w()
        self.hbar.set(self.scroll_x / cw, min(1.0, (self.scroll_x + W) / cw))
        n = len(app.clips) + len(app.items)
        text = f"{n} клип(ов) · {fmt_time(app.total())}" if n else ""
        if text != self.info.cget("text"):
            self.info.configure(text=text)
            self._fit_bar()  # подпись стала длиннее или короче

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

    def _draw_thumbs(self, clip, m, x0, x1, y0, W):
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
            tc = src_at(clip, (j * tw + tw / 2) / self.pps)  # «Назад» — кадры в обратном порядке
            k = int(clamp(tc / max(m["duration"], 1e-3) * n, 0, n - 1))
            self.canvas.create_image(tx, y0 + 1, image=thumbs[k], anchor="nw")

    def _draw_wave(self, clip, m, x0, x1, wy0, wy1, W, color=None, bg="#1c1a33"):
        c = self.canvas
        c.create_rectangle(x0, wy0, x1, wy1, fill=bg, outline="")
        peaks = m.get("peaks")
        if not m["hasAudio"] or not peaks:
            return
        mid, amp = (wy0 + wy1) / 2, (wy1 - wy0) / 2 - 1
        gain = 0.0 if clip["muted"] else min(1.0, clip["volume"])
        a, b = int(max(x0, 0)), int(min(x1, W))
        if b - a < 2:
            return
        step = 2
        top, bottom = [], []
        n = len(peaks)
        for x in range(a, b + 1, step):
            lo, hi = src_span(clip, (x - x0) / self.pps, (x + step - x0) / self.pps)
            ia = int(lo * PEAKS_PER_SEC)
            ib = max(ia + 1, int(hi * PEAKS_PER_SEC))
            v = max(peaks[ia:ib]) if 0 <= ia < n else 0
            hgt = max(0.5, v / 255.0 * amp * gain)
            top += [x, mid - hgt]
            bottom += [x, mid + hgt]
        pts = top
        for i in range(len(bottom) - 2, -1, -2):
            pts += [bottom[i], bottom[i + 1]]
        c.create_polygon(pts, fill=C["wave_mute"] if clip["muted"] else color or C["wave"], outline="")

    def _draw_clip_overlay(self, e, x0, x1, y0, y1):
        c, app = self.canvas, self.app
        clip = e.clip
        sel = clip["uid"] in app.selection
        m = app.media.get(clip["mid"])
        self._draw_fades(clip, x0, x1, y0, y1)
        if sel:
            c.create_rectangle(x0 + 1, y0 + 1, x1 - 1, y1 - 1, outline=C["accent"], width=px(2))
        else:
            c.create_rectangle(x0 + 0.5, y0 + 0.5, x1 - 0.5, y1 - 0.5, outline=C["clip_line"], width=1)
        wbox = x1 - x0
        d = tr_len(clip)
        if d:  # переход: клин в начале клипа — новый кадр «въезжает» снизу
            yb, tw = y0 + self.STRIP_H, min(wbox, d * self.pps)
            c.create_polygon(x0, yb, x0 + tw, yb, x0 + tw, yb - px(16), fill=C["accent"], outline="#ffffff")
            name = ellipsize(TRANSITIONS[clip["tr"]["kind"]], F["tiny"], wbox - tw - px(10))
            if name and wbox > px(46):
                tid = c.create_text(x0 + tw + px(5), yb - px(2), text=name, anchor="sw", fill=C["text"], font=F["tiny"])
                bb = c.bbox(tid)
                c.create_rectangle(bb[0] - px(3), bb[1], bb[2] + px(3), bb[3], fill="#0e0e14", outline="")
                c.tag_raise(tid)
        if wbox > px(46):
            name = m["name"] if m else "файл не найден"
            label = ellipsize(f"{name}  {fmt_short(clen(clip))}{speed_suffix(clip)}", F["tiny"], wbox - px(22))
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
            self._draw_handles(x0, x1, y0, y1)

    def _draw_fades(self, clip, x0, x1, y0, y1):
        """Появление и затухание: затенённые углы клипа, как в звуковых редакторах."""
        for x, d in zip((x0, x1), (fades(clip)[0], -fades(clip)[1])):
            if d:
                xe = x + d * self.pps
                self.canvas.create_polygon(x, y0, xe, y0, x, y1, fill="#000000", stipple="gray50", outline="")
                self.canvas.create_line(x, y1, xe, y0, fill="#ffffff")

    def _draw_handles(self, x0, x1, y0, y1):
        hy0, hy1 = y0 + (y1 - y0) * 0.3, y1 - (y1 - y0) * 0.3
        self.canvas.create_rectangle(x0 + px(3), hy0, x0 + px(6), hy1, fill="#ffffff", outline="")
        self.canvas.create_rectangle(x1 - px(6), hy0, x1 - px(3), hy1, fill="#ffffff", outline="")

    def _draw_item(self, it, x0, x1, y0, y1, W):
        """Клип дорожки поверх видео или звука: цветная полоса с подписью (без кадров), у звука — волна."""
        c, app = self.canvas, self.app
        k, m = it["kind"], app.media.get(it.get("mid"))
        fill, line = {"text": ("txt", "txt_line"), "audio": ("aud", "aud_line")}.get(k, ("ovl", "ovl_line"))
        c.create_rectangle(x0, y0, x1, y1, fill=C[fill], outline="")
        if k == "audio" and m:
            self._draw_wave(it, m, x0, x1, y0, y1, W, color=C["wave_aud"], bg="#16263a")
        self._draw_fades(it, x0, x1, y0, y1)
        sel = it["uid"] in app.selection
        if sel:
            c.create_rectangle(x0 + 1, y0 + 1, x1 - 1, y1 - 1, outline=C["accent"], width=px(2))
        else:
            c.create_rectangle(x0 + 0.5, y0 + 0.5, x1 - 0.5, y1 - 0.5, outline=C[line], width=1)
        name = m["name"] if m else "файл не найден"
        if k == "text":
            first = next((s.strip() for s in str(it.get("text") or "").split("\n") if s.strip()), "")
            label = "T  " + (first or "(пусто)")
        elif k == "audio":
            label = f"{name}  {fmt_short(ilen(it))}{speed_suffix(it)}"
        else:
            label = f"▣  {name}  {fmt_short(ilen(it))}{speed_suffix(it)}"
        muted = k in ("video", "audio") and it.get("muted") and x1 - x0 > px(24)
        ym, tx = (y0 + y1) / 2, max(x0, 0) + px(8)
        # подпись не длиннее видимой части клипа — маска для дорожек не нужна
        label = ellipsize(label, F["tiny"], min(x1, W) - tx - px(8) - (px(22) if muted else 0))
        if label:
            tid = c.create_text(tx, ym, text=label, anchor="w", fill=C["text"], font=F["tiny"])
            if k == "audio":  # поверх волны — на тёмной подложке
                bb = c.bbox(tid)
                c.create_rectangle(bb[0] - px(3), bb[1], bb[2] + px(3), bb[3], fill="#0e0e14", outline="")
                c.tag_raise(tid)
        if muted:
            glyph, fnt = icon_spec("mute")
            c.create_text(min(x1, W) - px(9), ym, text=glyph, anchor="e", fill=C["danger"], font=fnt)
        r = px(4)
        for dx, dy, _t in self._kf_marks(it, x0, x1, y1):  # ромбики ключевых кадров внизу полосы
            if -r <= dx <= W + r:
                c.create_polygon(dx, dy - r, dx + r, dy, dx, dy + r, dx - r, dy, outline="#0e0e14", tags="kf",
                                 fill="#ffffff" if sel else C["warn_text"])
        if sel and x1 - x0 > px(18):
            self._draw_handles(x0, x1, y0, y1)

    def _kf_marks(self, it, x0, x1, y1):
        """(x, y, t) ромбиков ключевых кадров клипа на полосе x0..x1: только кадры на самом клипе; кадр
        у самого края остаётся внутри полосы. На узкой полосе ромбиков нет."""
        kf = it.get("kf") if it.get("kind") in ANIM_KEYS else None
        if not kf or x1 - x0 < px(12):
            return []
        n, dy = ilen(it), y1 - px(7)
        return [(clamp(x0 + k["t"] * self.pps, x0 + px(5), x1 - px(5)), dy, k["t"]) for k in kf
                if -KF_EPS <= k["t"] <= n + KF_EPS]

    def _kf_hit(self, it, x, y):
        """t ключевого кадра, в ромбик которого попала мышь (по обеим осям), или None."""
        box = next((b for b in self.boxes if b[0] is it), None) if isinstance(it, dict) else None
        if box is None:
            return None
        hits = [(abs(x - dx), t) for dx, dy, t in self._kf_marks(it, box[2], box[3], box[5])
                if abs(x - dx) <= px(6) and abs(y - dy) <= px(6)]
        return min(hits)[1] if hits else None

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
        """(вид, объект, строка). Вид: ruler; edge-l, edge-r, clip — главная дорожка (объект — Entry);
        iedge-l, iedge-r, item — остальные дорожки (объект — клип); empty — мимо клипов (строка известна)."""
        if y < self.RULER_H:
            return "ruler", None, None
        row = self.row_at(y)
        for obj, key, x0, x1, by0, by1 in self.boxes:
            if key == row and by0 <= y <= by1 and x0 <= x < x1:
                p = "" if key == "main" else "i"
                edge = min(self.EDGE, (x1 - x0) / 3)
                if x - x0 <= edge:
                    return p + "edge-l", obj, key
                if x1 - x <= edge:
                    return p + "edge-r", obj, key
                return ("clip" if key == "main" else "item"), obj, key
        return "empty", None, row

    def index_at(self, x):
        t = self.t_of(x)
        return sum(1 for e in self.app.layout() if (e.start + e.end) / 2 < t)

    def _hover(self, ev):
        if self.drag:
            return
        kind, obj, _row = self._hit(ev.x, ev.y)
        if kind in ("iedge-l", "iedge-r") and self._kf_hit(obj, ev.x, ev.y) is not None:
            kind = "item"  # ромбик у края клипа — щелчок по нему, а не обрезка
        self.canvas.configure(cursor="sb_h_double_arrow" if kind.endswith(("edge-l", "edge-r"))
                              else "hand2" if kind in ("clip", "item") else "")

    def _press(self, ev):
        self.canvas.focus_set()
        app = self.app
        kind, e, _row = self._hit(ev.x, ev.y)
        self._last_x, self._last_y = ev.x, ev.y
        self._press_x = ev.x
        # ромбик ключевого кадра проверяется раньше краёв: щелчок по нему ставит курсор на этот кадр
        kf_t = self._kf_hit(e, ev.x, ev.y) if kind in ("item", "iedge-l", "iedge-r") else None
        if kf_t is not None:
            kind = "item"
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
                         "fps": m.get("fps") or 30.0, "snap": app.begin_transient(),
                         "speed": speed_of(clip), "rev": is_rev(clip), "len": clen(clip)}
            d = self.drag  # least — самое раннее начало: сколько файла есть перед клипом
            d["least"] = d["start"] - max(0.0, d["dur"] - d["out"] if d["rev"] else d["in"]) / d["speed"]
            d["scroll0"], d["total"] = self.scroll_x, app.total()
        elif kind == "clip":
            self.drag = {"type": "clip", "entry": e, "x0": ev.x, "moved": False,
                         "add": bool(ev.state & 0x5)}
        elif kind == "item":  # клип свободной дорожки: тянется по времени и на другую дорожку
            self.drag = {"type": "item", "it": e, "x0": ev.x, "y0": ev.y, "start0": e["start"],
                         "target": e["track"], "moved": False, "add": bool(ev.state & 0x5), "snap": None,
                         "cands": None, "kf_t": kf_t}
        elif kind in ("iedge-l", "iedge-r"):
            app.pause()
            it = e
            m = app.media.get(it.get("mid")) or {"duration": it["out"], "fps": 30.0}
            if it["uid"] not in app.selection:
                app.select([it["uid"]])
            lo, hi = self._neighbours(it)
            self.drag = {"type": "itrim", "side": kind[-1], "it": it, "x0": ev.x, "start": it["start"],
                         "in": it["in"], "out": it["out"], "lo": lo, "hi": hi, "dur": m["duration"],
                         "fps": m.get("fps") or 30.0, "snap": app.begin_transient(),
                         "cands": self._snap_cands(it), "speed": speed_of(it), "rev": is_rev(it), "len": ilen(it),
                         "kf0": clone(it.get("kf") or []), "scroll0": self.scroll_x,
                         "total": app.total()}
            d = self.drag  # file — где клип начался бы, если взять весь файл; least — самое раннее начало
            d["file"] = d["start"] - max(0.0, d["dur"] - d["out"] if d["rev"] else d["in"]) / d["speed"]
            if it["kind"] in ("image", "text"):  # у картинки и текста in = 0, out — длина
                d["file"] = d["start"] + d["len"] - MAX_STILL
            d["least"] = max(d["lo"], 0.0, d["file"])

    def _motion(self, ev):
        self._last_x, self._last_y = ev.x, ev.y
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
        elif d["type"] == "itrim":
            self._itrim(x)
        elif d["type"] == "item":
            return self._move_item(x, d["y0"] if self._last_y is None else self._last_y)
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
        # прилипание к краям клипов и ключевым кадрам выбранных; стыки главной дорожки проверяются
        # последними и важнее
        edges = [b for i in app.items for b in (i["start"], item_end(i))]
        edges += [i["start"] + clamp(k["t"], 0.0, max(0.0, ilen(i) - 0.001)) for i in app.items
                  if i["uid"] in app.selection and i["kind"] in ANIM_KEYS
                  for k in i.get("kf") or [] if -KF_EPS <= k["t"] <= ilen(i) + KF_EPS]
        for b in edges + [b for e in app.layout() for b in (e.start, e.end)]:
            if abs(self.x_of(b) - x) <= px(6):
                t = b
        app.seek(t)

    # --- клипы свободных дорожек: перенос и обрезка без сдвига соседей
    def _snap_cands(self, it):
        """Точки прилипания: 0, курсор, края клипов главной дорожки и всех остальных клипов, кроме it."""
        app = self.app
        out = {0.0, app.playhead}
        out.update(b for e in app.layout() for b in (e.start, e.end))
        out.update(b for i in app.items if i is not it for b in (i["start"], item_end(i)))
        return sorted(out)

    def _snap_near(self, t, cands):
        """(расстояние, точка) ближайшей точки прилипания не дальше px(8) или None."""
        best = min(((abs(s - t), s) for s in cands), default=None)
        return best if best is not None and best[0] * self.pps <= px(8) else None

    def _neighbours(self, it):
        """Конец предыдущего и начало следующего клипа на той же дорожке (0 и бесконечность, если их нет)."""
        a, b = it["start"], item_end(it)
        same = [i for i in self.app.items if i is not it and i["track"] == it["track"]]
        lo = max((item_end(i) for i in same if i["start"] < a), default=0.0)
        hi = min((i["start"] for i in same if i["start"] > a), default=math.inf)
        return min(lo, a), max(hi, b)  # допуск EPS_T: сам клип всегда помещается

    def _landing(self, d):
        """Дорожка, куда ляжет перетаскиваемый клип сейчас; None — места нет."""
        it, app = d["it"], self.app
        g, a, b = group(it), it["start"], item_end(it)
        if d["target"] == "new":
            k = app.new_track(g, exclude=it)
            return k if (k <= MAX_V if g == "v" else k >= -MAX_A) else None
        return app.place_track(g, a, b, target=d["target"], exclude=it)

    def _move_item(self, x, y):
        d, app = self.drag, self.app
        it = d["it"]
        if not d["moved"]:
            if max(abs(x - d["x0"]), abs(y - d["y0"])) <= px(5):
                return False  # простой щелчок по клипу не должен прокручивать таймлайн
            d["moved"] = True
            app.pause()
            app.select([it["uid"]])
            d["snap"], d["target"], d["cands"] = app.begin_transient(), it["track"], self._snap_cands(it)
        n = ilen(it)
        ns = max(0.0, d["start0"] + (x - d["x0"]) / self.pps)
        sa, sb = self._snap_near(ns, d["cands"]), self._snap_near(ns + n, d["cands"])
        if sa is not None and (sb is None or sa[0] <= sb[0]):  # прилипает тот край, что ближе
            ns = sa[1]
        elif sb is not None:
            ns = max(0.0, sb[1] - n)
        it["start"] = ns
        row, g = self.row_at(y), group(it)
        if isinstance(row, int) and (row > 0) == (g == "v"):
            d["target"] = row
        elif row == ("new_v" if g == "v" else "new_a"):
            d["target"] = "new"
        self.redraw_now()
        return True

    def _itrim(self, x):
        d, app = self.drag, self.app
        it = d["it"]
        still = it["kind"] in ("image", "text")  # у картинки и текста in = 0, out — длина
        sp, rev = d["speed"], d["rev"]  # секунда таймлайна = sp секунд файла; «Назад» — начало клипа в out
        dt = (x - d["x0"]) / self.pps
        end = d["start"] + d["len"]
        last = 1.0 / max(1.0, d["fps"])
        if d["side"] == "l":
            lo = d["least"]
            ns = d["start"] + dt
            s = self._snap_near(ns, d["cands"])
            stop = ""
            if d["start"] + dt < lo - 1e-6 and not still:  # край упёрся — подсказка, во что именно
                stop = " · " + (TRIM_END if d["file"] >= lo else "мешает соседний клип" if lo > EPS_T
                                else "начало таймлайна: сдвиньте клип вправо")
            ns = max(lo, min(end - MIN_CLIP, s[1] if s else ns))
            if still:
                it["out"] = end - ns
            elif rev:
                it["out"] = d["out"] - (ns - d["start"]) * sp
            else:
                it["in"] = d["in"] + (ns - d["start"]) * sp
            it["start"] = ns
            if d["kf0"]:  # ключевые кадры остаются на тех же местах таймлайна
                it["kf"] = [dict(k, t=k["t"] - (ns - d["start"])) for k in d["kf0"]]
            if it["kind"] == "video":
                app.peek(it["mid"], max(it["in"], it["out"] - last) if rev else it["in"])
            self.trim_tip = (x, f"начало {fmt_time(ns)} · длительность {fmt_time(end - ns)}{stop}")
        else:
            after = (d["in"] if rev else d["dur"] - d["out"]) / sp  # сколько файла есть после конца клипа
            hi = min(d["hi"], d["start"] + MAX_STILL if still else end + after)
            ne = end + dt
            s = self._snap_near(ne, d["cands"])
            ne = min(hi, max(d["start"] + MIN_CLIP, s[1] if s else ne))
            if still:
                it["out"] = d["in"] + (ne - d["start"])
            elif rev:
                it["in"] = d["in"] - (ne - end) * sp
            else:
                it["out"] = d["out"] + (ne - end) * sp
            if it["kind"] == "video":
                app.peek(it["mid"], it["in"] if rev else max(it["in"], it["out"] - last))
            self.trim_tip = (x, f"конец {fmt_time(ne)} · длительность {fmt_time(ne - d['start'])}")
        self.redraw_now()

    def _trim(self, x):
        d, app = self.drag, self.app
        clip = d["clip"]
        sp, rev, L0 = d["speed"], d["rev"], d["len"]  # сдвиг края считается в секундах таймлайна
        dt = (x - d["x0"]) / self.pps
        ph = app.playhead
        snap_px = px(8)
        last = 1.0 / max(1.0, d["fps"])
        if d["side"] == "l":
            lo, hi = d["least"] - d["start"], L0 - MIN_CLIP
            dl = clamp(dt, lo, hi)
            if abs(d["start"] + dl - ph) * self.pps < snap_px:
                dl = clamp(ph - d["start"], lo, hi)
            if rev:
                clip["out"] = d["out"] - dl * sp
            else:
                clip["in"] = d["in"] + dl * sp
            self.gap = (d["index"], dl * self.pps)
            edge = clip["out"] if rev else clip["in"]
            app.peek(clip["mid"], max(clip["in"], clip["out"] - last) if rev else clip["in"])
            stop = f" · {TRIM_END}" if dt < lo - 1e-6 and dl <= lo else ""
            self.trim_tip = (x, f"начало {fmt_time(edge)} · длительность {fmt_time(clen(clip))}{stop}")
        else:
            lo, hi = -(L0 - MIN_CLIP), (d["in"] if rev else d["dur"] - d["out"]) / sp
            dl = clamp(dt, lo, hi)
            if abs(d["start"] + L0 + dl - ph) * self.pps < snap_px:
                dl = clamp(ph - d["start"] - L0, lo, hi)
            if rev:
                clip["in"] = d["in"] - dl * sp
            else:
                clip["out"] = d["out"] + dl * sp
            edge = clip["in"] if rev else clip["out"]
            app.peek(clip["mid"], clip["in"] if rev else max(clip["in"], clip["out"] - last))
            self.trim_tip = (x, f"конец {fmt_time(edge)} · длительность {fmt_time(clen(clip))}")
        self.redraw_now()

    def _release(self, _ev):
        d, self.drag = self.drag, None
        self._stop_autoscroll()
        if not d:
            return
        app = self.app
        if d["type"] == "trim":
            if self.gap and self.gap[1] < 0:  # клип вырос влево: его начало — там, где отпустили мышь, но на экране
                self.scroll_x = min(self.scroll_x - self.gap[1], d["start"] * self.pps)
            self.gap = None
            self.trim_tip = None
            app.commit_transient(d["snap"])
        elif d["type"] == "itrim":
            self.trim_tip = None
            app.commit_transient(d["snap"])
        elif d["type"] == "item":
            it = d["it"]
            if d["moved"]:
                k = self._landing(d)
                if k is None:  # места нет: клип возвращается на место, шага в истории нет
                    it["start"] = d["start0"]
                    app.toast(LANES_FULL, 3500, True)
                else:
                    it["track"] = k
                app.commit_transient(d["snap"])  # пустые дорожки уберёт after_edit
            elif d["add"]:
                app.toggle_select(it["uid"])
            else:
                app.select([it["uid"]])
                if d["kf_t"] is not None and any(i is it for i in app.items):
                    # курсор — на ключевой кадр (кадр у самого конца — чуть раньше: там клип ещё виден)
                    app.seek(it["start"] + clamp(d["kf_t"], 0.0, max(0.0, ilen(it) - 0.001)))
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

    def _scroll_speed(self, x):
        """Скорость автопрокрутки, px за шаг: у краёв таймлайна — тем быстрее, чем ближе к краю и дальше за ним."""
        W, zone, left = self.width(), px(30), px(30)
        if self.drag and self.drag.get("side") == "l":
            # Край первого клипа и так стоит в этой зоне: прокрутка — только когда мышь ушла левее нажатия
            left = clamp(self._press_x - px(4), px(4), zone)
        if x > W - zone:
            return x - (W - zone)
        if x >= left:
            return 0
        return (x - left) * zone / left if x >= 0 else x - zone

    def _autoscroll_check(self, x):
        if self._scroll_speed(x) and self._autoscroll_job is None:
            self._autoscroll_dir = 0
            self._autoscroll_job = self.canvas.after(30, self._autoscroll_step)

    def _stop_autoscroll(self):
        if self._autoscroll_job is not None:
            self.canvas.after_cancel(self._autoscroll_job)
            self._autoscroll_job = None

    def _autoscroll_step(self):
        self._autoscroll_job = None
        if not self.drag or self._last_x is None:
            return
        if self.drag["type"] in ("clip", "item") and not self.drag["moved"]:
            return
        x = self._last_x
        speed = self._scroll_speed(x)
        way = (speed > 0) - (speed < 0)
        if way != self._autoscroll_dir:  # новое направление — разгон с начала
            self._autoscroll_dir, self._autoscroll_t0 = way, time.monotonic()
        if self._left_drag():  # держат дольше секунды — разгоняемся, но не больше экрана за шаг
            held, top = time.monotonic() - self._autoscroll_t0, self.width() / 0.8
            speed = clamp(speed * 2 ** clamp((held - 1.0) / 0.7, 0.0, 10.0), -top, top)
        if not speed:
            return
        old = self.scroll_x
        self.scroll_x += speed * 0.8
        self._clamp_scroll()
        if self.drag["type"] in ("trim", "itrim", "item"):
            self.drag["x0"] -= self.scroll_x - old  # край (или клип) держится под курсором
        self._apply_drag(x)
        self.redraw_now()
        self._autoscroll_job = self.canvas.after(30, self._autoscroll_step)

    def _context(self, ev):
        e = self._hit(ev.x, ev.y)[1]
        if e is None:
            return  # пустое место и пустые дорожки — без меню
        app = self.app
        item = e if isinstance(e, dict) else None  # клип свободной дорожки или Entry главной
        uid = item["uid"] if item else e.clip["uid"]
        if uid not in app.selection:
            app.select([uid])
        t = self.t_of(ev.x) if item else clamp(self.t_of(ev.x), e.start, e.end)
        sel = [c for c in app.clips if c["uid"] in app.selection] + \
            [i for i in app.items if i["uid"] in app.selection and i["kind"] in ("video", "audio")]
        all_muted = bool(sel) and all(c["muted"] for c in sel)  # то же правило, что и в toggle_mute

        def can_cut():  # на клипе дорожки — не ближе MIN_CLIP к краям
            return item["start"] + MIN_CLIP - 1e-6 <= t <= item_end(item) - MIN_CLIP + 1e-6

        def cut():
            if item is None:
                app.split_at(t)
            elif any(i is item for i in app.items) and can_cut():  # клип мог исчезнуть, пока открыто меню
                app.checkpoint()
                right = app.split_item(item, t)
                app.after_edit()
                app._note_cut([(uid, right["uid"])])

        def edit_text():
            if any(i is item for i in app.items):
                app.select([item["uid"]])
                app.props.focus_text()

        def clear_kf():  # клип остаётся таким, каким он виден под курсором
            if any(i is item for i in app.items) and item.get("kf"):
                app.checkpoint()
                kf_clear(item, app.playhead - item["start"])
                app.after_edit()

        def build(menu):
            if item is not None and item["kind"] == "text":
                menu.add_command(label="Изменить текст", command=edit_text)
            if item is None or can_cut():
                menu.add_command(label="Разрезать здесь", command=cut)
            if app._seams_to_join(t, uid):
                menu.add_command(label="Склеить", accelerator="J", command=lambda: app.join(t, uid))
            menu.add_command(label="Дублировать", accelerator="Ctrl+D", command=app.duplicate)
            if item is None or item["kind"] in ("video", "audio"):
                menu.add_command(label="Включить звук" if all_muted else "Выключить звук", accelerator="M",
                                 command=app.toggle_mute)
            if item is not None and item["kind"] in ANIM_KEYS and item.get("kf"):
                menu.add_command(label="Убрать ключевые кадры", command=clear_kf)
            uids = set(app.selection)
            if item is None and app._tr_clips(uids):  # второе меню — когда это закроется
                menu.add_command(label="Переход…", command=lambda: self.canvas.after(20, lambda: popup_menu(
                    self.canvas, lambda mn: app.transition_menu(mn, uids), ev.x_root, ev.y_root)))
            menu.add_separator()
            menu.add_command(label="Удалить", accelerator="Del", command=app.delete_selected)
        popup_menu(self.canvas, build, ev.x_root, ev.y_root)

    # --- перетаскивание из медиатеки и Проводника
    def over(self, x_root, y_root):
        return self.canvas.winfo_containing(x_root, y_root) is self.canvas

    def drop_point(self, x_root, y_root):
        """(строка, время, индекс на главной дорожке) — куда бросают файл."""
        x, y = x_root - self.canvas.winfo_rootx(), y_root - self.canvas.winfo_rooty()
        return self.row_at(y), max(0.0, self.t_of(x)), self.index_at(x)

    def drag_hover(self, x_root, y_root, mid=None):
        """Файл из медиатеки над таймлайном: черта вставки на главной дорожке или призрак на дорожке
        (в полоске новой дорожки, если он её откроет; с красной рамкой, если места нет)."""
        m = self.app.media.get(mid)
        if self.over(x_root, y_root):
            row, t, idx = self.drop_point(x_root, y_root)
            kind, k = self.app.resolve_row(m, row, t) if m else ("main", None)
            if kind == "main":
                self.insert_at, self.drop_ghost = idx, None
            else:
                self.insert_at = None
                self.drop_ghost = (k, t, self.app.place_len(m, kind, t), "a" if kind == "audio" else "v")
            self.ghost_x = None
            self.redraw_now()
        elif self.insert_at is not None or self.drop_ghost is not None:
            self.insert_at = self.drop_ghost = None
            self.redraw_now()

    def drop_media(self, mid, x_root, y_root):
        point = self.drop_point(x_root, y_root) if self.over(x_root, y_root) else None
        self.insert_at = self.drop_ghost = None
        self.redraw()
        if point:
            self.app.place_media([mid], *point)


# ------------------------------------------------------------- экспорт

def ask_choice(parent, title, text, buttons, default=None):
    """Окно с вопросом и своими кнопками. buttons: [(ключ, подпись, вид кнопки)] слева направо.
    Возвращает ключ нажатой кнопки или None, если окно закрыли."""
    result = [None]
    prev_grab = parent.grab_current()
    win = tk.Toplevel(parent)
    win.withdraw()
    win.title(title)
    win.configure(bg=C["panel"])
    win.resizable(False, False)
    win.transient(parent)
    tk.Label(win, text=text, font=F["ui"], bg=C["panel"], fg=C["text"], wraplength=px(440),
             justify="left").pack(anchor="w", padx=px(22), pady=(px(18), 0))
    row = tk.Frame(win, bg=C["panel"])
    row.pack(fill="x", padx=px(22), pady=px(18))

    def pick(key):
        result[0] = key
        win.destroy()

    for key, label, kind in reversed(buttons):
        FlatButton(row, label, command=lambda k=key: pick(k), kind=kind).pack(side="right", padx=(px(8), 0))
    win.protocol("WM_DELETE_WINDOW", lambda: pick(None))
    win.bind("<Escape>", lambda e: pick(None))
    if default:
        win.bind("<Return>", lambda e: pick(default))
    win.update_idletasks()
    x = parent.winfo_rootx() + (parent.winfo_width() - win.winfo_reqwidth()) // 2
    y = parent.winfo_rooty() + (parent.winfo_height() - win.winfo_reqheight()) // 3
    win.geometry(f"+{max(0, x)}+{max(0, y)}")
    win.deiconify()
    win.grab_set()
    win.focus_set()
    parent.wait_window(win)
    try:
        if prev_grab is not None and prev_grab.winfo_exists():
            prev_grab.grab_set()  # модальность возвращается окну экспорта
    except tk.TclError:
        pass
    return result[0]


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
        tk.Label(win, text=f"Длительность {fmt_time(app.total())} · клипов: {len(app.clips) + len(app.items)}",
                 font=F["small"], bg=C["panel"], fg=C["dim"]).pack(anchor="w", padx=px(22))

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
        self.compress_lbl = tk.Label(form, text="", font=F["small"], bg=C["panel"], fg=C["dim"], wraplength=px(520),
                                     justify="left")
        self.compress_lbl.pack(anchor="w", pady=(px(4), 0))

        self.buttons = tk.Frame(win, bg=C["panel"])
        self.buttons.pack(fill="x", padx=px(22), pady=px(18))
        FlatButton(self.buttons, "Экспортировать", icon="export", command=self.start, kind="primary").pack(side="right")
        FlatButton(self.buttons, "Отмена", command=self.close).pack(side="right", padx=px(8))
        self.compress_btn = FlatButton(self.buttons, f"Сжать до {DISCORD_LIMIT // 1000000} МБ",
                                       command=lambda: self.start(compress=True),
                                       tip="Для отправки в Discord: разрешение и качество подберутся сами, "
                                           f"чтобы файл весил меньше {DISCORD_LIMIT // 1000000} МБ")
        self.compress_btn.pack(side="left")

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
        if self.app.items:
            return False, "есть наложения, текст или звук на других дорожках — нужно перекодирование"
        if any(speed_of(c) != 1 or is_rev(c) for c in self.app.clips):
            return False, "у клипов изменена скорость или включено «Назад» — нужно перекодирование"
        if any(c.get("tr") for c in self.app.clips):
            return False, "между клипами есть переходы — нужно перекодирование"
        if any(any(fades(c)) for c in self.app.clips):
            return False, "у клипов есть появление или затухание — нужно перекодирование"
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
        return rate_arg(self.src["fps"] if self.src else 30.0)

    def compress_plan(self, force=False):
        sw, sh = (self.src["width"], self.src["height"]) if self.src else (1280, 720)
        return size_plan(self.app.total(), self.app.project_aspect(), min(sw, sh),
                         self.src["fps"] if self.src else 30.0, src_kbps=self._source_kbps(), force=force)

    def _source_kbps(self):
        """Самый большой битрейт среди файлов на таймлайне (по размеру файла), кбит/с; None — неизвестно."""
        best = None
        for c in self.app.clips:
            m = self.app.media.get(c["mid"])
            if not m or not m.get("hasVideo") or not m.get("duration"):
                continue
            try:  # клип на 2× показывает за секунду вдвое больше картинки
                kbps = os.path.getsize(m["path"]) * 8 / 1000 / m["duration"] * speed_of(c)
            except OSError:
                continue
            best = kbps if best is None else max(best, kbps)
        return best

    def _max_compress_text(self):
        return fmt_short(size_plan_max_total(src_fps=self.src["fps"] if self.src else 30.0))

    def _update(self):
        if self.copy_var.get():
            self.summary.configure(text="Видео без перекодирования · исходные размер и частота кадров · звук AAC")
        else:
            w, h = self.out_size()
            fps = parse_rate(self.out_fps())
            self.summary.configure(text=f"Итог: {w}×{h} · {fmt_fps(fps)} к/с · H.264 / AAC · MP4")
        mb = DISCORD_LIMIT // 1000000
        plan = self.compress_plan()
        if plan:
            self.compress_lbl.configure(text=f"«Сжать до {mb} МБ» — для Discord: {plan['w']}×{plan['h']} · "
                                             f"{fmt_fps(parse_rate(plan['fps']))} к/с, качество подбирается под размер.")
        else:
            self.compress_lbl.configure(text=f"«Сжать до {mb} МБ»: видео длиннее {self._max_compress_text()} — "
                                             f"в {mb} МБ оно поместится только в очень низком качестве.")
        self.compress_btn.set_enabled(True)

    def start(self, compress=False):
        app = self.app
        out = os.path.normpath(self.path_var.get().strip()) if self.path_var.get().strip() else ""
        if not out or not os.path.isabs(out):
            messagebox.showwarning("Экспорт", "Укажите полный путь к файлу.", parent=self.win)
            return
        plan = None
        if compress:
            plan = self.compress_plan()
            if plan is None:
                mb = DISCORD_LIMIT // 1000000
                choice = ask_choice(
                    self.win, f"Сжать до {mb} МБ",
                    f"Видео длиннее {self._max_compress_text()}: в {mb} МБ оно нормально не помещается.\n\n"
                    f"Можно сжать всё равно — картинка будет мелкой и мутной, а очень длинное видео "
                    f"может всё-таки выйти больше {mb} МБ.",
                    [("cancel", "Отмена", "normal"), ("go", "Похуй, гойда", "danger")], default="cancel")
                if choice != "go":
                    return
                plan = self.compress_plan(force=True)
            base, ext = os.path.splitext(out)
            if ext.lower() in (".mov", ".m4v", ".mkv"):  # для Discord — только MP4: он показывает его прямо в чате
                out = base + ".mp4"
            elif ext.lower() != ".mp4":
                out += ".mp4"
        elif self.copy_var.get():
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
        sources = {os.path.normcase(app.media[c["mid"]]["path"]) for c in app.clips + app.items
                   if c.get("mid") in app.media}
        if os.path.normcase(out) in sources:
            messagebox.showwarning("Экспорт", "Нельзя перезаписать исходное видео — выберите другое имя.",
                                   parent=self.win)
            return
        if os.path.exists(out) and os.path.normcase(out) != self.confirmed_path:
            if not messagebox.askyesno("Экспорт", f"Файл уже существует:\n{out}\n\nЗаменить его?", parent=self.win):
                return
        segs = [{"m": app.media[c["mid"]], "in": c["in"], "out": c["out"], "volume": c["volume"], "muted": c["muted"],
                 "speed": speed_of(c), "rev": is_rev(c)} for c in app.clips if c["mid"] in app.media]
        if plan:
            mode, w, h, fps = "reencode", plan["w"], plan["h"], plan["fps"]
            target = {"bytes": DISCORD_LIMIT, "vk": plan["vk"], "ak": plan["ak"], "force": plan.get("force", False),
                      "mono": plan.get("mono", False)}
        else:
            mode = "copy" if self.copy_var.get() else "reencode"
            (w, h), fps, target = self.out_size(), self.out_fps(), None
            app.settings.set("export", {"res": self.res_var.get(), "quality": self.q_var.get(),
                                        "fps": self.fps_var.get()})
        if any(it["kind"] == "text" for it in app.items) and not (drawtext_ok(app.ffmpeg) and font_file("segoeuib")):
            app.toast("Текст не попадёт в видео: нужна более новая версия ffmpeg или шрифты Windows", 5000, True)
        # регионы строятся с настоящей частотой кадров задания (у сжатия она своя)
        regions = None if mode == "copy" else app.build_regions(0.0, min_len=1.0 / (parse_rate(fps) or 30.0),
                                                                job=(w, h, fps))
        self.job = ExportJob(app.ffmpeg, segs, out, mode, w, h, fps, self.q_var.get(),
                             ffprobe=app.ffprobe, target=target, regions=regions).start()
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
            size = ""
            if j.out_bytes >= 1e6:
                size = f" · {j.out_bytes / 1e6:.1f} МБ".replace(".", ",")
            elif j.out_bytes:
                size = f" · {max(1, round(j.out_bytes / 1000))} КБ"
            if j.target and j.out_bytes > j.target["bytes"]:
                size += f" — больше {j.target['bytes'] // 1000000} МБ"
            self.pct_lbl.configure(text=f"Заняло {fmt_short(elapsed)}{size}")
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
        self.removed_media: dict[str, int] = {}  # убранные из проекта файлы и их место в медиатеке — для «Отменить»
        self.clips: list[dict] = []   # главная дорожка: клипы встык, место — порядок в списке
        self.items: list[dict] = []   # остальные дорожки: track ≥ 1 поверх видео, ≤ −1 звук; только JSON-значения
        self.selection: set[str] = set()
        self.playhead = 0.0
        self._tk_fonts: dict = {}
        # файлы с текстом для drawtext в предпросмотре; имена — хеши текста, поэтому папку можно делить
        # со вторым окном программы; чистит её только первое окно при запуске
        self.text_dir = os.path.join(DATA_DIR, "text")
        try:
            os.makedirs(self.text_dir, exist_ok=True)
            if not secondary:
                for name in os.listdir(self.text_dir):
                    try:
                        os.remove(os.path.join(self.text_dir, name))
                    except OSError:
                        pass
        except OSError as e:
            log.warning("text dir: %s", e)
        self.ratio = "16:9"
        self.name = "Мой проект"
        self.project_path = None
        self.undo_stack: list[str] = []
        self._cut = (None, set(), frozenset(), 0.0)  # последний разрез, см. _note_cut
        self.redo_stack: list[str] = []
        self.ui_queue: queue.Queue = queue.Queue()
        self.quick_pool = concurrent.futures.ThreadPoolExecutor(2, thread_name_prefix="probe")
        self.asset_pool = concurrent.futures.ThreadPoolExecutor(2, thread_name_prefix="assets")
        self.export_dialog: ExportDialog | None = None
        self.pv_size = (640, 360)
        self.pv_box = None            # кадр на холсте предпросмотра: (x0, y0, ширина, высота)
        self.pv_drag = None           # наложение тянут мышью по кадру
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
        self._partial = False         # воспроизведение показывает только один переход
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
                   tip="Добавить видео, звук или картинки (Ctrl+I)").pack(side="left", pady=px(10))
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
        self.pv.bind("<ButtonPress-1>", self._pv_press)
        self.pv.bind("<B1-Motion>", self._pv_motion)
        self.pv.bind("<ButtonRelease-1>", self._pv_release)
        self.pv.bind("<Motion>", self._pv_hover)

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
        if isinstance(data, dict) and (data.get("media") or data.get("clips") or data.get("items")):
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
                    if frame is not None and s is not None:  # кадр: (время, PPM или None, подпись)
                        self.show_frame(frame[1], s.pw, s.ph)
                        if frame[1] is None:  # картинки нет: подпись региона («♪  имя» или пусто)
                            self._set_hint(frame[2])
                    T = s.t_end if s is not None else self.total()  # где кончается это воспроизведение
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
            d = clen(c)
            out.append(Entry(c, i, t, t + d))
            t += d
        return out

    def main_total(self):
        """Конец главной дорожки."""
        return sum(clen(c) for c in self.clips)

    def total(self):
        """Длина проекта: главная дорожка или самый поздний клип на других дорожках."""
        return max(self.main_total(), max((item_end(it) for it in self.items), default=0.0))

    def visual_end(self):
        """Где кончается картинка: главная дорожка или последнее наложение (видео, картинка, текст)."""
        return max(self.main_total(), max((item_end(it) for it in self.items if group(it) == "v"), default=0.0))

    def entry_at(self, t):
        L = self.layout()
        for e in L:
            if t < e.end - 1e-9:
                return e
        return L[-1] if L else None

    def main_entry_at(self, t):
        """Клип главной дорожки ровно под моментом t (без «последнего клипа» за концом)."""
        return next((e for e in self.layout() if e.start <= t < e.end), None)

    def track_counts(self):
        """(дорожек поверх видео, дорожек звука) — после normalize_tracks это номера 1..n и −1..−m."""
        return (len({i["track"] for i in self.items if i["track"] > 0}),
                len({i["track"] for i in self.items if i["track"] < 0}))

    def find(self, uid):
        return next((c for c in self.clips if c["uid"] == uid), None) or \
            next((i for i in self.items if i["uid"] == uid), None)

    def selected(self):
        return [c for c in self.clips if c["uid"] in self.selection] + \
            [i for i in self.items if i["uid"] in self.selection]

    def first_video_media(self):
        for c in self.clips:
            m = self.media.get(c["mid"])
            if m and m["hasVideo"]:
                return m
        for it in sorted(self.items, key=lambda i: i["start"]):
            m = self.media.get(it.get("mid"))
            if it["kind"] in ("video", "image") and m:
                return m
        return next((self.media[i] for i in self.media_order if i in self.media and self.media[i]["hasVideo"]), None)

    def fit_w(self, m):
        """Ширина картинки во весь кадр (доля ширины кадра)."""
        return min(1.0, (m["width"] / max(1, m["height"])) / self.project_aspect())

    # --- дорожки поверх видео и звука
    def is_free(self, track, a, b, exclude=None):
        return not any(i is not exclude and i["track"] == track and i["start"] < b - EPS_T
                       and item_end(i) > a + EPS_T for i in self.items)

    def pick_track(self, grp, a, b, target=None, exclude=None):
        """Свободная дорожка для [a, b) без ограничения числа дорожек."""
        if grp == "v":
            if target is None:  # новое наложение ложится поверх всего, что видно в [a, b)
                return 1 + max((i["track"] for i in self.items if i is not exclude and i["track"] > 0
                                and i["start"] < b - EPS_T and item_end(i) > a + EPS_T), default=0)
            k = max(1, target)
            while not self.is_free(k, a, b, exclude):
                k += 1
            return k
        k = -1 if target is None else min(-1, target)
        while not self.is_free(k, a, b, exclude):
            k -= 1
        return k

    def place_track(self, grp, a, b, target=None, exclude=None):
        """Как pick_track, но не больше MAX_V / MAX_A дорожек; None — места нет."""
        over = (lambda k: k > MAX_V) if grp == "v" else (lambda k: k < -MAX_A)
        k = self.pick_track(grp, a, b, target, exclude)
        if over(k):  # дальше от главной дорожки места нет — берём любую свободную из имеющихся
            k = self.pick_track(grp, a, b, 1 if grp == "v" else -1, exclude)
        return None if over(k) else k

    def new_track(self, grp, exclude=None):
        """Номер новой дорожки дальше всех занятых (предел проверяет вызывающий)."""
        used = [abs(i["track"]) for i in self.items if i is not exclude and group(i) == grp]
        k = max(used, default=0) + 1
        return k if grp == "v" else -k

    def normalize_tracks(self):
        """Занятые дорожки получают номера 1..n и −1..−m по порядку, пустые исчезают."""
        for sign in (1, -1):
            used = sorted({i["track"] for i in self.items if i["track"] * sign > 0}, key=abs)
            remap = {k: sign * (n + 1) for n, k in enumerate(used)}
            for i in self.items:
                i["track"] = remap.get(i["track"], i["track"])

    def fix_overlaps(self):
        """Только при загрузке: перекрывающиеся клипы уходят на следующую дорожку (без предела).
        Допуск больше EPS_T: в файле start, in и out округлены до 4 знаков по отдельности, и перекрытие,
        допустимое при правке (до EPS_T), после загрузки может вырасти ещё на 4 × 0.00005."""
        tol = EPS_T + 2.5e-4
        done = []
        for it in sorted(self.items, key=lambda i: (abs(i["track"]), i["start"])):
            a, b, k = it["start"], item_end(it), it["track"]
            while any(d["track"] == k and d["start"] < b - tol and item_end(d) > a + tol for d in done):
                k += 1 if k > 0 else -1
            it["track"] = k
            done.append(it)

    def make_item(self, kind, mid=None, start=0.0):
        """Новый клип для свободной дорожки со значениями по умолчанию (дорожку даёт add_item)."""
        it = {"uid": new_uid(), "kind": kind, "start": max(0.0, start), "in": 0.0}
        m = self.media.get(mid)
        if kind in ("video", "image", "audio"):
            it["mid"] = mid
        it["out"] = (STILL_DEFAULT if kind == "image" else TEXT_DEFAULT if kind == "text"
                     else (m["duration"] if m else MIN_CLIP))
        if kind in ("video", "audio"):
            it.update(volume=1.0, muted=False, speed=1.0, rev=False)
        if kind in ("video", "image", "text"):
            it.update(x=0.5, y=0.5)
        if kind in ("video", "image"):
            e = self.main_entry_at(it["start"])
            em = self.media.get(e.clip["mid"]) if e else None
            fw = self.fit_w(m) if m else 1.0
            it["w"] = 0.5 * fw if em and em["hasVideo"] else fw  # поверх видео — вполовину, иначе во весь кадр
        if kind == "text":
            it.update(text="Текст", font="segoeuib", size=0.1, color="#ffffff", outline=True)
        return it

    def _append_item(self, it, track):
        it["track"] = track
        self.items.append(it)

    def add_item(self, it, track, checkpoint=True, select=True):
        if track is None:
            self.toast(LANES_FULL, 3500, True)
            return False
        if checkpoint:
            self.checkpoint()
        self._append_item(it, track)
        if select:
            self.selection = {it["uid"]}
        self.after_edit()
        return True

    def split_item(self, it, t):
        """Режет клип свободной дорожки в момент t (без записи в историю); правая часть — на той же дорожке."""
        d = t - it["start"]
        right = dict(clone(it), uid=new_uid(), start=t)
        right.pop("fin", None)  # появление остаётся в начале левой части, затухание — в конце правой
        it.pop("fout", None)
        if right.get("kf"):  # движение на обеих частях то же, что было: кадры правой — от её начала
            right["kf"] = [dict(k, t=k["t"] - d) for k in right["kf"]]
        if it["kind"] in ("video", "audio"):
            p = src_at(it, d)  # секунда файла в точке разреза
            if is_rev(it):  # задом наперёд: левая часть — конец файла
                it["in"] = right["out"] = p
            else:
                it["out"] = right["in"] = p
        else:  # у картинки и текста in всегда 0, out — длина
            right["out"] = ilen(it) - d
            it["out"] = d
        self.items.insert(self.items.index(it) + 1, right)
        return right

    def add_text(self):
        if not drawtext_ok(self.ffmpeg):
            self.toast("Для текста нужна более новая версия ffmpeg", 4000, True)
            return
        T = self.total()
        t = self.playhead if self.playhead < T - 0.05 else max(0.0, T - TEXT_DEFAULT)
        it = self.make_item("text", start=t)
        if self.add_item(it, self.place_track("v", t, t + TEXT_DEFAULT)):
            self.props.focus_text()

    def place_len(self, m, kind, t):
        """Длина нового клипа: звук, начатый заметно раньше конца картинки, обрезается по нему."""
        if kind == "image":
            return STILL_DEFAULT
        d = m["duration"]
        if kind == "video":
            return d
        ve = self.visual_end()
        return ve - t if t + 1.0 < ve < t + d else d

    def resolve_row(self, m, row, t):
        """Куда ляжет файл, брошенный в строку row в момент t: (вид, дорожка).
        Вид «main» — главная дорожка; дорожка None — места нет."""
        vis = "image" if m.get("image") else "video" if m["hasVideo"] else None
        if (row == "new_a" or (isinstance(row, int) and row < 0)) and m["hasAudio"] and not m.get("image"):
            if row == "new_a":
                k = self.new_track("a")
                return "audio", (k if k >= -MAX_A else None)
            return "audio", self.place_track("a", t, t + self.place_len(m, "audio", t), target=row)
        if vis is None:  # звуковой файл в любой строке картинки — на дорожку звука
            return "audio", self.place_track("a", t, t + self.place_len(m, "audio", t))
        if row == "main" and vis == "video":
            return "main", None
        n = self.place_len(m, vis, t)
        if isinstance(row, int) and row > 0:
            return vis, self.place_track("v", t, t + n, target=row)
        if row == "new_v":
            k = self.new_track("v")
            return vis, (k if k <= MAX_V else None)
        # картинка в «main»/«over», видео в «over», картинка или видео без звука в строке звука
        return vis, self.place_track("v", t, t + n)

    def place_media(self, mids, row, t, index=None, checkpoint=True):
        """Добавляет файлы туда, куда их бросили: видео — на главную дорожку, картинки — поверх видео,
        звук — на дорожки звука. Одна запись в истории; возвращает uid новых клипов."""
        ms = [self.media[mid] for mid in mids if mid in self.media]
        if not ms:
            return []
        changed = False

        def cp():
            nonlocal changed
            if not changed and checkpoint:
                self.checkpoint()
            changed = True

        new = []
        vids = [m["id"] for m in ms if row == "main" and m["hasVideo"] and not m.get("image")]
        if vids:
            cp()
            new += self._insert_main(vids, index)
        lane = [m for m in ms if m["id"] not in vids]
        grp = {m["id"]: ("a" if self.resolve_row(m, row, t)[0] == "audio" else "v") for m in lane}
        lane.sort(key=lambda m: grp[m["id"]] == "a")  # сначала картинки и видео: visual_end учтёт их
        cur_t, row_for = {"v": t, "a": t}, {"v": row, "a": row}
        for m in lane:
            g = grp[m["id"]]
            kind, k = self.resolve_row(m, row_for[g], cur_t[g])
            if k is None:
                self.toast(LANES_FULL, 3500, True)
                continue
            n = self.place_len(m, kind, cur_t[g])
            it = self.make_item(kind, m["id"], cur_t[g])
            it["out"] = it["in"] + n
            cp()
            self._append_item(it, k)
            new.append(it["uid"])
            cur_t[g] += n  # следующий файл той же группы — встык на той же дорожке
            row_for[g] = k
        if changed:
            self.selection = set(new)
            self.after_edit()
        return new

    def add_media(self, mid, row="main"):
        """«+», двойной щелчок и меню медиатеки; row="over" — «Наложить поверх видео»."""
        self._sync_playhead()
        return self.place_media([mid], row, self.playhead)

    def project_aspect(self):
        if self.ratio != "source":
            a, b = (float(x) for x in self.ratio.split(":"))
            return a / b
        m = self.first_video_media()
        return m["width"] / m["height"] if m else 16 / 9

    def _snapshot(self):
        return json.dumps({"clips": self.clips, "items": self.items, "ratio": self.ratio,
                           "removed": self.removed_media})

    def _restore(self, snap):
        data = json.loads(snap)
        self.clips = data["clips"]
        self.items = data.get("items", [])
        self.ratio = data["ratio"]
        # файлы, убранные из проекта после этого снимка, возвращаются в медиатеку на свои места
        removed = data.get("removed", {})
        for mid, idx in sorted(self.removed_media.items(), key=lambda kv: kv[1]):
            if mid not in removed and mid in self.media and mid not in self.media_order:
                self.media_order.insert(min(idx, len(self.media_order)), mid)
        for mid in removed:
            if mid in self.media_order:
                self.media_order.remove(mid)
        self.removed_media = dict(removed)
        self.library.render()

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
        for it in self.items:  # ключевые кадры далеко за краями обрезанных клипов не нужны
            kf_prune(it)
        self.normalize_tracks()
        self.playhead = clamp(self.playhead, 0.0, self.total())
        self.selection &= {c["uid"] for c in self.clips} | {i["uid"] for i in self.items}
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
        self._draw_pv_selection()

    def toggle_select(self, uid):
        self.selection ^= {uid}
        self.timeline.redraw()
        self.props.refresh()
        self._draw_pv_selection()

    def select_all(self):
        self.select([c["uid"] for c in self.clips] + [i["uid"] for i in self.items])

    # --- операции с клипами
    def _insert_main(self, mids, index):
        """Вставляет файлы на главную дорожку (картинки туда не попадают); возвращает uid новых клипов."""
        new = []
        for mid in mids:
            m = self.media.get(mid)
            if m and not m.get("image"):
                new.append({"uid": new_uid(), "mid": mid, "in": 0.0, "out": m["duration"], "volume": 1.0,
                            "muted": False, "speed": 1.0, "rev": False})
        if not new:
            return []
        was_empty = not self.clips
        if index is None or index > len(self.clips):
            index = len(self.clips)
        self.clips[index:index] = new
        if was_empty:
            self.timeline.auto_fit = True
            self.playhead = 0.0
        return [c["uid"] for c in new]

    def add_to_timeline(self, mids, index=None, checkpoint=True):
        """Сразу на главную дорожку, как есть (звуковые файлы тоже)."""
        if not any(mid in self.media and not self.media[mid].get("image") for mid in mids):
            return []
        if checkpoint:
            self.checkpoint()
        new = self._insert_main(mids, index)
        self.after_edit()
        return new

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

    def _items_under(self, t):
        """Выбранные клипы свободных дорожек, внутри которых стоит курсор (не ближе MIN_CLIP к краям)."""
        return [i for i in self.items if i["uid"] in self.selection
                and i["start"] + MIN_CLIP - 1e-6 <= t <= item_end(i) - MIN_CLIP + 1e-6]

    def split(self):
        self._sync_playhead()
        t = self.playhead
        its = self._items_under(t)
        if its:  # сначала выбранные клипы на других дорожках, иначе главная дорожка
            self.checkpoint()
            pairs = [(it["uid"], self.split_item(it, t)["uid"]) for it in its]
            self.after_edit()
            self._note_cut(pairs)
            return
        self.split_at(t)

    def split_at(self, t):
        e = self._inside_entry(t)
        if not e:
            self.toast("Поставьте курсор внутрь клипа, чтобы разрезать")
            return
        self.checkpoint()
        clip = e.clip
        cut = src_at(clip, t - e.start)  # секунда файла в точке разреза
        right = clone(clip)
        right["uid"] = new_uid()
        right.pop("tr", None)  # переход остаётся в начале левой части
        right.pop("fin", None)  # появление — тоже, затухание — в конце правой
        clip.pop("fout", None)
        if is_rev(clip):  # задом наперёд: левая часть — конец файла
            clip["in"] = right["out"] = cut
        else:
            clip["out"] = right["in"] = cut
        self.clips.insert(e.index + 1, right)
        self.after_edit()
        self._note_cut([(clip["uid"], right["uid"])])

    def _seams(self):
        """Стыки, которые можно склеить: [(время, левый клип, правый клип)], сначала главная дорожка."""
        L = self.layout()
        return [(q.start, p.clip, q.clip) for p, q in zip(L, L[1:]) if can_join(p.clip, q.clip)] + \
            [(b["start"], a, b) for a in self.items for b in self.items if a is not b and can_join(a, b)]

    def _note_cut(self, pairs):
        """Запоминает только что сделанный разрез: пары (левый uid, правый uid) и что было выбрано."""
        self._cut = (self.undo_stack[-1], set(pairs), frozenset(self.selection), self.playhead)

    def _seams_to_join(self, t, uid=None):
        """Стыки, которые склеит «Склеить». Выбрано несколько клипов — все стыки между ними. Иначе один: стык
        прямо у курсора t, последний разрез, стык выбранного клипа, стык клипов под курсором — что найдётся
        раньше. Сразу после разреза — всегда он. uid — клип, на котором открыто меню (t — место щелчка)."""
        seams, sel = self._seams(), self.selection
        inner = [x for x in seams if x[1]["uid"] in sel and x[2]["uid"] in sel]

        def of(uids):
            return [x for x in seams if x[1]["uid"] in uids or x[2]["uid"] in uids]

        def nearest(found):
            return [min(found, key=lambda x: abs(x[0] - t))] if found else []

        if uid is not None:
            return inner or nearest(of({uid}))
        snap, pairs, was, ph = self._cut
        fresh = [x for x in seams if (x[1]["uid"], x[2]["uid"]) in pairs] \
            if self.undo_stack and self.undo_stack[-1] is snap else []  # после разреза ничего не правили
        same = bool(fresh) and sel == was
        if same and abs(t - ph) < 1e-6:
            return fresh
        if len(sel) > 1 and not same:
            return inner
        mine = of(sel)
        here = [x for x in mine + seams if abs(x[0] - t) <= 0.03]
        if here:
            return here[:1]
        under = [x for x in seams if x[0] - clen(x[1]) <= t <= x[0] + clen(x[2])]
        if any(x in mine or same and x in under for x in fresh):  # курсор недалеко: далёкий стык не трогаем
            return fresh
        return nearest(mine or under)

    def join(self, t=None, uid=None):
        """«Склеить» — обратное «Разрезать». Без аргументов — у курсора, t и uid — из меню клипа."""
        self.props.flush_pending()
        self._sync_playhead()
        todo = self._seams_to_join(self.playhead if t is None else t, uid)
        if not todo:
            self.toast("Склеить можно соседние части одного клипа, если между ними ничего не вырезано", 3500)
            return
        self.checkpoint()
        gone = {}  # uid правой части -> uid левой, в которую она вошла
        for _, a, b in sorted(todo, key=lambda x: x[0], reverse=True):  # справа налево: b уже со всем, что за ним
            if can_join(a, b):  # целая цепочка картинок или текстов может выйти длиннее MAX_STILL
                join_into(a, b)
                gone[b["uid"]] = a["uid"]
        self.clips = [c for c in self.clips if c["uid"] not in gone]
        self.items = [i for i in self.items if i["uid"] not in gone]
        while any(u in gone for u in self.selection):
            self.selection = {gone.get(u, u) for u in self.selection}
        self.after_edit()

    def trim_start(self):
        self._sync_playhead()
        t = self.playhead
        its = self._items_under(t)
        if its:  # клип на свободной дорожке: начинается с курсора, остальное не сдвигается
            self.checkpoint()
            for it in its:
                d = t - it["start"]
                if it["kind"] in ("video", "audio"):
                    it["out" if is_rev(it) else "in"] = src_at(it, d)
                else:
                    it["out"] -= d
                if it.get("kf"):  # ключевые кадры остаются на тех же местах таймлайна
                    it["kf"] = [dict(k, t=k["t"] - d) for k in it["kf"]]
                it["start"] = t
            self.after_edit()
            return
        e = self._inside_entry(self.playhead)
        if not e:
            self.toast("Поставьте курсор внутрь клипа")
            return
        self.checkpoint()
        e.clip["out" if is_rev(e.clip) else "in"] = src_at(e.clip, self.playhead - e.start)
        self.playhead = e.start
        self.after_edit()

    def trim_end(self):
        self._sync_playhead()
        t = self.playhead
        its = self._items_under(t)
        if its:
            self.checkpoint()
            for it in its:
                if it["kind"] in ("video", "audio"):
                    it["in" if is_rev(it) else "out"] = src_at(it, t - it["start"])
                else:
                    it["out"] = it["in"] + (t - it["start"])
            self.after_edit()
            return
        e = self._inside_entry(self.playhead)
        if not e:
            self.toast("Поставьте курсор внутрь клипа")
            return
        self.checkpoint()
        e.clip["in" if is_rev(e.clip) else "out"] = src_at(e.clip, self.playhead - e.start)
        self.after_edit()

    def delete_selected(self):
        if not self.selection:
            self.toast("Сначала выберите клип на таймлайне")
            return
        self.checkpoint()
        self.clips = [c for c in self.clips if c["uid"] not in self.selection]
        self.items = [i for i in self.items if i["uid"] not in self.selection]
        self.selection.clear()
        self.after_edit()

    def duplicate(self):
        if not self.selection:
            self.toast("Сначала выберите клип на таймлайне")
            return
        self.props.flush_pending()
        self._sync_playhead()
        snap = self.begin_transient()  # шаг в истории — только если что-то скопировалось
        out, copies = [], []
        for c in self.clips:
            out.append(c)
            if c["uid"] in self.selection:
                cp = clone(c)
                cp["uid"] = new_uid()
                out.append(cp)
                copies.append(cp["uid"])
        self.clips = out
        for it in [i for i in self.items if i["uid"] in self.selection]:
            a = item_end(it)  # копия — сразу после оригинала
            b = a + ilen(it)
            k = it["track"] if self.is_free(it["track"], a, b) else \
                self.place_track(group(it), a, b, target=it["track"])
            if k is None:
                self.toast(LANES_FULL, 3500, True)
                continue
            cp = dict(clone(it), uid=new_uid(), start=a, track=k)
            self.items.append(cp)
            copies.append(cp["uid"])
        if not copies:  # все копии упёрлись в предел дорожек: ничего не изменилось
            return
        self.selection = set(copies)
        self.push_undo(snap)
        self.after_edit()

    def toggle_mute(self):
        if not self.selection:
            self.toast("Сначала выберите клип на таймлайне")
            return
        sel = [c for c in self.clips if c["uid"] in self.selection] + \
            [i for i in self.items if i["uid"] in self.selection and i["kind"] in ("video", "audio")]
        if not sel:
            self.toast("У выбранного нет звука")
            return
        self.checkpoint()
        state = not all(c["muted"] for c in sel)
        for c in sel:
            c["muted"] = state
        self.after_edit()

    def _anim_item(self):
        """Единственный выбранный клип, который двигают ключевые кадры (картинка, видео поверх, текст), или None."""
        sel = self.selected()
        if len(sel) != 1 or sel[0].get("kind") not in ANIM_KEYS:
            self.toast("Выберите картинку, видео поверх или текст")
            return None
        return sel[0]

    def add_keyframe(self):
        """◆ (K): запоминает положение и размер клипа в момент под курсором. Кадр там уже есть — он остаётся
        (после перетаскивания на просмотре в нём уже то, что видно), шаг в истории — только если что-то изменилось."""
        it = self._anim_item()
        if it is None:
            return
        self.pause()  # точное время воспроизведения; дальше клип всё равно двигают на паузе
        u = self._pv_t() - it["start"]
        if not kf_on(it, u):
            self.toast("Поставьте курсор на этот клип")
            return
        self.props.flush_pending()
        snap = self.begin_transient()
        kf_set(it, u)
        self.push_undo(snap)
        self.after_edit()
        self.toast("Ключевой кадр закреплён")

    def remove_keyframe(self):
        """✕: убирает ключевой кадр под курсором."""
        it = self._anim_item()
        if it is None:
            return
        self.pause()
        u = self._pv_t() - it["start"]
        i = kf_find(it, u) if kf_on(it, u) else None
        if i is None:
            self.toast("Поставьте курсор на ключевой кадр")
            return
        self.checkpoint()
        kf_remove(it, i)
        self.after_edit()

    def set_speed(self, obj, s):
        """Скорость клипа (ползунок «Скорость», без записи в историю): in/out не меняются, меняется длина.
        Главная дорожка сдвигается сама; клип другой дорожки, наехавший на соседа, уходит на свободную.
        Курсор внутри клипа остаётся на том же кадре файла. False — нельзя (с подсказкой)."""
        old = speed_of(obj)
        if abs(s - old) < 1e-9:
            return False
        n = (obj["out"] - obj["in"]) / s
        if n < MIN_CLIP:
            self.toast("Клип станет короче 0,1 с")
            return False
        if "kind" in obj:
            start = obj["start"]
            k = self.place_track(group(obj), start, start + n, target=obj["track"], exclude=obj)
            if k is None:
                self.toast(LANES_FULL, 3500, True)
                return False
            obj["track"] = k
        else:
            start = next((e.start for e in self.layout() if e.clip is obj), 0.0)
        if start <= self.playhead < start + clen(obj):
            self.playhead = start + (self.playhead - start) * old / s
        obj["speed"] = s
        for k in obj.get("kf") or []:  # движение остаётся привязанным к тем же кадрам видео
            k["t"] *= old / s
        self._update_timecode()
        return True

    def _tr_clips(self, uids):
        """Клипы главной дорожки с видео из uids: только у них бывает переход."""
        return [c for c in self.clips if c["uid"] in uids and self.media.get(c["mid"], {}).get("hasVideo")]

    def set_transition(self, uids, kind):
        """Переход в начале каждого из клипов uids: ключ TRANSITIONS, "random" (каждому свой) или None."""
        cs = self._tr_clips(uids)
        if not cs or (kind is None and not any(c.get("tr") for c in cs)):
            return
        self.pause()
        self.props.flush_pending()
        snap = self.begin_transient()  # шаг в истории — только если что-то изменилось
        for c in cs:
            old = c.pop("tr", None) or {}
            if kind is not None:
                k = random.choice([x for x in TRANSITIONS if x != old.get("kind")]) if kind == "random" else kind
                c["tr"] = {"kind": k, "dur": old.get("dur", TR_DEFAULT)}
        self.push_undo(snap)
        self.after_edit()
        if kind is not None and len(cs) == 1:
            self.show_transition(cs[0]["uid"])

    def spread_transition(self, uid):
        """Переход клипа uid — всем клипам главной дорожки."""
        src = self.find(uid)
        if not src or not src.get("tr"):
            return
        self.props.flush_pending()
        self._sync_playhead()
        snap = self.begin_transient()
        for c in self._tr_clips({c["uid"] for c in self.clips}):
            c["tr"] = dict(src["tr"])
        self.push_undo(snap)
        self.after_edit()
        self.toast(f"«{TRANSITIONS[src['tr']['kind']]}» теперь у всех клипов")

    def show_transition(self, uid):
        """Проигрывает только переход клипа, с небольшим запасом до и после."""
        e = next((e for e in self.layout() if e.clip["uid"] == uid), None)
        d = tr_len(e.clip) if e else 0.0
        if not d or not self.ffmpeg:
            return
        self.pause()
        self.playhead = max(0.0, e.start - 0.4)
        self._start_playback(min(self.total(), e.start + d + 0.4))

    def transition_menu(self, menu, uids):
        """Пункты меню «Переход» для клипов uids."""
        kinds = {(c.get("tr") or {}).get("kind") for c in self._tr_clips(uids)}
        cur = kinds.pop() if len(kinds) == 1 else ""  # у клипов разные переходы — ничего не отмечаем

        def add(label, kind):
            menu.add_command(label=("•  " if kind == cur else "    ") + label,
                             command=lambda: self.set_transition(uids, kind))
        add("Без перехода", None)
        add("Случайный", "random")
        menu.add_separator()
        for k, name in TRANSITIONS.items():
            add(name, k)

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

    def remove_media(self, mid, ask=True):
        """Убирает файл из проекта вместе с его клипами; «Отменить» возвращает всё. ask=False — без вопроса
        (клавиша Delete в медиатеке)."""
        if mid not in self.media_order:
            return
        used = any(c["mid"] == mid for c in self.clips) or any(i.get("mid") == mid for i in self.items)
        if ask and used and not messagebox.askyesno(APP, "Файл используется на таймлайне.\n"
                                                         "Убрать его вместе с клипами?", parent=self.root):
            return
        self.checkpoint()
        self.removed_media[mid] = self.media_order.index(mid)
        self.media_order.remove(mid)  # сам файл остаётся в памяти — для «Отменить»
        if used:
            self.clips = [c for c in self.clips if c["mid"] != mid]
            self.items = [i for i in self.items if i.get("mid") != mid]
        if self.library.selected == mid:
            self.library.selected = None
        self.after_edit()
        self.library.render()
        self.schedule_autosave()
        if not ask:
            self.toast(f"«{self.media[mid]['name']}» убран из проекта · Ctrl+Z — вернуть")

    def set_ratio(self, ratio):
        if ratio == self.ratio:
            return
        self.checkpoint()
        self.ratio = ratio
        self.after_edit()

    # --- воспроизведение и перемотка
    def _region(self, a, b, probe_t, layout):
        """Набор клипов в момент probe_t, годный для всего [a, b). Свойства клипов копируются:
        экспорт и воспроизведение в своих потоках не читают живую модель."""
        rg = Region(a, b, [], [], "")
        e = next((e for e in layout if e.start <= probe_t < e.end), None)
        m = self.media.get(e.clip["mid"]) if e else None
        if m:
            c = e.clip
            tm = {"cout": c["out"], "speed": speed_of(c), "rev": is_rev(c), "fade": fade_on(c, a - e.start, b - e.start)}
            if m["hasVideo"]:
                rg.visual.append(Layer("main", m, c["uid"], e.start, c["in"], None, **tm))
                d = tr_len(c)
                if d and probe_t < e.start + d:
                    p = layout[e.index - 1].clip if e.index else None
                    pm = self.media.get(p["mid"]) if p else None
                    rg.tr = (c["tr"]["kind"], d, Layer("main", pm, p["uid"], 0.0, p["in"], None, cout=p["out"],
                                                       speed=speed_of(p), rev=is_rev(p))
                             if pm and pm["hasVideo"] and not fades(p)[1] else None)  # угас — переход из чёрного
            else:
                rg.hint = "♪  " + m["name"]  # звуковой файл на главной дорожке (и с выключенным звуком)
            if audible(m, c):
                rg.sounds.append(Sound(m, c["uid"], e.start, c["in"], c["volume"], **tm))
        text_ok = drawtext_ok(self.ffmpeg)
        for it in sorted((i for i in self.items if i["start"] <= probe_t < item_end(i)), key=lambda i: i["track"]):
            k, m = it["kind"], self.media.get(it.get("mid"))
            tm = {"cout": it["out"], "speed": speed_of(it), "rev": is_rev(it),
                  "fade": fade_on(it, a - it["start"], b - it["start"])}
            if k == "text":
                if text_ok:
                    rg.visual.append(Layer("text", None, it["uid"], it["start"], 0.0, clone(it), fade=tm["fade"]))
            elif k in ("video", "image") and m:
                rg.visual.append(Layer(k, m, it["uid"], it["start"], it["in"], clone(it), **tm))
            if k in ("video", "audio") and m and audible(m, it):
                rg.sounds.append(Sound(m, it["uid"], it["start"], it["in"], it["volume"], **tm))
        if not rg.hint and rg.sounds:
            rg.hint = "♪  " + rg.sounds[0].m["name"]
        return rg

    def rev_len(self, obj, job=None):
        """Самый длинный регион внутри клипа с «Назад», секунды таймлайна. job — (w, h, fps) экспорта,
        None — предпросмотр. Обратный кусок целиком в памяти: у видео он короткий, у звука — 30 с файла."""
        m = self.media.get(obj.get("mid"))
        if not (m and m["hasVideo"] and obj.get("kind", "main") in ("main", "video")):
            return AUDIO_REV_CHUNK / speed_of(obj)
        if job is None:
            return REV_CHUNK_PREVIEW
        w, h, fps = job
        if "kind" in obj:  # видео поверх: размер его слоя, а не кадра (200 % — вчетверо больше памяти)
            lw = even(w * max([obj["w"]] + [k["w"] for k in obj.get("kf") or []]))
            lh = even(lw * m["height"] / max(1, m["width"]))
        else:
            lw, lh = w, h
        return rev_chunk(lw, lh, fps)

    def build_regions(self, t0=0.0, min_len=PREVIEW_MIN_REGION, job=None):
        """Режет таймлайн от t0 до конца на регионы по краям всех клипов. Края главной дорожки и концы
        переходов остаются всегда; край наложения ближе min_len к уже имеющемуся краю пропускается. Клипы с «Назад»
        режутся ещё и внутри (rev_len): такие края добавляются последними и уступают настоящим.
        job — (w, h, fps) экспорта."""
        T = self.total()
        if T - t0 < 1e-6:
            return []
        L = self.layout()
        trs = {e.start + tr_len(e.clip) for e in L if e.clip.get("tr") and e.end - e.start - tr_len(e.clip) > 1e-6}
        edges = sorted({t0, T} | {b for e in L for b in (e.start, e.end) if t0 < b < T} | {b for b in trs if t0 < b < T})
        own = {(i["start"], item_end(i)) for i in self.items}
        for b in sorted({b for i in self.items for b in (i["start"], item_end(i)) if t0 < b < T}):
            j = bisect.bisect_left(edges, b)
            # конец клипа короче min_len не пропускается, если перед ним его же начало: иначе клип пропадёт
            if j < len(edges) and edges[j] - b >= min_len and (b - edges[j - 1] >= min_len
                                                               or (edges[j - 1], b) in own):
                edges.insert(j, b)
        extra = []
        revs = [(e.clip, e.start, e.end) for e in L if is_rev(e.clip)] + \
            [(i, i["start"], item_end(i)) for i in self.items if is_rev(i) and i["kind"] in ("video", "audio")]
        for obj, a, b in revs:
            step = max(self.rev_len(obj, job), min_len, 0.01)
            k = 1
            while a + k * step < b - min_len:
                extra.append(a + k * step)
                k += 1
        # клип с множеством ключевых кадров: каждые KF_CHUNK кадров — новый регион (выражения движения короче)
        extra += [i["start"] + k["t"] for i in self.items if i["kind"] in ANIM_KEYS
                  for k in (i.get("kf") or [])[KF_CHUNK::KF_CHUNK] if 0 < k["t"] < ilen(i)]
        # картинка появляется или гаснет — свой регион: остальной клип идёт обычным, быстрым путём
        spans = [(e.clip, e.start, e.end) for e in L] + [(i, i["start"], item_end(i)) for i in self.items]
        soft = [x for c, a, b in spans if c.get("kind") != "audio"
                for fin, fout in [fades(c)] for x in ([a + fin] if fin else []) + ([b - fout] if fout else [])]
        if job is None:  # в просмотре звук с другой скоростью на каждом крае на миг затихает: там лишнего края не будет
            loud = [(a, b) for c, a, b in spans if speed_of(c) != 1 and self.media.get(c.get("mid"))
                    and audible(self.media[c["mid"]], c)]
            soft = [x for x in soft if not any(a < x < b for a, b in loud)]
        extra += soft
        for x in extra:
            if not t0 < x < T:
                continue
            j = bisect.bisect_left(edges, x)
            if j < len(edges) and edges[j] - x >= min_len and x - edges[j - 1] >= min_len:
                edges.insert(j, x)
        return [self._region(a, b, (a + b) / 2, L) for a, b in zip(edges, edges[1:]) if b - a > 1e-6]

    def composition_at(self, t):
        """Кадр на паузе: набор клипов в момент t."""
        T = self.total()
        ts = clamp(min(t, T - 1e-3), 0.0, max(T, 0.0))
        rg = self._region(ts, ts + 0.04, ts, self.layout())
        rg.pf = self.preview_fps()
        return rg

    def _fps_at(self, t):
        """Частота кадров того, что видно в момент t: клип главной дорожки с видео, иначе верхнее
        видео-наложение; None — если видео там нет."""
        e = self.main_entry_at(t)
        m = self.media.get(e.clip["mid"]) if e else None
        if m and m["hasVideo"]:
            return m["fps"]
        vids = [i for i in self.items if i["kind"] == "video" and i.get("mid") in self.media
                and i["start"] <= t < item_end(i)]
        return self.media[max(vids, key=lambda i: i["track"])["mid"]]["fps"] if vids else None

    def preview_fps(self):
        f = self._fps_at(self.playhead) or 25.0
        while f > 31:
            f /= 2
        return max(10.0, f)

    def play(self):
        """Кнопка «Пуск»: из самого конца начинает сначала."""
        if self.total() <= 0:
            self._update_play_button()
            self.show_still()
            return
        if not self._need_ffmpeg():
            return
        if self.playhead >= self.total() - 0.04:
            self.playhead = 0.0
        self._start_playback()

    def _start_playback(self, t_end=None):
        """С курсора до t_end (None — до конца проекта)."""
        if self._restart_job is not None:  # новая сессия и так берёт текущий размер кадра
            self.root.after_cancel(self._restart_job)
            self._restart_job = None
        self.pv.delete("sel")  # рамка выбранного наложения — только на паузе
        pw, ph = self.pv_size
        regions = self.build_regions(self.playhead)
        self._partial = t_end is not None
        if t_end is not None:
            regions = [r for r in regions if r.t0 < t_end]
        self.player.start(self.playhead, regions, self.total() if t_end is None else t_end, pw, ph,
                          self.preview_fps())
        self._update_play_button()

    def _resume(self):
        """Продолжает воспроизведение с курсора после правки или перемотки; в конце и после показа одного
        перехода — просто стоп."""
        T = self.total()
        if T <= 0 or not self.ffmpeg or self.playhead >= T - 0.04 or self._partial:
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
        d = 1.0 if big else 1.0 / (self._fps_at(self.playhead) or 30.0)
        self.seek(self.playhead + direction * d)

    def peek(self, mid, src_t):
        """Показывает кадр файла, пока тянут край клипа, не двигая курсор."""
        m = self.media.get(mid)
        if m and m["hasVideo"] and self.ffmpeg:
            pw, ph = self.pv_size
            self.grabber.request(m, src_t, pw, ph, live=True)

    def show_still(self):
        if self._still_job is not None:
            self.root.after_cancel(self._still_job)
        self._still_job = self.root.after(15, self._do_still)

    def _do_still(self):
        self._still_job = None
        if self.player.playing:
            return
        self._draw_pv_selection()
        rg = self.composition_at(self.playhead)
        if not rg.visual:  # картинки нет: чёрный кадр и подпись («♪  имя», если что-то звучит)
            self.grabber.cancel()
            self.show_frame(None, 0, 0)
            if self.total() <= 0:
                self._set_hint("Нажмите «Импорт» или перетащите видео в окно" if not self.media_order
                               else "Добавьте видео на таймлайн: «+» в медиатеке")
            else:
                self._set_hint(rg.hint)
            return
        if not self.ffmpeg:
            self.grabber.cancel()
            return
        pw, ph = self.pv_size
        if rg.simple:  # только главная дорожка — кадр прямо из файла, как раньше
            ly = rg.visual[0]
            self.grabber.request(ly.m, rg.src(ly), pw, ph)
        else:
            ff, td = self.ffmpeg, self.text_dir
            self.grabber.request_fn(("c", rg.key(), pw, ph), lambda: extract_composite(ff, rg, pw, ph, td), pw, ph)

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
        self.pv_box = (cx - pw / 2, cy - ph / 2, pw, ph)
        if (pw, ph) != self.pv_size:
            self.pv_size = (pw, ph)
            if not self.player.playing:
                self.show_still()
            else:  # окно изменили во время воспроизведения — перезапускаем с новым размером кадра
                if self._restart_job is not None:
                    self.root.after_cancel(self._restart_job)
                self._restart_job = self.root.after(250, self._restart_playback)
        self._draw_pv_selection()

    # --- наложения на кадре: рамка выбранного и перетаскивание мышью
    def _pv_t(self):
        """Момент, кадр которого показан на паузе (как в composition_at)."""
        T = self.total()
        return clamp(min(self.playhead, T - 1e-3), 0.0, max(T, 0.0))

    def _pv_item_box(self, it):
        """Прямоугольник наложения на холсте предпросмотра (x0, y0, x1, y1); None — его не видно."""
        ox, oy, pw, ph = self.pv_box
        v = kf_at(it, self._pv_t() - it["start"])  # с ключевыми кадрами — где клип в этот момент
        cx, cy = ox + v["x"] * pw, oy + v["y"] * ph
        if it["kind"] == "text":
            text = str(it.get("text") or "").replace("\r\n", "\n").replace("\r", "\n").rstrip("\n")
            if not text.strip() or not drawtext_ok(self.ffmpeg):
                return None
            fs = max(4, int(round(v["size"] * ph)))
            ref = kf_fs_ref(it, ph) if it.get("kf") else fs  # обводка и промежуток строк — как в drawtext_args
            key = (it.get("font"), fs)
            f = self._tk_fonts.get(key)
            if f is None:
                if len(self._tk_fonts) > 64:
                    self._tk_fonts.clear()
                _label, _file, family, weight = FONTS.get(it.get("font"), FONTS["segoeuib"])
                f = self._tk_fonts[key] = tkfont.Font(self.root, family=family, size=-fs, weight=weight)
            lines = text.split("\n")
            tw = max(f.measure(line) for line in lines)
            th = f.metrics("linespace") * len(lines) + round(ref * 0.1) * (len(lines) - 1)
            if it.get("outline"):
                b = 2 * max(1, round(ref / 14))
                tw, th = tw + b, th + b
            return cx - tw / 2, cy - th / 2, cx + tw / 2, cy + th / 2
        m = self.media.get(it.get("mid"))
        if not m:
            return None
        wp = v["w"] * pw
        hp = wp * m["height"] / max(1, m["width"])
        return cx - wp / 2, cy - hp / 2, cx + wp / 2, cy + hp / 2

    def _pv_sel_box(self):
        """Рамка единственного выбранного наложения, если оно видно в кадре на паузе."""
        if self.player.playing or self.pv_box is None or len(self.selection) != 1:
            return None
        it = self.find(next(iter(self.selection)))
        if it is None or it.get("kind") not in ("video", "image", "text"):
            return None
        t = self._pv_t()
        if not it["start"] <= t < item_end(it):
            return None
        return self._pv_item_box(it)

    def _draw_pv_selection(self):
        self.pv.delete("sel")
        box = self._pv_sel_box()
        if box:
            self.pv.create_rectangle(*box, outline=C["accent"], width=px(2), tags="sel")
            self.pv.tag_raise("sel")

    def _pv_press(self, ev):
        self.pv.focus_set()
        self.pv_drag = None
        if self.player.playing:
            self.toggle_play()
            return
        hit = None
        sb = self._pv_sel_box()
        if sb and sb[0] <= ev.x <= sb[2] and sb[1] <= ev.y <= sb[3]:  # выбранное — даже под другим клипом
            hit = self.find(next(iter(self.selection)))
        elif self.pv_box is not None:
            t = self._pv_t()
            visible = [i for i in self.items if i["kind"] in ("video", "image", "text")
                       and i["start"] <= t < item_end(i)]
            for it in sorted(visible, key=lambda i: -i["track"]):  # сверху вниз
                b = self._pv_item_box(it)
                if b and b[0] <= ev.x <= b[2] and b[1] <= ev.y <= b[3]:
                    hit = it
                    break
        if hit is not None:
            if self.selection != {hit["uid"]}:
                self.select([hit["uid"]])
            self.props.flush_pending()  # набранный текст — своим шагом, раньше перетаскивания
            u = self._pv_t() - hit["start"]
            v = kf_at(hit, u)
            self.pv_drag = {"uid": hit["uid"], "x0": ev.x, "y0": ev.y, "orig": (v["x"], v["y"]), "u": u,
                            "moved": False, "snap": self.begin_transient()}
        elif any(i["uid"] in self.selection for i in self.items):
            self.select([])
        else:
            self.toggle_play()

    def _pv_motion(self, ev):
        d = self.pv_drag
        it = self.find(d["uid"]) if d else None
        if it is None or self.pv_box is None:
            return
        dx, dy = ev.x - d["x0"], ev.y - d["y0"]
        if not d["moved"]:
            if abs(dx) + abs(dy) <= px(3):  # простой щелчок не сдвигает наложение
                return
            d["moved"] = True
        _ox, _oy, pw, ph = self.pv_box
        x, y = clamp(d["orig"][0] + dx / pw, -0.5, 1.5), clamp(d["orig"][1] + dy / ph, -0.5, 1.5)
        if it.get("kf"):  # движется: положение — в ключевой кадр под курсором (если его нет, он появляется)
            kf_set(it, d["u"], x=x, y=y)
            self.timeline.redraw()
        else:
            it["x"], it["y"] = x, y
        self._draw_pv_selection()
        self.show_still()

    def _pv_release(self, _ev):
        d, self.pv_drag = self.pv_drag, None
        if d and d["moved"]:
            self.commit_transient(d["snap"])  # шаг в истории — только если что-то сдвинулось

    def _pv_hover(self, ev):
        b = self._pv_sel_box()
        cur = "fleur" if b and b[0] <= ev.x <= b[2] and b[1] <= ev.y <= b[3] else ""
        if str(self.pv.cget("cursor")) != cur:
            self.pv.configure(cursor=cur)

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
        self.props.on_playhead()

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
            if info.get("image"):  # картинке нужна только миниатюра в медиатеке
                self.post(self._set_lib_img, mid, extract_frame(ff, info, 0.0, self.library.TW, self.library.TH))
            elif info["hasVideo"]:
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
        res = filedialog.askopenfilenames(parent=self.root, title="Импорт файлов", filetypes=VIDEO_TYPES,
                                          initialdir=existing_dir(self.settings.get("lastMediaDir")) or videos_dir())
        paths = list(self.root.tk.splitlist(res)) if res else []
        if paths:
            self.settings.set("lastMediaDir", os.path.dirname(paths[0]))
            self.import_paths(paths)

    def import_paths(self, paths, index=None, to_timeline=None, target=None):
        """to_timeline=False — только в медиатеку; target=(строка, время, индекс) — туда, куда бросили;
        to_timeline=True — как раньше, прямо на главную дорожку; None — на таймлайн, только если проект пуст."""
        if not self._need_ffmpeg():
            return
        if self._loading:  # проект ещё открывается — добавим файлы, когда он загрузится
            self._pending_imports.append((list(paths), index, to_timeline, target))
            self.toast("Файлы добавятся, когда откроется проект", 2500)
            return
        if to_timeline is None and target is None and not self.clips and not self.items:
            target = ("main", 0.0, None)  # пустой проект: видео встык, картинки и звук — с самого начала
        elif to_timeline is False:
            target = None
        gen = self._load_gen
        self.toast(f"Открываем файлы: {len(paths)}…", 1500)
        self.run_bg(lambda: [(p, *self._probe_safe(p)) for p in paths],
                    done=lambda res: self._imported(res, to_timeline, index, target, gen))

    def _imported(self, res, to_timeline, index, target, gen=None):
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
        if ok and target is not None:
            row, t, idx = target
            self.place_media(ok, row, t, idx)
        elif ok and to_timeline:  # одна запись в истории на весь импорт
            pics = [mid for mid in ok if self.media[mid].get("image")]
            rest = [mid for mid in ok if mid not in pics]
            self.props.flush_pending()
            snap = self.begin_transient()
            self.add_to_timeline(rest, index, checkpoint=False)
            if pics:
                self.place_media(pics, "main", self.playhead, checkpoint=False)
            self.push_undo(snap)  # запись только если что-то добавилось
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
            self.import_paths(files, target=self.timeline.drop_point(x, y))
        else:
            self.import_paths(files)

    # --- проект
    def project_data(self):
        order = [mid for mid in self.media_order if mid in self.media]
        for c in self.clips + self.items:  # файлы, убранные из медиатеки, но оставшиеся в истории
            if c.get("mid") in self.media and c["mid"] not in order:
                order.append(c["mid"])
        index = {mid: i for i, mid in enumerate(order)}
        return {
            "app": APP, "v": 3, "name": self.name, "ratio": self.ratio, "path": self.project_path,
            "playhead": round(self.playhead, 3),
            "media": [self.media[mid]["path"] for mid in order],
            "library": [mid in self.media_order for mid in order],
            "clips": [dict({"m": index[c["mid"]], "in": round(c["in"], 4), "out": round(c["out"], 4),
                            "volume": c["volume"], "muted": c["muted"]}, **self._speed_data(c), **self._fade_data(c),
                           **({"tr": c["tr"]} if c.get("tr") else {}))
                      for c in self.clips if c["mid"] in index],
            "items": [self._item_data(it, index) for it in self.items
                      if it["kind"] == "text" or it.get("mid") in index],
        }

    @staticmethod
    def _speed_data(c):
        """Скорость и «Назад» для файла проекта — только если они не обычные (файл версии 3)."""
        d = {}
        if speed_of(c) != 1:
            d["speed"] = speed_of(c)
        if is_rev(c):
            d["rev"] = True
        return d

    @staticmethod
    def _parse_speed(d):
        """(скорость, «Назад») из записи файла проекта; в файлах версий 1 и 2 их нет — 1× и вперёд."""
        return clamp(to_float(d.get("speed"), 1.0), 0.25, 4.0), bool(d.get("rev"))

    @staticmethod
    def _fade_data(c):
        """Появление и затухание для файла проекта — только если они есть."""
        return {k: round(c[k], 2) for k in ("fin", "fout") if c.get(k)}

    @staticmethod
    def _parse_fades(d):
        got = {k: clamp(to_float(d.get(k)), 0.0, FADE_MAX) for k in ("fin", "fout")}
        return {k: v for k, v in got.items() if v > 0}

    @staticmethod
    def _parse_tr(d):
        """Переход из записи файла проекта: {"tr": {"kind", "dur"}} или {} (его нет или запись испорчена)."""
        tr = d.get("tr")
        if not isinstance(tr, dict) or not isinstance(tr.get("kind"), str) or tr["kind"] not in TRANSITIONS:
            return {}
        return {"tr": {"kind": tr["kind"], "dur": clamp(to_float(tr.get("dur"), TR_DEFAULT), TR_MIN, TR_MAX)}}

    @staticmethod
    def _item_data(it, index):
        """Клип свободной дорожки для файла проекта: только ключи его вида."""
        k = it["kind"]
        d = {"kind": k, "track": it["track"], "start": round(it["start"], 4), "in": round(it["in"], 4),
             "out": round(it["out"], 4), **App._fade_data(it)}
        if k != "text":
            d["m"] = index[it["mid"]]
        if k in ("video", "audio"):
            d.update(volume=it["volume"], muted=it["muted"], **App._speed_data(it))
        if k != "audio":
            d.update(x=round(it["x"], 4), y=round(it["y"], 4))
        if k in ("video", "image"):
            d["w"] = round(it["w"], 4)
        if k == "text":
            d.update(text=it["text"], font=it["font"], size=round(it["size"], 4), color=it["color"],
                     outline=it["outline"])
        if k in ANIM_KEYS and it.get("kf"):  # файл версии 3
            d["kf"] = [{q: round(p[q], 4) for q in ("t",) + ANIM_KEYS[k]} for p in it["kf"]]
        return d

    @staticmethod
    def _parse_kf(raw, it):
        """Ключевые кадры из файла проекта (до 500); испорченные записи пропускаются, без них клип стоит на месте."""
        if not isinstance(raw, list):
            return []
        lim = {"x": (-0.5, 1.5), "y": (-0.5, 1.5), "w": (0.05, 2.0), "size": (0.02, 0.4)}
        out = []
        for q in raw[:500]:
            t = to_float(q.get("t"), None) if isinstance(q, dict) else None
            if t is None:
                continue
            k = {"t": clamp(t, -24 * 3600.0, 24 * 3600.0)}
            for key in ANIM_KEYS[it["kind"]]:
                k[key] = clamp(to_float(q.get(key), it[key]), *lim[key])
            out.append(k)
        out.sort(key=lambda k: k["t"])
        kf = []
        for k in out:
            if not kf or k["t"] - kf[-1]["t"] >= 0.001:
                kf.append(k)
        return kf

    def _parse_item(self, d, idx_to_mid):
        """Клип свободной дорожки из файла проекта; None — запись испорчена или файла нет."""
        try:
            kind, track = d["kind"], d["track"]
            if kind not in ("video", "image", "text", "audio"):
                return None
            if not isinstance(track, int) or isinstance(track, bool) or track == 0:
                return None
            # начало не дальше суток: одно испорченное число не делает проект бесконечным
            it = {"uid": new_uid(), "kind": kind, "track": track,
                  "start": clamp(to_float(d.get("start")), 0.0, 24 * 3600.0)}
            m = None
            if kind != "text":
                ref = d["m"]
                if not isinstance(ref, int) or isinstance(ref, bool) or ref not in idx_to_mid:
                    return None  # пропавший файл уже в списке «не найдены» — сработает резервная копия
                it["mid"] = idx_to_mid[ref]
                m = self.media[it["mid"]]
                if m.get("image"):  # вид определяет сам файл
                    kind = "image"
                elif kind == "image":
                    kind = "video"
                if (kind == "audio" and not m["hasAudio"]) or (kind in ("video", "image") and not m["hasVideo"]):
                    return None
                it["kind"] = kind
            if (track > 0) != (group(it) == "v"):
                return None
            if kind in ("video", "audio"):
                dur = m["duration"]
                a = clamp(to_float(d.get("in")), 0.0, dur)
                b = clamp(to_float(d.get("out"), dur), 0.0, dur)
                speed, rev = self._parse_speed(d)
                if (b - a) / speed < MIN_CLIP / 2:
                    return None
                it.update({"in": a, "out": b, "volume": clamp(to_float(d.get("volume"), 1.0), 0.0, 2.0),
                           "muted": bool(d.get("muted")), "speed": speed, "rev": rev})
            else:
                n = to_float(d.get("out"), STILL_DEFAULT if kind == "image" else TEXT_DEFAULT) - to_float(d.get("in"))
                it.update({"in": 0.0, "out": clamp(n, MIN_CLIP / 2, MAX_STILL)})
            if kind != "audio":
                it["x"] = clamp(to_float(d.get("x"), 0.5), -0.5, 1.5)
                it["y"] = clamp(to_float(d.get("y"), 0.5), -0.5, 1.5)
            if kind in ("video", "image"):
                it["w"] = clamp(to_float(d.get("w"), 0.5), 0.05, 2.0)
            if kind == "text":
                color, font, text = d.get("color"), d.get("font"), d.get("text")
                text = "Текст" if text is None else text if isinstance(text, str) else str(text)
                # одиночная половинка суррогатной пары из JSON не записывается в UTF-8 — заменяем её на «?»
                it.update({"text": text[:TEXT_MAX].encode("utf-8", "replace").decode("utf-8"),
                           "font": font if isinstance(font, str) and font in FONTS else "segoeuib",
                           "size": clamp(to_float(d.get("size"), 0.1), 0.02, 0.4),
                           "color": color if isinstance(color, str) and re.fullmatch(r"#[0-9a-fA-F]{6}", color)
                           else "#ffffff",
                           "outline": bool(d.get("outline", True))})
            if kind in ANIM_KEYS:
                kf = self._parse_kf(d.get("kf"), it)
                if kf:
                    it["kf"] = kf
            it.update(self._parse_fades(d))
            return it
        except (KeyError, TypeError, ValueError, AttributeError):
            return None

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
        if not self.clips and not self.items and not self.media_order:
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
            isinstance(data.get("items", []), list) and \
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
            self.removed_media.clear()
            self.clips = []
            self.items = []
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
                speed, rev = self._parse_speed(c)
                if (b - a) / speed < MIN_CLIP / 2:
                    continue
                self.clips.append({"uid": new_uid(), "mid": mid, "in": a, "out": b,
                                   "volume": clamp(to_float(c.get("volume"), 1.0), 0.0, 2.0),
                                   "muted": bool(c.get("muted")), "speed": speed, "rev": rev, **self._parse_fades(c),
                                   **(self._parse_tr(c) if self.media[mid]["hasVideo"] else {})})
            for d in data.get("items") or []:  # в файле версии 1 их нет
                it = self._parse_item(d, idx_to_mid)
                if it is not None:
                    self.items.append(it)
            self.fix_overlaps()
            self.normalize_tracks()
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
            elif restored and (self.clips or self.items):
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
        self.removed_media.clear()
        self.clips = []
        self.items = []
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
        if self.total() <= 0:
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
            m.add_command(label="Импорт файлов…", accelerator="Ctrl+I", command=self.import_dialog)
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
    VK = {83: "S", 81: "Q", 87: "W", 77: "M", 68: "D", 90: "Z", 89: "Y", 65: "A", 69: "E", 73: "I", 79: "O",
          84: "T", 75: "K", 74: "J"}

    def _click_focus(self, ev):
        """Щелчок мимо поля ввода (ползунок, полоса прокрутки) снимает с него фокус,
        иначе Пробел и буквы продолжат печататься в название проекта или в текст."""
        try:
            if self.root.grab_current() is not None:  # открыто окно экспорта — фокус не трогаем
                return
            f = self.root.focus_get()
            w = ev.widget
            if isinstance(f, (tk.Entry, tk.Text, tk.Scale)) and isinstance(w, tk.Misc) and w is not f \
                    and not isinstance(w, (tk.Entry, tk.Text)) and f.winfo_toplevel() is self.root \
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
        if self.timeline.drag or self.library.drag or self.props.pressed or self.pv_drag:
            return None  # во время перетаскивания правки с клавиатуры испортят клипы и историю
        if isinstance(w, (tk.Entry, tk.Text)):  # Escape уводит фокус, и набранный текст сохраняется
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
        elif letter == "J":
            self.join()
        elif letter == "Q":
            self.trim_start()
        elif letter == "W":
            self.trim_end()
        elif letter == "M":
            self.toggle_mute()
        elif letter == "T":
            self.add_text()
        elif letter == "K":
            self.add_keyframe()
        elif ks in ("Delete", "BackSpace"):
            if w is self.library.canvas and self.library.selected in self.media_order:
                self.remove_media(self.library.selected, ask=False)  # выбран файл в медиатеке
            else:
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
        self.props.flush_pending()  # текст, набранный перед самым закрытием, тоже сохраняется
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
