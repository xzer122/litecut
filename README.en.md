# LiteCut

[Русский](README.md) | **English**

A simple, lightweight video cutter in the spirit of Clipchamp, without AI features or clutter.
The whole program is one file, `LiteCut.exe` (built from `litecut.py`, about 200 KB of source
code). The only thing it needs is ffmpeg; no third-party libraries are required.

The interface is in Russian. Button names are given below in Russian with a translation.

## Getting started

The easiest way is to double-click `LiteCut.exe` (about 10 MB, no Python needed). You can move it
to any folder or to another computer. On first launch Windows may show a SmartScreen warning
because the program is not digitally signed: click "More info", then "Run anyway".

To run from source instead, double-click `LiteCut.bat` or run:

```powershell
python litecut.py
```

ffmpeg is not bundled because it weighs about 200 MB. If ffmpeg is not installed, a yellow bar
with the «Установить ffmpeg» (Install ffmpeg) button appears at the top of the window. It installs
ffmpeg with winget. To do the same by hand:

```powershell
winget install -e --id Gyan.FFmpeg.Essentials
```

You can also skip the installation: put `ffmpeg.exe` and `ffprobe.exe` next to `LiteCut.exe`.

## Building the exe

After changing `litecut.py`, rebuild the exe like this (requires PyInstaller,
`python -m pip install pyinstaller`):

```powershell
python build_exe.py
```

The new `LiteCut.exe` appears in the project folder.

## Features

- **Import**: the «Импорт» (Import) button, or drag files from Explorer into the window. A file
  dropped on the timeline lands exactly where you drop it.
- **Preview with sound**: the picture follows the audio precisely. When paused, the exact frame
  under the playhead is shown.
- **Timeline**: frame thumbnails and audio waveform, zoom, scrolling, snapping to clip edges.
- **Split** a clip at the playhead (S).
- **Join** split parts back (J, the «Склеить» button): neighbouring parts of one clip with nothing cut
  out between them become a single clip again. It joins the latest cut or the one at the playhead;
  with several clips selected, every cut between them.
- **Trim** a clip: drag its edge with the mouse, or press Q (remove the part before the playhead)
  and W (remove the part after the playhead). Trimmed parts come back the same way: drag the edge
  back. To extend a clip to the left, bring its start to the left border of the window and hold:
  the clip keeps growing while the file has more to show.
- **Reorder** clips by dragging, **duplicate** (Ctrl+D), **delete** (Delete).
  Gaps between clips close automatically.
- **Volume** per clip from 0 to 200 %, and mute (M).
- **Overlay tracks** (up to 4): pictures (PNG, JPG, BMP, WEBP, GIF, TIFF) and videos on top of the
  main video. Drag a file from the media library onto the strip above the main track, or choose
  «Наложить поверх видео» (Overlay on video) in the library menu. A picture added with the "+"
  button always goes on top of the video.
- **Audio tracks** (up to 3): music and sounds below the main video, mixed with its sound.
  An audio file from the media library always goes to an audio track.
- **Text**: the «Текст» (Text) button or the T key. Font, size, colour and outline are set in the
  panel on the right.
- **Position in the frame**: drag a picture, video or text with the mouse right on the preview;
  set its size with the «Размер» (Size) slider in the panel on the right.
- **Speed** from 0.25× to 4×: the «Скорость» (Speed) slider in the panel on the right, for main
  track clips, overlay videos and audio. The clip gets longer or shorter on the timeline; the
  pitch of the sound stays the same.
- **Reverse**: the «Назад» (Reverse) checkbox in the same place plays the clip backwards, sound
  included.
- **Motion (keyframes)**: a picture, overlay video or text can travel across the frame and change
  size. 1) Put the playhead where the motion starts and press «◆ Ключевой кадр» (Keyframe) or K.
  2) Move the playhead to another moment. 3) Drag the clip on the preview or change «Размер»
  (Size): the second keyframe is added by itself, and the clip moves from one point to the other.
  The diamonds on the clip in the timeline are its keyframes: click a diamond to put the playhead
  on it; «✕» in the panel removes that keyframe.
- **Fade in and fade out**: the sliders «Появление» (Fade in) and «Затухание» (Fade out)
  in the panel on the right, from 0 to 3 seconds. A main track clip comes out of black and goes into
  black; pictures, overlay videos and text gradually appear and disappear. The sound rises and falls
  with the picture; music on a separate track has the same sliders. Slanted corners on the clip in
  the timeline show its fades.
- **Transitions**, 18 of them: the calm «Плавная смена» (Crossfade) and «Через чёрный» (Through
  black), and 16 in the spirit of old PowerPoint: blinds, checkerboard, comb, random bars, dissolve,
  clock, wheel, diamond, push, doors, cube, flip, newsflash, vortex, fly away and bounce.
  Select a main track clip and open the list under «Переход» (Transition) in the panel on
  the right, or right-click the clip → «Переход…». The transition plays at the start of that clip
  for 0.2 to 3 seconds: the previous clip freezes on its last frame, and the video length and the
  sound do not change. There is also «Случайный» (Random) and «Применить ко всем клипам» (Apply to
  all clips).
- **Aspect ratio**: 16:9, 9:16, 1:1, 4:3 or "same as the video". Video of a different shape is
  fitted with black bars.
- **Undo / redo** (Ctrl+Z / Ctrl+Y), up to 200 steps.
- **Export** to MP4 (H.264 + AAC): resolution from 480p to 4K or the original, three quality
  levels, choice of frame rate. Audio stays in sync with the picture at every clip boundary.
- **Fast export without re-encoding**: the video is copied with no quality loss and many times
  faster. Each clip starts at the nearest keyframe, so it may begin slightly earlier (usually a
  fraction of a second for phone videos). Volume and mute still work; aspect ratio and resolution
  stay as in the source. Available when all clips come from videos of the same format, the
  project has no extra tracks (overlays, text, audio) or transitions, and no clip has a changed
  speed, «Назад» (Reverse) turned on, or a fade.
- **Compress to 20 MB** (the «Сжать до 20 МБ» button in the export window): makes a file that
  fits Discord's free upload limit (20 MB). Resolution and quality are chosen automatically from
  the video length, and the file comes out under 20 MB. Videos longer than 14:48 do not fit
  properly: the button warns you, and «Похуй, гойда» ("whatever, go") compresses anyway — small
  and blurry, and a very long video may still come out over 20 MB.
- **Projects**: «Проект → Сохранить» (Project → Save) creates a `.lcut` file. Your work is also
  saved automatically and restored on the next launch. If a source file goes missing, the previous
  version of the project is kept in `%LOCALAPPDATA%\LiteCut\восстановление-….lcut`. A project
  saved by version 1.4 also opens in older versions: in 1.3 without fades and the two new
  transitions, in 1.2 without any transitions, in 1.1 also without speed, reverse and motion.
- If you open the program a second time, it asks whether you want a second window. Autosave is
  off in the second window so it cannot overwrite the work in the first one.

## Keyboard shortcuts

Letter keys also work with the Russian keyboard layout.

| Key | Action |
|---|---|
| Space | play / pause |
| S | split |
| J | join the split parts back |
| Q / W | trim the start / end up to the playhead |
| Delete | delete the selected clips; in the media library, remove the file from the project |
| Ctrl+D | duplicate |
| M | mute / unmute the clip |
| T | add text |
| K | keyframe for the selected picture, overlay video or text |
| ← / → | one frame back / forward (with Shift: 1 second) |
| Home / End | go to the start / end |
| Ctrl+Z / Ctrl+Y | undo / redo |
| Ctrl+wheel, + / − | timeline zoom; `\` fits the whole timeline |
| Ctrl+A | select all clips |
| Ctrl+I / Ctrl+E | import / export |
| Ctrl+S / Ctrl+O | save / open a project |

Ctrl-click or Shift-click adds a clip to the selection. Right-click a clip to open its menu.

## Where files are stored

- Autosave, settings and log: `%LOCALAPPDATA%\LiteCut\`
  (`autosave.lcut`, `settings.json`, `litecut.log`).
- Exported videos go to the "Videos" folder by default.
- The program never modifies your source files.
