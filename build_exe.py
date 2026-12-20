"""Сборка LiteCut.exe (один файл, без консоли).

Запуск:  python build_exe.py
Нужен PyInstaller:  python -m pip install pyinstaller
Готовый LiteCut.exe появится рядом с этим файлом. ffmpeg в exe не входит (он весит ~200 МБ):
программа найдёт установленный ffmpeg или ffmpeg.exe/ffprobe.exe, положенные рядом с exe.
"""
import os
import shutil
import re
import struct
import subprocess
import sys
import tempfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "litecut.py")
ACCENT, WHITE = (0x7C, 0x5C, 0xFF), (0xFF, 0xFF, 0xFF)


def render(size, ss=4):
    """Значок как в окне программы: фиолетовый скруглённый квадрат с белым треугольником, со сглаживанием."""
    r = size * 0.22
    rows = []
    for y in range(size):
        row = bytearray([0])  # PNG: фильтр строки «нет»
        for x in range(size):
            n = cr = cg = cb = 0
            for sy in range(ss):
                py = y + (sy + 0.5) / ss
                for sx in range(ss):
                    px = x + (sx + 0.5) / ss
                    cx = min(max(px, r), size - r)
                    cy = min(max(py, r), size - r)
                    if (px - cx) ** 2 + (py - cy) ** 2 > r * r:
                        continue
                    tri = size * 0.36 <= px <= size * 0.72 and abs(py - size / 2) <= (size * 0.72 - px) * 0.62
                    c = WHITE if tri else ACCENT
                    n += 1
                    cr += c[0]
                    cg += c[1]
                    cb += c[2]
            if n:
                row += bytes((cr // n, cg // n, cb // n, 255 * n // (ss * ss)))
            else:
                row += b"\0\0\0\0"
        rows.append(bytes(row))
    return png(size, size, b"".join(rows))


def png(w, h, raw):
    def chunk(kind, data):
        return struct.pack(">I", len(data)) + kind + data + struct.pack(">I", zlib.crc32(kind + data) & 0xFFFFFFFF)
    return (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 6, 0, 0, 0))
            + chunk(b"IDAT", zlib.compress(raw, 9)) + chunk(b"IEND", b""))


def write_ico(path, sizes=(16, 20, 24, 32, 40, 48, 64, 128, 256)):
    images = [render(s) for s in sizes]
    head = struct.pack("<HHH", 0, 1, len(sizes))
    offset = len(head) + 16 * len(sizes)
    entries = b""
    for s, data in zip(sizes, images):
        entries += struct.pack("<BBBBHHII", s % 256, s % 256, 0, 0, 1, 32, len(data), offset)
        offset += len(data)
    with open(path, "wb") as f:
        f.write(head + entries + b"".join(images))


def write_version(path):
    src = open(SRC, encoding="utf-8").read()
    ver = re.search(r'^VERSION = "([\d.]+)"', src, re.M).group(1)
    t = tuple((list(map(int, ver.split("."))) + [0, 0, 0, 0])[:4])
    text = f"""VSVersionInfo(
  ffi=FixedFileInfo(filevers={t}, prodvers={t}, mask=0x3f, flags=0x0, OS=0x40004, fileType=0x1, subtype=0x0, date=(0, 0)),
  kids=[
    StringFileInfo([StringTable('041904B0', [
      StringStruct('FileDescription', 'LiteCut — простая нарезка видео'),
      StringStruct('ProductName', 'LiteCut'),
      StringStruct('FileVersion', '{ver}'),
      StringStruct('ProductVersion', '{ver}'),
      StringStruct('InternalName', 'LiteCut'),
      StringStruct('OriginalFilename', 'LiteCut.exe')])]),
    VarFileInfo([VarStruct('Translation', [0x0419, 1200])])
  ]
)
"""
    with open(path, "w", encoding="utf-8") as f:
        f.write(text)


def main():
    try:
        import PyInstaller  # noqa: F401
    except ImportError:
        sys.exit("Нужен PyInstaller:  python -m pip install pyinstaller")
    work = tempfile.mkdtemp(prefix="litecut-build-")
    ico = os.path.join(work, "litecut.ico")
    ver = os.path.join(work, "version.txt")
    write_ico(ico)
    write_version(ver)
    cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--onefile", "--windowed",
           "--name", "LiteCut", "--icon", ico, "--version-file", ver,
           "--distpath", HERE, "--workpath", os.path.join(work, "build"), "--specpath", work,
           # модули стандартной библиотеки, которые программе не нужны
           "--exclude-module", "unittest", "--exclude-module", "pydoc", "--exclude-module", "doctest",
           "--exclude-module", "lib2to3", "--exclude-module", "sqlite3", "--exclude-module", "xmlrpc",
           SRC]
    print(" ".join(cmd))
    try:
        subprocess.run(cmd, check=True)
    finally:
        shutil.rmtree(work, ignore_errors=True)  # промежуточные файлы PyInstaller больше не нужны
    exe = os.path.join(HERE, "LiteCut.exe")
    print(f"\nГотово: {exe}  ({os.path.getsize(exe) / 1048576:.1f} МБ)")


if __name__ == "__main__":
    main()
