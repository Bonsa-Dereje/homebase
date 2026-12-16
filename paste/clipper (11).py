#!/usr/bin/env python3
"""Clipper: browse a Jellyfin media library, copy subtitles, cut clips, and reframe them on whoever is talking.

The server and the clipping use only the standard library. The reframe step (YOLO face detection and
mouth tracking) needs extra packages; the site tells you what is missing the first time you press Reframe.
Renders, YouTube downloads, zips and posted shorts go to /mnt/boni/clipper when that drive is mounted.
Optional: pip install faster-whisper  (transcribes episodes that only have picture subtitles, and rescues YouTube clips
whose subtitles do not cover them).

The Animator page (animated faceless shorts) needs, once:
  sudo apt install libcairo2-dev libpango1.0-dev pkg-config ffmpeg
  pip install manim ddgs pillow            (Manim renders, ddgs finds pictures)
  Docker, with Clipper's user allowed to use it: sudo usermod -aG docker $USER   (Clipper pulls and starts Kokoro itself)
  rem.it running (python3 remit.py), or pip install rembg   (background removal)
  animator_channels.json next to this script; your own fonts (.ttf/.otf) in <drive>/clipper/animator/fonts
  GROQ_API_KEY=... in grok_key.txt (Groq writes the scripts)
Optional settings in grok_key.txt: GROQ_MODEL, KOKORO_URL, KOKORO_IMAGE (e.g. the -gpu image), REMIT_URL, PUBLIC_URL."""

import argparse
import ast
import base64
import bisect
import collections
import colorsys
import hashlib
import hmac
import html
import http.client
import importlib.util
import json
import math
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import random
import tempfile
import threading
import time
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, urlparse

APP_DIR = Path(__file__).resolve().parent
CONFIG_FILE = APP_DIR / "config.json"
STATE_FILE = APP_DIR / "clipper_state.json"   # daily batch, used lines, clip queue
SUB_CACHE_DIR = APP_DIR / "subcache"          # extracted subtitles, so embedded tracks are read once
MODELS_DIR = APP_DIR / "models"               # YOLO face weights and the landmark model, downloaded once
ANALYSIS_DIR = APP_DIR / "analysis"           # per-clip face / speaker / camera data for the reframe step


# ---------------------------------------------------------------- log (the page's console shows the newest lines)

LOGS = collections.deque(maxlen=400)
LOG_SEQ = [0]


def log(*parts, **_):
    line = " ".join(str(p) for p in parts)
    LOG_SEQ[0] += 1
    LOGS.append((LOG_SEQ[0], time.strftime("%H:%M:%S"), line))
    print(line, flush=True)


# ---------------------------------------------------------------- storage (the boni drive)
# Everything big (renders, YouTube downloads, zips, posted shorts, re-edit imports) is saved in <drive>/clipper.
# The drive is mounted by a script at boot, so Clipper waits for it for a while before giving up. If it never shows
# up, files go next to this script as before, and the page says so. If the drive goes away while Clipper runs,
# nothing is written (it would land on the system disk under the empty mount point) until it is back.

DRIVE = Path(os.environ.get("CLIPPER_DRIVE", "/mnt/boni"))
DRIVE_WAIT = int(os.environ.get("CLIPPER_DRIVE_WAIT", "120"))   # seconds to wait for the automount at start


def drive_mounted():
    try:
        return os.path.ismount(DRIVE)
    except OSError:
        return False


def pick_storage():
    if DRIVE.is_dir() and not drive_mounted():
        log(f"Waiting up to {DRIVE_WAIT}s for {DRIVE} to be mounted...")
        for _ in range(DRIVE_WAIT):
            time.sleep(1)
            if drive_mounted():
                break
    if not drive_mounted():
        return APP_DIR, False, f"{DRIVE} is not mounted, so files are saved next to the script."
    root = DRIVE / "clipper"
    try:
        root.mkdir(exist_ok=True)
        test = root / f".write-test-{os.getpid()}"
        test.write_bytes(b"ok")
        test.unlink()
    except OSError as e:
        return APP_DIR, False, f"{DRIVE} is mounted but Clipper cannot write to it ({e}), so files are saved next to the script."
    return root, True, ""


STORE_ROOT, ON_DRIVE, STORE_NOTE = pick_storage()
if ON_DRIVE:
    CLIPS_DIR, ZIPS_DIR, PODCAST_DIR = STORE_ROOT / "renders", STORE_ROOT / "zips", STORE_ROOT / "youtube"
else:
    CLIPS_DIR, ZIPS_DIR, PODCAST_DIR = APP_DIR / "clips", APP_DIR / "clips" / "zips", APP_DIR / "podcasts"
POST_DIR = STORE_ROOT / "post"        # shorts marked Post (green) are linked here, ready for YouTube
REDIT_DIR = STORE_ROOT / "reedit"     # zips dropped on the Re-edit page are unpacked here
ANIM_DIR = STORE_ROOT / "animator"    # animated shorts: <slot>/<project>/ voice, timing, scene.py, images, final.mp4
log(f"Saving renders in {CLIPS_DIR}" + (f" ({STORE_NOTE})" if STORE_NOTE else ""))


def need_storage():
    """Raise before writing anything big when the drive went away after Clipper started."""
    if ON_DRIVE and not drive_mounted():
        raise ValueError(f"The drive {DRIVE} is not mounted, so nothing can be saved. Mount it and try again.")


def storage_status():
    mounted = drive_mounted()
    st = {"root": str(STORE_ROOT), "drive": str(DRIVE), "on_drive": ON_DRIVE, "mounted": mounted, "note": STORE_NOTE,
          "ok": not (ON_DRIVE and not mounted),
          "dirs": {"renders": str(CLIPS_DIR), "youtube": str(PODCAST_DIR), "zips": str(ZIPS_DIR),
                   "post": str(POST_DIR), "reedit": str(REDIT_DIR), "animator": str(ANIM_DIR)}}
    if ON_DRIVE and not mounted:
        st["note"] = f"{DRIVE} was unmounted while Clipper runs. Nothing can be saved until it is back."
    elif not ON_DRIVE and mounted:
        st["note"] = f"{DRIVE} is mounted now. Restart Clipper to save there."
    try:
        u = shutil.disk_usage(STORE_ROOT)
        st.update(free=u.free, total=u.total)
    except OSError:
        pass
    return st


def link_or_copy(src, dst):
    """A hard link when the file system allows it (no extra space), a copy otherwise (exFAT, another disk)."""
    dst.unlink(missing_ok=True)
    try:
        os.link(src, dst)
    except OSError:
        shutil.copy2(src, dst)

# What the queue keeps about the reframe step of each clip (all start empty).
REFRAME_FIELDS = {"analysis_state": "", "analysis_progress": 0, "analysis_error": "",
                  "reframe": "", "reframe_state": "", "reframe_progress": 0, "reframe_error": ""}

VIDEO_EXT = {".mkv", ".mp4", ".avi", ".m4v", ".mov", ".wmv", ".ts", ".m2ts", ".webm", ".flv", ".mpg", ".mpeg"}
SUB_EXT = {".srt", ".vtt", ".ass", ".ssa"}
IMAGE_SUB_CODECS = {"hdmv_pgs_subtitle", "dvd_subtitle", "dvb_subtitle", "xsub"}
SKIP_DIRS = {"extras", "trailers", "samples", "sample", "featurettes", "behind the scenes",
             "deleted scenes", "interviews", "shorts", "theme-music", "backdrops",
             "@eadir", "$recycle.bin", "lost+found"}

LIBRARY = {"movies": [], "shows": []}
ITEMS = {}          # id -> video info
LOCK = threading.Lock()
SCAN_LOCK = threading.Lock()


def find_tool(name):
    bundled = Path("/usr/lib/jellyfin-ffmpeg") / name
    return str(bundled) if bundled.exists() else shutil.which(name)


FFMPEG = find_tool("ffmpeg")
FFPROBE = find_tool("ffprobe")


# ---------------------------------------------------------------- config

def load_config():
    try:
        return json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {"folders": []}


def save_config(cfg):
    CONFIG_FILE.write_text(json.dumps(cfg, indent=2), encoding="utf-8")


def jellyfin_libraries(data_dir):
    """Read media paths from a Jellyfin data directory (root/default/<library>)."""
    found = []
    base = Path(data_dir)
    for root in (base / "root" / "default", base / "data" / "root" / "default"):
        if not root.is_dir():
            continue
        for lib in sorted(root.iterdir()):
            if not lib.is_dir():
                continue
            kind = "auto"
            if (lib / "movies.collection").exists():
                kind = "movies"
            elif (lib / "tvshows.collection").exists():
                kind = "shows"
            paths = []
            for link in lib.glob("*.mblnk"):
                try:
                    paths.append(link.read_text(encoding="utf-8-sig").strip())
                except (OSError, UnicodeError):
                    pass
            for p in paths:
                if os.path.isdir(p):
                    found.append({"name": lib.name, "path": p, "type": kind})
    return found


def detect_jellyfin():
    seen, out = set(), []
    for d in ("/var/lib/jellyfin", "/config", "/root/.local/share/jellyfin",
              "/srv/jellyfin/config", "/opt/jellyfin/config"):
        try:
            for lib in jellyfin_libraries(d):
                if lib["path"] not in seen:
                    seen.add(lib["path"])
                    out.append(lib)
        except OSError:
            pass
    return out


# ---------------------------------------------------------------- names

JUNK = re.compile(
    r"\b(2160p|1080p|720p|576p|480p|4k|uhd|hdr10|hdr|bluray|blu-ray|brrip|bdrip|web-?dl|webrip|web|"
    r"hdtv|dvdrip|remux|x264|x265|h\.?264|h\.?265|hevc|avc|aac|ac3|eac3|ddp?5\.1|dts(-hd)?|atmos|"
    r"10bit|8bit|proper|repack|extended|unrated|remastered|imax|multi|amzn|nf|dsnp|yify|yts|rarbg)\b",
    re.I)
EPISODE_PATTERNS = [
    re.compile(r"\bS(\d{1,2})[ ._-]*E(\d{1,4})(?:[ ._-]*E\d{1,4})*", re.I),
    re.compile(r"(?<![\dx])(\d{1,2})x(\d{2,3})(?![\dx])", re.I),
]
LOOSE_EPISODE = re.compile(r"(?:\b(?:episode|ep|e)[ ._-]*(\d{1,4})\b|\s-\s(\d{1,4})(?:v\d)?\b|^(\d{1,3})\b)", re.I)
SEASON_DIR = re.compile(r"^(?:season|series|s)[ ._-]*(\d{1,3})\b", re.I)


def clean_title(raw):
    """'The.Matrix.1999.1080p.BluRay' -> ('The Matrix', '1999')"""
    s = re.sub(r"\[[^\]]*\]|\{[^}]*\}", " ", raw)
    s = s.replace("_", " ")
    if s.count(".") >= max(1, s.count(" ")):
        s = s.replace(".", " ")
    year = ""
    years = [m for m in re.finditer(r"(?<!\d)(19\d{2}|20\d{2})(?!\d)", s) if m.start() > 0]
    if years:
        m = years[-1]
        year = m.group(1)
        s = s[:m.start()]
    junk = JUNK.search(s)
    if junk and junk.start() > 0:
        s = s[:junk.start()]
    s = re.sub(r"\s+", " ", s).strip(" -.([")
    if s and s == s.lower():
        s = s.title()
    return s or raw, year


def read_nfo(path):
    try:
        if not path.is_file() or path.stat().st_size > 2_000_000:
            return {}
        root = ET.fromstring(path.read_text(encoding="utf-8-sig", errors="replace").strip())
    except (OSError, ET.ParseError, ValueError):
        return {}
    info = {k: (root.findtext(k) or "").strip() for k in ("title", "year", "plot")}
    info["genres"] = [g.text.strip() for g in root.findall("genre") if g.text and g.text.strip()]
    return info


def find_poster(folder, stem=None):
    names = []
    if stem:
        names += [stem + "-poster", stem]
    else:
        names += ["poster", "folder", "cover"]
    for n in names:
        for ext in (".jpg", ".jpeg", ".png", ".webp"):
            p = folder / (n + ext)
            if p.is_file():
                return str(p)
    return None


# ---------------------------------------------------------------- scan

def make_id(path):
    return hashlib.sha1(os.fsencode(path)).hexdigest()[:16]


def parse_episode(video, root, kind):
    """Return (show_name, season, episode, show_dir) or None if this is a movie."""
    stem = video.stem
    parents = []
    d = video.parent
    while d != root and root in d.parents:
        parents.append(d)
        d = d.parent
    season_dir = None
    for p in parents:
        m = SEASON_DIR.match(p.name)
        if m or p.name.lower() == "specials":
            season_dir = (p, int(m.group(1)) if m else 0)
            break

    season = episode = None
    prefix = ""
    for pat in EPISODE_PATTERNS:
        m = pat.search(stem)
        if m:
            season, episode = int(m.group(1)), int(m.group(2))
            prefix = stem[:m.start()]
            break

    if episode is None:
        anime = re.match(r"^\[[^\]]+\]", stem) and re.search(r"\s-\s\d{1,4}", stem)
        if kind != "shows" and not season_dir and not (anime and kind != "movies"):
            return None
        bare = re.sub(r"\[[^\]]*\]|\([^)]*\)", " ", stem).strip()
        m = LOOSE_EPISODE.search(bare)
        if m:
            episode = int(next(g for g in m.groups() if g))
            prefix = bare[:m.start()]
        else:
            episode = 0
        season = season_dir[1] if season_dir else 1

    show_dir = None
    if season_dir:
        show_dir = season_dir[0].parent
        if show_dir == root and kind == "auto":
            show_dir = None
        # The chosen folder may itself be the show folder.
    elif parents:
        show_dir = parents[-1] if kind == "shows" else parents[0]
    elif SEASON_DIR.match(root.name):
        show_dir = root.parent

    if show_dir is not None:
        name = clean_title(show_dir.name)[0]
    else:
        prefix = prefix.strip(" -._")
        name = clean_title(prefix)[0] if prefix else clean_title(stem if not season_dir else root.name)[0]
    return name, season, episode, show_dir


def episode_title(stem):
    for pat in EPISODE_PATTERNS:
        m = pat.search(stem)
        if m:
            rest = stem[m.end():].strip(" -._")
            if not rest or JUNK.match(rest):
                return ""
            return clean_title(rest)[0]
    return ""


def scan_library(cfg):
    movies, shows, items = [], {}, {}
    for folder in cfg.get("folders", []):
        root = Path(folder["path"])
        kind = folder.get("type", "auto")
        for dirpath, dirs, files in os.walk(root):
            dirs[:] = sorted(d for d in dirs if d.lower() not in SKIP_DIRS and not d.startswith("."))
            here = Path(dirpath)
            videos = [f for f in sorted(files)
                      if Path(f).suffix.lower() in VIDEO_EXT and not f.startswith(".")
                      and not re.search(r"(^|[ ._-])(sample|trailer)$", Path(f).stem, re.I)]
            for f in videos:
                v = here / f
                vid = make_id(str(v))
                if vid in items:
                    continue
                nfo = read_nfo(v.with_suffix(".nfo"))
                ep = parse_episode(v, root, kind)
                if ep is None:
                    own_folder = here != root and len(videos) == 1
                    if own_folder and not nfo:
                        nfo = read_nfo(here / "movie.nfo")
                    title, year = clean_title(here.name if own_folder else v.stem)
                    title = nfo.get("title") or title
                    year = nfo.get("year") or year
                    poster = find_poster(here, v.stem) or (find_poster(here) if own_folder else None)
                    items[vid] = {"path": str(v), "poster": poster, "label": title + (f" ({year})" if year else "")}
                    movies.append({"id": vid, "title": title, "year": year, "poster": bool(poster),
                                   "genres": nfo.get("genres", []), "plot": nfo.get("plot", ""), "file": f})
                else:
                    name, season, number, show_dir = ep
                    key = name.lower()
                    if key not in shows:
                        info = read_nfo(show_dir / "tvshow.nfo") if show_dir else {}
                        poster = find_poster(show_dir) if show_dir else None
                        sid = make_id("show:" + key)
                        items[sid] = {"path": None, "poster": poster, "label": name}
                        shows[key] = {"id": sid, "title": info.get("title") or name, "year": info.get("year", ""),
                                      "poster": bool(poster), "genres": info.get("genres", []),
                                      "plot": info.get("plot", ""), "seasons": {}}
                    title = nfo.get("title") or episode_title(v.stem)
                    label = f"{shows[key]['title']} S{season:02d}E{number:02d}"
                    items[vid] = {"path": str(v), "poster": None, "label": label}
                    shows[key]["seasons"].setdefault(season, []).append(
                        {"id": vid, "number": number, "title": title, "file": f})

    out = []
    for s in sorted(shows.values(), key=lambda x: x["title"].lower()):
        s["seasons"] = [{"season": n, "episodes": sorted(e, key=lambda x: (x["number"], x["file"]))}
                        for n, e in sorted(s["seasons"].items())]
        out.append(s)
    movies.sort(key=lambda x: (x["title"].lower(), x["year"]))
    return {"movies": movies, "shows": out}, items


def rescan():
    with SCAN_LOCK:
        lib, items = scan_library(load_config())
        with LOCK:
            LIBRARY.update(lib)
            ITEMS.clear()
            ITEMS.update(items)
    log(f"Scan done: {len(lib['movies'])} movies, {len(lib['shows'])} shows", flush=True)


# ---------------------------------------------------------------- subtitles

# Why some shows had no subtitles before, and what is done about each:
# - the subtitle file was named differently from the video ("S01E03.en.srt" next to "Show.S01E03.1080p.mkv"):
#   files are now matched on the episode code too, also inside Subs/ folders;
# - the first English track was a FORCED track (only the foreign-language lines, flagged in the file but not in
#   its title), so captions showed up only now and then: the disposition flags are read, and every English text
#   track is counted and the one with the most real dialogue wins (SDH only when it is clearly longer);
# - SRT files without blank lines between cues were read as one cue: cues are now found line by line;
# - UTF-16 files without a byte order mark came out as garbage: they are detected;
# - a track that ffmpeg cannot read no longer blocks the episode: the next track is tried;
# - episodes with only picture subtitles (PGS / VobSub) are transcribed with Whisper when faster-whisper is
#   installed (in the background, one at a time, when nothing else is encoding).

LANG_EN = {"en", "eng", "english"}
LANG_OTHER = {"fr", "fre", "fra", "french", "es", "spa", "spanish", "de", "ger", "deu", "german", "it", "ita",
              "pt", "por", "ru", "rus", "ar", "ara", "zh", "chi", "zho", "ja", "jpn", "ko", "kor", "nl", "dut", "nld",
              "sv", "swe", "no", "nor", "da", "dan", "fi", "fin", "pl", "pol", "tr", "tur", "he", "heb", "hi", "hin",
              "am", "amh", "el", "gre", "ell", "cs", "cze", "ces", "hu", "hun", "ro", "rum", "ron", "th", "tha",
              "vi", "vie", "id", "ind", "ms", "may", "msa", "uk", "ukr", "bg", "bul", "hr", "hrv", "sr", "srp"}
SUB_DIRS = {"subs", "subtitles", "sub", "subtitle"}


def episode_code(name):
    for pat in EPISODE_PATTERNS:
        m = pat.search(name)
        if m:
            return int(m.group(1)), int(m.group(2))
    return None


def external_subs(video):
    v = Path(video)
    stem, code = v.stem.lower(), episode_code(v.stem)
    try:
        siblings = list(v.parent.iterdir())
    except OSError:
        return []
    files = [p for p in siblings if p.is_file()]
    only_video = sum(p.suffix.lower() in VIDEO_EXT for p in files) == 1

    def mine(p, loose):
        s = p.stem.lower()
        if s == stem or s.startswith(tuple(stem + c for c in ".-_ ")):
            return True
        other = episode_code(p.stem)
        if code and other:
            return other == code
        return loose

    found = [p for p in files if p.suffix.lower() in SUB_EXT and mine(p, only_video)]
    for d in siblings:
        if not (d.is_dir() and d.name.lower() in SUB_DIRS):
            continue
        try:
            inside = list(d.iterdir())
        except OSError:
            continue
        per = [x for x in inside if x.is_dir() and (x.name.lower() == stem or (code and episode_code(x.name) == code))]
        pool = []
        for x in per[:1] or [d]:
            try:
                pool += list(x.iterdir())
            except OSError:
                pass
        found += [p for p in pool if p.is_file() and p.suffix.lower() in SUB_EXT and (per or mine(p, only_video))]
    return sorted(set(found))


def embedded_subs(video):
    if not FFPROBE:
        return []
    try:
        r = subprocess.run([FFPROBE, "-v", "error", "-select_streams", "s", "-show_entries",
                            "stream=index,codec_name:stream_tags=language,title:stream_disposition=forced,hearing_impaired",
                            "-of", "json", video], capture_output=True, timeout=60)
        return json.loads(r.stdout or b"{}").get("streams", [])
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return []


def lang_of(text):
    """'en', another language code, or '' when the text does not say."""
    words = [w for w in re.split(r"[^a-z]+", text.lower()) if w]
    if any(w in LANG_EN for w in words):
        return "en"
    other = next((w for w in words if w in LANG_OTHER), "")
    return other


def list_tracks(video):
    tracks = []
    v = Path(video)
    for p in external_subs(video):
        extra = p.stem[len(v.stem):].strip(" .-_") if p.stem.lower().startswith(v.stem.lower()) else p.stem
        low = extra.lower()
        tracks.append({"key": "file:" + make_id(str(p)), "label": f"{extra or 'default'} ({p.suffix[1:].upper()} file)",
                       "text": True, "path": str(p), "lang": lang_of(extra),
                       "forced": bool(re.search(r"\b(forced|foreign|signs)\b", low)),
                       "sdh": bool(re.search(r"\b(sdh|hi|cc)\b", low))})
    for s in embedded_subs(video):
        tags, disp = s.get("tags", {}), s.get("disposition", {})
        codec = s.get("codec_name") or "unknown"
        name = " ".join(x for x in (tags.get("language"), tags.get("title")) if x) or f"track {s['index']}"
        is_text = codec not in IMAGE_SUB_CODECS and codec != "unknown"
        forced = bool(disp.get("forced")) or bool(re.search(r"\b(forced|foreign|signs)\b", name.lower()))
        sdh = bool(disp.get("hearing_impaired")) or bool(re.search(r"\b(sdh|cc)\b", name.lower()))
        tracks.append({"key": f"emb:{s['index']}", "text": is_text, "forced": forced, "sdh": sdh,
                       "lang": lang_of(tags.get("language", "") + " " + tags.get("title", "")),
                       "label": f"{name} (embedded {codec}{', forced' if forced else ''}{'' if is_text else ', image only'})"})
    asr = asr_file(video)
    if asr and asr.is_file():
        tracks.append({"key": "asr:auto", "label": "Transcribed by Whisper", "text": True, "path": str(asr),
                       "lang": "en", "forced": False, "sdh": False})

    def rank(t):
        return (not t["text"], t["lang"] not in ("en", ""), t["forced"], t["lang"] != "en", t["key"] == "asr:auto")
    return sorted(tracks, key=rank)


def decode(data):
    if data[:2] in (b"\xff\xfe", b"\xfe\xff"):
        return data.decode("utf-16", errors="replace")
    head = data[:2000]
    if len(head) > 20 and head.count(b"\x00") > len(head) // 4:   # UTF-16 without a byte order mark
        return data.decode("utf-16-le" if head[1:2] == b"\x00" else "utf-16-be", errors="replace")
    for enc in ("utf-8-sig", "cp1252"):
        try:
            return data.decode(enc)
        except UnicodeDecodeError:
            pass
    return data.decode("latin-1")


def stamp(t):
    """'00:01:02,345', '01:02.345' or '0:01:02.34' -> '00:01:02'"""
    parts = re.split(r"[,.]", t.strip())[0].split(":")
    parts = [0] * (3 - len(parts)) + [int(x) if x.isdigit() else 0 for x in parts]
    return "%02d:%02d:%02d" % tuple(parts[-3:])


def hms(t):
    t = int(max(t, 0))
    return "%02d:%02d:%02d" % (t // 3600, t // 60 % 60, t % 60)


STYLE_TAGS = re.compile(r"</?[a-zA-Z][^>]*>|<\d\d:[\d:.]+>|\{\\[^}]*\}")


def parse_cues(raw):
    """[(start, end, [raw text lines])] from SRT, VTT or ASS, sorted by start.
    SRT / VTT are read line by line, so a file that leaves out the blank lines between cues still works."""
    raw = raw.replace("\r\n", "\n").replace("\r", "\n").lstrip("\ufeff")
    out = []
    if re.search(r"^Dialogue:", raw, re.M):
        for line in raw.split("\n"):
            if not line.startswith("Dialogue:"):
                continue
            p = line.split(",", 9)
            if len(p) != 10 or re.search(r"\\p[1-9]", p[9]):
                continue
            try:
                a, b = seconds(p[1].strip()), seconds(p[2].strip())
            except ValueError:
                continue
            text = re.sub(r"\{[^}]*\}", "", p[9]).replace("\\h", " ")
            out.append((a, b, re.split(r"\\[Nn]", text)))
    else:
        lines, cur = raw.split("\n"), None
        for i, line in enumerate(lines):
            if "-->" in line:
                left, _, right = line.partition("-->")
                try:
                    cur = (seconds(left.strip()), seconds(right.split()[0]), [])
                except (ValueError, IndexError):
                    cur = None
                    continue
                out.append(cur)
                continue
            if cur is None:
                continue
            text = line.strip()
            if not text:
                cur = None
            elif text.isdigit() and i + 1 < len(lines) and "-->" in lines[i + 1]:
                cur = None   # the number of the next cue
            else:
                cur[2].append(line)
    return sorted(out, key=lambda c: c[0])


def plain_text(raw, times=False):
    """Strip numbering and styling from SRT / VTT / ASS, optionally keeping start times."""
    out, cues, last = [], [], None
    for a, b, rows in parse_cues(raw):
        for line in rows:
            line = html.unescape(STYLE_TAGS.sub("", line)).strip()
            if not line or (out and out[-1] == line):
                continue
            out.append(line)
            if cues and last == a:
                cues[-1] += " " + line
            else:
                cues.append(f"[{hms(a)}] {line}")
            last = a
    return "\n".join(cues if times else out)


def read_track(video, key):
    track = next((t for t in list_tracks(video) if t["key"] == key), None)
    if track is None:
        raise ValueError("Subtitle track not found")
    if not track["text"]:
        raise ValueError("This track is made of images (PGS/VobSub), so there is no text to copy. "
                         "Install faster-whisper and Clipper transcribes it, or add an .srt for this title.")
    if track.get("path"):
        return decode(Path(track["path"]).read_bytes())
    if not FFMPEG:
        raise ValueError("ffmpeg is not installed. Run: apt install ffmpeg")
    r = subprocess.run([FFMPEG, "-v", "error", "-nostdin", "-i", video, "-map", "0:" + key.split(":")[1],
                        "-f", "srt", "-"], capture_output=True, timeout=600)
    if r.returncode != 0:
        raise ValueError("ffmpeg failed: " + r.stderr.decode(errors="replace")[-400:])
    return decode(r.stdout)


SUBFIND = {"file": "", "message": "", "at": 0.0}   # what the subtitle finder is looking at right now (for its node)


def best_track(path, refresh=False):
    """The subtitle track to use for this video: of the English (or unlabelled) text tracks, the one with the most
    dialogue. Forced tracks count for a quarter and SDH for 70%, so they only win when nothing better exists.
    The choice is remembered per file (until the file changes). None when no track has real dialogue."""
    try:   # the video and its subtitle files: adding an .srt later makes Clipper look again
        mtime = make_id(f"{Path(path).stat().st_mtime_ns}|" + "|".join(f"{p}:{p.stat().st_mtime_ns}" for p in external_subs(path)))
    except OSError:
        return None
    with STATE_LOCK:
        hit = STATE["subpick"].get(path)
    if hit and hit.get("mtime") == mtime and not refresh and (hit.get("track") or not asr_ready(path)):
        return hit.get("track")
    tracks = list_tracks(path)
    pool = [t for t in tracks if t["text"] and t["lang"] in ("en", "")]
    best, tried = None, []
    for t in pool[:5]:
        SUBFIND.update(file=os.path.basename(path), message=f"Counting lines in {t['label']}", at=time.time())
        try:
            n = len(cue_times(subtitle_raw(path, t["key"])))
        except (ValueError, OSError, subprocess.TimeoutExpired) as e:
            tried.append(f"{t['label']}: unreadable ({str(e)[:60]})")
            continue
        tried.append(f"{t['label']}: {n} lines")
        score = n * (0.25 if t["forced"] else 1) * (0.7 if t["sdh"] else 1)
        if n >= 20 and (best is None or score > best[0]):
            best = (score, t, n)
    SUBFIND.update(file=os.path.basename(path), at=time.time(),
                   message=f"Using {best[1]['label']} ({best[2]} lines)" if best else "No usable text subtitles")
    pick = {"mtime": mtime, "track": best[1]["key"] if best else None, "label": best[1]["label"] if best else "",
            "lines": best[2] if best else 0, "tried": tried, "image_only": any(not t["text"] for t in tracks)}
    with STATE_LOCK:
        STATE["subpick"][path] = pick
        if not best and asr_available() and path not in STATE["needs_asr"]:
            STATE["needs_asr"].append(path)   # the transcriber will make subtitles for it
        save_state()
    return pick["track"]


def track_label(path, track):
    if str(track).startswith("srt:"):
        return "YouTube captions"
    with STATE_LOCK:
        hit = STATE["subpick"].get(path) or {}
    if hit.get("track") == track:
        return f"{hit['label']} ({hit['lines']} lines)"
    return str(track)


# ---------------------------------------------------------------- transcription (Whisper, optional)

ASR_MODEL_NAME = os.environ.get("CLIPPER_ASR_MODEL", "base.en")
ASR = {"state": "idle", "file": "", "progress": 0, "message": "", "error": "", "done": 0}
_ASR_MODEL = {}


def asr_available():
    return importlib.util.find_spec("faster_whisper") is not None


def asr_file(video):
    try:
        mtime = Path(video).stat().st_mtime_ns
    except OSError:
        return None
    return SUB_CACHE_DIR / f"asr-{make_id(f'{video}|{mtime}')}.srt"


def asr_ready(video):
    f = asr_file(video)
    return bool(f and f.is_file())


def transcribe(video):
    """Write an SRT for this video with faster-whisper. Slow on a CPU (minutes per episode), so it runs in the
    background at low priority and only while nothing is being encoded."""
    with ASR_LOCK:
        segments, info = whisper_model().transcribe(video, language="en", vad_filter=True, beam_size=1)
        total, rows = max(getattr(info, "duration", 0) or 1, 1), []
        for seg in segments:
            if cancelled(ASR.get("gen")):
                raise Cancelled("Cancelled.")
            text = seg.text.strip()
            if text:
                rows.append(f"{len(rows) + 1}\n{clock(seg.start).replace('.', ',')} --> {clock(seg.end).replace('.', ',')}\n{text}\n")
            ASR.update(progress=int(min(seg.end, total) / total * 100), message=f"Transcribing {clock(seg.end)[:8]}")
    out = asr_file(video)
    SUB_CACHE_DIR.mkdir(exist_ok=True)
    out.write_text("\n".join(rows), encoding="utf-8")
    return len(rows)


ASR_LOCK = threading.Lock()   # one Whisper run at a time (the background transcriber and caption rescues share the model)


def whisper_model():
    from faster_whisper import WhisperModel
    if not _ASR_MODEL:
        ASR.update(message=f"Loading the Whisper model ({ASR_MODEL_NAME}, downloaded the first time)")
        _ASR_MODEL["m"] = WhisperModel(ASR_MODEL_NAME, device="cpu", compute_type="int8", cpu_threads=2)
    return _ASR_MODEL["m"]


def transcribe_clip(path):
    """[(start, end, text)] spoken in a finished cut, on its own timeline. Short, so it takes seconds, not minutes."""
    with ASR_LOCK:
        segments, _ = whisper_model().transcribe(str(path), language="en", vad_filter=True, beam_size=1)
        out = []
        for seg in segments:
            check_cancel()
            text = seg.text.strip()
            if text and seg.end > seg.start:
                out.append((float(seg.start), float(seg.end), text))
    return out


def asr_worker():
    try:   # Linux nice is per thread: keep the transcriber out of Jellyfin's way
        os.setpriority(os.PRIO_PROCESS, threading.get_native_id(), 19)
    except (AttributeError, OSError):
        pass
    while True:
        time.sleep(30)
        if not asr_available():
            continue
        with STATE_LOCK:
            busy = any(c["state"] in ("queued", "working") for c in STATE["clips"])
            path = next((p for p in STATE["needs_asr"] if os.path.isfile(p) and not asr_ready(p)), None)
            STATE["needs_asr"] = [p for p in STATE["needs_asr"] if os.path.isfile(p) and not asr_ready(p)]
        if not path or busy or ENCODE_LOCK.locked() or ANALYZE_LOCK.locked():
            continue
        ASR.update(state="working", file=os.path.basename(path), progress=0, message="Starting", error="",
                   gen=CANCEL["gen"])
        try:
            n = transcribe(path)
            log(f"Transcribed {os.path.basename(path)}: {n} lines")
            with STATE_LOCK:
                STATE["needs_asr"] = [p for p in STATE["needs_asr"] if p != path]
                save_state()
            best_track(path, refresh=True)
            ASR.update(state="idle", progress=100, message=f"Last: {os.path.basename(path)} ({n} lines)",
                       done=ASR["done"] + 1)
        except Exception as e:
            log("transcription failed:", os.path.basename(path), e)
            with STATE_LOCK:   # do not try the same file forever
                STATE["needs_asr"] = [p for p in STATE["needs_asr"] if p != path]
                save_state()
            ASR.update(state="idle", error=f"{os.path.basename(path)}: {e}")


def asr_status():
    with STATE_LOCK:
        waiting = len(STATE["needs_asr"])
    return {**{k: v for k, v in ASR.items() if k != "gen"}, "available": asr_available(), "waiting": waiting,
            "model": ASR_MODEL_NAME, "hint": "" if asr_available() else "pip install faster-whisper"}


# ---------------------------------------------------------------- clipping

JOBS = {}
BATCHES = {}  # video id -> latest batch
ENCODE_LOCK = threading.Lock()  # one encode at a time so Jellyfin stays responsive
TIME = r"(?:\d{1,2}:)?\d{1,2}:\d{2}(?:[.,]\d{1,3})?"
RANGE_LINE = re.compile(rf"^\s*\[?({TIME})\]?\s*(?:-->|->|-|–|to)\s*\[?({TIME})\]?(?:\s.*)?$", re.I)
STAMPS_ONLY = re.compile(rf"^(?:[\s,;\[\]]*{TIME})+[\s,;\[\]]*$")
LEADING = re.compile(rf"^\s*\[?({TIME})(?![\d:])")


def seconds(t):
    total = 0.0
    for part in t.replace(",", ".").split(":"):
        total = total * 60 + float(part)
    return total


def parse_request(text):
    """Return a list of (start_string, end_string or None), one entry per timestamp or range."""
    found = []
    for line in text.splitlines():
        m = RANGE_LINE.match(line)
        if m:
            found.append((m.group(1), m.group(2)))
        elif STAMPS_ONLY.match(line):
            found += [(t, None) for t in re.findall(TIME, line)]
        else:
            m = LEADING.match(line)  # a pasted "[00:01:02] dialogue" line
            if m:
                found.append((m.group(1), None))
    return found


def cue_times(raw):
    return [(a, b) for a, b, _ in parse_cues(raw)]


def until_next_subtitle(stamp_text, cues):
    t = seconds(stamp_text)
    threshold = t + 0.05
    if "." not in stamp_text and "," not in stamp_text:
        # Displayed stamps drop milliseconds: snap to the line that starts in that second.
        match = next((s for s, _ in cues if t <= s < t + 1), None)
        if match is not None:
            t, threshold = match, int(t) + 0.999999
    later = next((s for s, _ in cues if s > threshold), None)
    if later is not None:
        return t, later
    end = max((e for s, e in cues if e > t), default=t + 5)  # last line of the file
    return t, end


def build_segments(text, mode, get_cues):
    wanted = parse_request(text)
    if not wanted:
        raise ValueError("No timestamps found. Put one per line, e.g. 00:01:02 or 00:01:02 - 00:01:10")
    segments, cues = [], None
    if mode == "between":
        singles = [a for a, b in wanted if b is None]
        if len(singles) == 1:
            raise ValueError("Give at least two timestamps to cut between them.")
        previous = None
        for a, b in wanted:
            if b is not None:
                segments.append((seconds(a), seconds(b)))
                previous = None
                continue
            if previous is not None:
                segments.append((previous, seconds(a)))
            previous = seconds(a)
    else:
        for a, b in wanted:
            if b is not None:
                segments.append((seconds(a), seconds(b)))
                continue
            if cues is None:
                cues = get_cues()
                if not cues:
                    raise ValueError("This subtitle track has no timestamps to follow. Use ranges like 00:01:02 - 00:01:10")
            segments.append(until_next_subtitle(a, cues))
    if not segments:
        raise ValueError("Nothing to cut.")
    for a, b in segments:
        if b <= a:
            raise ValueError(f"End must be after start ({clock(a)} to {clock(b)}). Check the order.")
    if len(segments) > 200:
        raise ValueError("Too many clips at once (limit 200).")
    return segments


def merge_touching(segments):
    out = []
    for a, b in segments:
        if out and out[-1][0] <= a <= out[-1][1] + 0.05:
            out[-1] = (out[-1][0], max(b, out[-1][1]))
        else:
            out.append((a, b))
    return out


def clock(t):
    ms = int(round(t * 1000))
    return "%02d:%02d:%02d.%03d" % (ms // 3600000, ms // 60000 % 60, ms // 1000 % 60, ms % 1000)


# ---------------------------------------------------------------- cancel all
# Every background job (a queue cut, an analysis, a reframe render, a blurred version, a batch, the Telegram send)
# remembers the cancel "generation" it started in. "Cancel all" bumps the generation and kills the running ffmpeg
# processes; a job whose generation is old stops at its next check and leaves no half-made state behind.

class Cancelled(ValueError):
    pass


CANCEL = {"gen": 0}
JOB = threading.local()       # JOB.gen / JOB.token: the generation and the token of the job this thread runs
RUNNING = {}                  # ffmpeg process of a cancellable job -> that job's token
RUNNING_LOCK = threading.Lock()
ACTIVE = {}                   # (clip id, stage) -> token of the job doing that stage now; stage: cut, analysis, reframe, blur
STOPPED = set()               # tokens of single jobs stopped with their Stop button


def cancelled(gen):
    return gen is not None and gen != CANCEL["gen"]


def begin_job(key, gen):
    """Mark this thread as running one cancellable job. key: (clip id, stage), or None."""
    token = secrets.token_hex(6)
    JOB.gen, JOB.token = gen, token
    if key:
        ACTIVE[key] = token
    return token


def end_job(key, token):
    if key and ACTIVE.get(key) == token:
        del ACTIVE[key]
    STOPPED.discard(token)


def stopped(gen=None):
    """This thread's job was cancelled: by Cancel all (its generation is old) or by its own Stop button."""
    return cancelled(getattr(JOB, "gen", None) if gen is None else gen) or getattr(JOB, "token", None) in STOPPED


def check_cancel():
    if stopped():
        raise Cancelled("Cancelled.")


def kill_jobs(tokens=None):
    """Kill the ffmpeg processes of these job tokens (None: of every job). Returns how many."""
    with RUNNING_LOCK:
        procs = [p for p, t in RUNNING.items() if tokens is None or t in tokens]
    for p in procs:
        try:
            p.kill()
        except OSError:
            pass
    return len(procs)


def run_ffmpeg(args, on_time=None, cwd=None):
    """Run ffmpeg, calling on_time(seconds_written) as it goes. Cancel all kills it (if this thread runs a job)."""
    check_cancel()
    tracked = getattr(JOB, "gen", None) is not None or getattr(JOB, "token", None) is not None
    with tempfile.TemporaryFile() as errors:
        p = subprocess.Popen([FFMPEG, "-v", "error", "-nostdin", "-y", "-nostats", "-progress", "pipe:1", *args],
                             stdout=subprocess.PIPE, stderr=errors, cwd=cwd)
        if tracked:
            with RUNNING_LOCK:
                RUNNING[p] = getattr(JOB, "token", None)
        watchdog = threading.Timer(3600, p.kill)
        watchdog.start()
        try:
            for line in p.stdout:
                key, _, value = line.decode(errors="replace").strip().partition("=")
                if on_time and key == "out_time_us" and value.isdigit():
                    on_time(int(value) / 1_000_000)
            p.wait()
        finally:
            watchdog.cancel()
            if tracked:
                with RUNNING_LOCK:
                    RUNNING.pop(p, None)
            if p.poll() is None:
                p.kill()
                p.wait()
            p.stdout.close()
        check_cancel()   # killed by Cancel all: say so instead of showing ffmpeg's error
        if p.returncode != 0:
            errors.seek(0)
            raise ValueError("ffmpeg failed: " + errors.read().decode(errors="replace")[-600:])


def file_base(text):
    base = re.sub(r"[^\w .()-]", "", text).strip()[:100] or "clip"
    return f"{base} {time.strftime('%Y%m%d-%H%M%S')} {secrets.token_hex(2)}"


# ---------------------------------------------------------------- vertical shorts

SHORT_W, SHORT_H = 1080, 1920
CAPTION_FONT, CAPTION_SIZE = "DejaVu Sans", 58   # size in 1080-wide pixels; the editor preview matches it
CAPTION_GAP = 36                                 # caption baseline sits this far above the footage's bottom edge


def has_filter(name):
    if not FFMPEG:
        return False
    try:
        r = subprocess.run([FFMPEG, "-hide_banner", "-filters"], capture_output=True, timeout=30)
        return bool(re.search(rf"^\s*\S+\s+{name}\s", r.stdout.decode(errors="replace"), re.M))
    except (OSError, subprocess.TimeoutExpired):
        return False


HAS_ASS = has_filter("ass")


def cue_entries(raw):
    """[(start, end, text)] with styling removed; text may hold several lines."""
    out = []
    for a, b, rows in parse_cues(raw):
        rows = [html.unescape(STYLE_TAGS.sub("", r)).strip() for r in rows]
        rows = [r for r in rows if r]
        if rows and b > a:
            out.append((a, b, "\n".join(rows)))
    return out


def video_size(path):
    """Display width and height of the first video stream (16:9 if unknown)."""
    try:
        r = subprocess.run([FFPROBE, "-v", "error", "-select_streams", "V:0", "-show_entries",
                            "stream=width,height,sample_aspect_ratio", "-of", "json", path],
                           capture_output=True, timeout=60)
        s = json.loads(r.stdout or b"{}")["streams"][0]
        w, h = int(s["width"]), int(s["height"])
        m = re.fullmatch(r"(\d+):(\d+)", s.get("sample_aspect_ratio", ""))
        if m and int(m.group(1)) and int(m.group(2)):
            w = w * int(m.group(1)) / int(m.group(2))
        return w, h
    except (OSError, ValueError, KeyError, IndexError, TypeError, subprocess.TimeoutExpired):
        return 16, 9


def ass_time(t):
    cs = int(round(max(t, 0) * 100))
    return "%d:%02d:%02d.%02d" % (cs // 360000, cs // 6000 % 60, cs // 100 % 60, cs % 100)


# pos: caption bottom, % down the frame; sharp: 0 off .. 10 crazy; flip: mirror the picture left-right;
# noise / comp / dist: 0 (off, the sound as recorded) .. 100 (crazy) for added hiss, compression and distortion.
# These are what every new clip and every Telegram short gets.
DEFAULT_STYLE = {"font": CAPTION_FONT, "size": CAPTION_SIZE, "pos": 72, "sharp": 1.0, "flip": True,
                 "noise": 0, "comp": 0, "dist": 25}
SHARP_MAX = 10
_FONTS = None


def fonts():
    """{family: font file} from fontconfig, preferring the bold face (captions are bold)."""
    global _FONTS
    if _FONTS is None:
        found = {}
        try:
            r = subprocess.run(["fc-list", "--format", "%{family[0]}|%{style[0]}|%{file}\n"],
                               capture_output=True, timeout=30)
            for line in r.stdout.decode(errors="replace").splitlines():
                family, _, rest = line.partition("|")
                style, _, path = rest.partition("|")
                family = family.strip()
                if not family or re.search(r"[,{}\\]", family) or Path(path).suffix.lower() not in (".ttf", ".otf"):
                    continue
                score = 2 if style.strip().lower() == "bold" else 1 if style.strip().lower() in ("regular", "book", "normal") else 0
                if family not in found or score > found[family][0]:
                    found[family] = (score, path)
        except (OSError, subprocess.TimeoutExpired):
            pass
        _FONTS = {f: p for f, (_, p) in sorted(found.items(), key=lambda x: x[0].lower())}
    return _FONTS


def check_style(style):
    """A clip's caption style; DejaVu Sans defaults unless the clip was given something else."""
    if not isinstance(style, dict):
        return dict(DEFAULT_STYLE)
    font = str(style.get("font", DEFAULT_STYLE["font"])).strip()
    size, pos = int(style.get("size", DEFAULT_STYLE["size"])), int(style.get("pos", DEFAULT_STYLE["pos"]))
    if not font or len(font) > 80 or re.search(r"[,{}\\\n\r]", font):
        raise ValueError("Bad font name.")
    if not 24 <= size <= 140:
        raise ValueError("Caption size must be between 24 and 140.")
    if not 40 <= pos <= 92:
        raise ValueError("Caption height must be between 40% and 92%.")
    sharp = float(style.get("sharp", DEFAULT_STYLE["sharp"]))
    if not 0 <= sharp <= SHARP_MAX:
        raise ValueError(f"Sharpness must be between 0 and {SHARP_MAX}.")
    sound = {}
    for key, name in (("noise", "Noise"), ("comp", "Compression"), ("dist", "Distortion")):
        sound[key] = int(style.get(key, DEFAULT_STYLE[key]))
        if not 0 <= sound[key] <= 100:
            raise ValueError(f"{name} must be between 0 and 100.")
    flip = bool(style.get("flip", DEFAULT_STYLE["flip"]))
    out = {"font": font, "size": size, "pos": pos, "sharp": round(sharp, 2), "flip": flip, **sound}
    if style.get("flip_set"):   # the Mirror box was ticked or unticked by hand (matters for YouTube clips)
        out["flip_set"] = True
    return out


def clip_style(c):
    """The style a clip renders with. YouTube (podcast) clips are never mirrored unless Mirror was ticked by hand for
    that clip: mirroring is there for TV footage, and a mirrored podcast shows its logos and on-screen text backwards."""
    st = c.get("style") if isinstance(c.get("style"), dict) else {}
    if c.get("podcast") and not st.get("flip_set"):
        st = {**st, "flip": False}
    return check_style(st)


def sharpen_filter(style):
    """',unsharp=...' for the final 1080x1920 pixels, or '' when sharpness is 0.
    0-5: one soft pass on the brightness (1 = the old default). Above 5 a second, tighter pass is added that also
    sharpens the colour, so 10 is deliberately over the top (halos, crunchy edges)."""
    s = float((style or {}).get("sharp", DEFAULT_STYLE["sharp"]))
    if s <= 0:
        return ""
    out = f",unsharp=5:5:{min(5.0, 0.6 * s):.2f}:5:5:0"
    if s > 5:
        extra = 0.6 * (s - 5)                       # up to 3.0 at 10
        out += f",unsharp=3:3:{extra:.2f}:3:3:{extra / 2:.2f}"
    return out


def _limiter_has_level():
    try:
        r = subprocess.run([FFMPEG, "-hide_banner", "-h", "filter=alimiter"], capture_output=True, timeout=30)
        return bool(re.search(r"^\s+level\s", r.stdout.decode(errors="replace"), re.M))
    except (OSError, subprocess.TimeoutExpired, TypeError):
        return False


# older ffmpeg has no "level" switch on alimiter; newer ones turn it on by default, which makes everything loud
LIMITER = "alimiter=limit=0.95:attack=5:release=50" + (":level=disabled" if FFMPEG and _limiter_has_level() else "")


def sound_params(style):
    """The numbers behind the three sound sliders, shared with the page's preview (sent as JSON)."""
    st = style or {}
    c, d, n = (max(0, min(100, int(st.get(k, 0)))) / 100 for k in ("comp", "dist", "noise"))
    thr_db = -6 - 34 * c                              # compressor threshold: -6 dB .. -40 dB
    ratio = 1 + 19 * c ** 1.5                         # 1:1 .. 20:1 (a gentle start, then it slams)
    makeup_db = -thr_db * (1 - 1 / ratio) * 0.5 * c   # low settings keep the loudness; high ones come back loud and pumping
    drive = 1 + 9 * d ** 1.5                          # tanh saturation: barely warm .. fuzz
    crush = max(0.0, (d - 0.6) / 0.4)                 # past 60% the bits and the sample rate get crushed too
    return {"c": c, "d": d, "n": n, "thr_db": thr_db, "ratio": ratio, "makeup_db": makeup_db, "drive": drive,
            "crush": crush, "bits": 16 - 12 * crush, "noise_db": -60 + 45 * n}   # noise: -60 dB hiss .. -15 dB


def audio_filter(style):
    """The ffmpeg audio filter chain for the sound sliders, or '' when they are all 0 (sound untouched).
    compress -> saturate (-> bit crush) -> add hiss -> limit, so even 'crazy' never clips digitally."""
    p = sound_params(style)
    if not (p["c"] or p["d"] or p["n"]):
        return ""
    chain = ["aformat=sample_fmts=fltp:channel_layouts=stereo"]
    if p["c"]:
        chain.append(f"acompressor=threshold={10 ** (p['thr_db'] / 20):.5f}:ratio={p['ratio']:.2f}:attack=5:release=80:"
                     f"knee=2.8:makeup={min(64.0, 10 ** (p['makeup_db'] / 20)):.3f}")
    if p["d"]:
        g = p["drive"]
        # tanh(g*x)/sqrt(g): quiet sounds barely change at low drive, loud ones round off; at full drive it is fuzz
        chain.append(f"aeval='tanh({g:.3f}*val(ch))/{math.sqrt(g):.4f}':c=same")
        if p["crush"]:
            chain.append(f"acrusher=bits={p['bits']:.1f}:mix={0.7 * p['crush']:.2f}:samples={1 + round(7 * p['crush'])}")
    if p["n"]:
        chain.append(f"aeval='val(ch)+{10 ** (p['noise_db'] / 20):.5f}*(2*random(ch)-1)':c=same")
    chain.append(LIMITER)
    return ",".join(chain)


def audio_args(style, copy_ok=False):
    """ffmpeg audio options for a finished short. copy_ok: pass the sound through untouched when nothing changes it."""
    chain = audio_filter(style)
    if not chain:
        return ["-c:a", "copy"] if copy_ok else ["-c:a", "aac", "-b:a", "192k"]
    return ["-af", chain, "-c:a", "aac", "-b:a", "192k"]


def caption_file(cues, a, b, margin_v, style):
    """ASS text for the cues inside [a, b], shifted so a is 0. None if nothing is said."""
    events = []
    for s, e, text in cues:
        if e <= a or s >= b:
            continue
        t = text.replace("\\", "/").replace("{", "(").replace("}", ")").replace("\n", "\\N")
        events.append(f"Dialogue: 0,{ass_time(max(s, a) - a)},{ass_time(min(e, b) - a)},Default,,0,0,0,,{t}")
    if not events:
        return None
    return "\n".join([
        "[Script Info]", "ScriptType: v4.00+", f"PlayResX: {SHORT_W}", f"PlayResY: {SHORT_H}",
        "WrapStyle: 0", "ScaledBorderAndShadow: yes", "",
        "[V4+ Styles]",
        "Format: Name, Fontname, Fontsize, PrimaryColour, SecondaryColour, OutlineColour, BackColour, Bold, Italic, "
        "Underline, StrikeOut, ScaleX, ScaleY, Spacing, Angle, BorderStyle, Outline, Shadow, Alignment, MarginL, "
        "MarginR, MarginV, Encoding",
        f"Style: Default,{style['font']},{style['size']},&H00FFFFFF,&H000000FF,&H00000000,&H80000000,-1,0,0,0,"
        f"100,100,0,0,1,4,2,2,60,60,{margin_v},1",
        "", "[Events]", "Format: Layer, Start, End, Style, Name, MarginL, MarginR, MarginV, Effect, Text",
        *events, ""])


def short_filter(mode, caption, style=None):
    """'full': the footage zoomed to fill 1080x1920 (centre crop).
    'blur': the footage fitted to the width over a blurred copy of that same zoomed picture.
    The picture is mirrored first (if style says flip), sharpened last, and the captions go on top, so text never flips."""
    style = style or DEFAULT_STYLE
    w, h = SHORT_W, SHORT_H
    zoomed = f"scale={w}:{h}:force_original_aspect_ratio=increase,crop={w}:{h}"
    f = "[0:V:0]scale=trunc(iw*sar/2)*2:ih,setsar=1" + (",hflip" if style.get("flip") else "")
    if mode == "full":
        f += f",{zoomed}{sharpen_filter(style)},format=yuv420p"
    else:
        f += (f",split=2[bgsrc][fgsrc];"
              f"[bgsrc]{zoomed},scale={w // 4}:{h // 4},gblur=sigma=10,eq=brightness=-0.08,scale={w}:{h}[bg];"
              f"[fgsrc]scale={w}:{h}:force_original_aspect_ratio=decrease[fg];"
              f"[bg][fg]overlay=(W-w)/2:(H-h)/2{sharpen_filter(style)},format=yuv420p")
    if caption:
        f += f",ass={caption}"  # a plain hex name, so no filter escaping is needed
    return f + "[v]"


DISSOLVE = 0.08   # seconds of cross dissolve where two parts of a clip are joined (0 = hard cuts)


TAIL_PAD = 1.5    # most silence / music left after the last spoken line of a clip, in seconds
TAIL_LOOK = 25.0  # how far back from the end of a clip the analyzer listens


def speech_spans(video, start, end):
    """[(from, to)] seconds of the source where someone is talking, found from the sound alone.
    Speech sits at 300-3400 Hz and its loudness rises and falls several times a second; silence is quiet and
    music is either steady or louder than it is lumpy, so both are left out."""
    import numpy as np
    r = subprocess.run([FFMPEG, "-v", "error", "-ss", f"{start:.3f}", "-t", f"{end - start:.3f}", "-i", video,
                        "-map", "0:a:0", "-vn", "-ac", "1", "-ar", "16000", "-f", "s16le", "-"],
                       capture_output=True, timeout=180)
    x = np.frombuffer(r.stdout, dtype=np.int16).astype(np.float32) / 32768.0
    hop, win = 160, 480                      # a 10 ms step over 30 ms frames
    n = (len(x) - win) // hop
    if n < 20:
        return []
    idx = np.arange(win)[None, :] + hop * np.arange(n)[:, None]
    spec = np.abs(np.fft.rfft(x[idx] * np.hanning(win), axis=1)) ** 2
    hz = np.fft.rfftfreq(win, 1 / 16000)
    voice = spec[:, (hz >= 300) & (hz <= 3400)].sum(1) + 1e-12
    total = spec.sum(1) + 1e-12
    db = 10 * np.log10(voice)
    loud = db > max(db.max() - 38, -75)                       # not silence, relative to this stretch
    voiced = (voice / total) > 0.35                           # most of the energy is in the voice band
    k = 40                                                    # 0.4 s: speech's loudness keeps changing, steady music's does not
    wob = np.array([db[max(0, i - k // 2):i + k // 2].std() for i in range(n)])
    frames = loud & voiced & (wob > 2.5)
    frames = np.convolve(frames.astype(np.float32), np.ones(15) / 15, mode="same") > 0.5  # drop 150 ms blips
    spans, i = [], 0
    while i < n:
        if frames[i]:
            j = i
            while j < n and frames[j:j + 30].any():  # a pause under 300 ms stays inside a line
                j += 1
            if j - i >= 25:   # under 250 ms is a click or the edge of a music note, not a word
                spans.append((start + i * hop / 16000, start + j * hop / 16000))
            i = j
        else:
            i += 1
    return spans


def trim_tail(video, segments, cues=None):
    """The last part of a clip stops TAIL_PAD seconds after the last line is spoken: no long dead air or music,
    and it never runs into the next line. Only shortens; a clip that ends on speech is left alone."""
    segs = [list(s) for s in segments]
    a, b = segs[-1]
    if b - a <= TAIL_PAD + 0.5:
        return segs
    ends = [e for s0, e in speech_spans(video, max(a, b - TAIL_LOOK), b)]
    ends += [min(e, b) for s0, e, _ in (cues or []) if a < e <= b + 1 and s0 < b]   # the subtitles know the words too
    if not ends:
        return segs
    new_b = round(min(b, max(ends) + TAIL_PAD), 3)
    if new_b - a >= 0.5 and new_b < b - 0.2:
        segs[-1][1] = new_b
    return segs


def dissolve_len(segments):
    """The dissolve used for these segments: DISSOLVE, but never more than a third of the shortest part."""
    if len(segments) < 2 or DISSOLVE <= 0:
        return 0.0
    return round(max(0.0, min(DISSOLVE, min(b - a for a, b in segments) / 3)), 3)


def segment_starts(segments):
    """Where each part begins on the joined clip's timeline. Every dissolve overlaps two parts, so it eats D seconds."""
    d, out, t = dissolve_len(segments), [], 0.0
    for a, b in segments:
        out.append(t)
        t += (b - a) - d
    return out


def join_times(segments):
    """The middle of each dissolve on the joined clip's timeline (the camera jumps there)."""
    d = dissolve_len(segments)
    return [round(t + d / 2, 4) for t in segment_starts(segments)[1:]] if d else []


def probe(path, stream, entries):
    try:
        r = subprocess.run([FFPROBE, "-v", "error", "-select_streams", stream, "-show_entries", entries,
                            "-of", "csv=p=0", path], capture_output=True, timeout=60)
        return r.stdout.decode(errors="replace").strip()
    except (OSError, subprocess.TimeoutExpired):
        return ""


def video_rate(path):
    """The first video stream's frame rate as ffmpeg writes it ('24000/1001'), 30 if unknown."""
    r = probe(path, "V:0", "stream=r_frame_rate").splitlines()
    m = re.fullmatch(r"(\d+)/(\d+)", r[0].strip()) if r else None
    return f"{m.group(1)}/{m.group(2)}" if m and int(m.group(1)) and int(m.group(2)) else "30"


def render_dissolved(video, out, segments, report):
    """Cut the segments straight from the source and join them with short cross dissolves, in one ffmpeg run.
    Picture and sound both dissolve (xfade / acrossfade), so a cut neither flashes nor clicks."""
    n, d = len(segments), dissolve_len(segments)
    rate, audio = video_rate(video), bool(probe(video, "a:0", "stream=index"))
    lens = [b - a for a, b in segments]
    total = sum(lens) - d * (n - 1)
    inputs, g = [], []
    for i, (a, b) in enumerate(segments):
        inputs += ["-ss", f"{a:.3f}", "-t", f"{b - a:.3f}", "-i", video]
        g.append(f"[{i}:V:0]scale=trunc(iw*sar/2)*2:trunc(ih/2)*2,setsar=1,fps={rate},format=yuv420p,"
                 f"setpts=PTS-STARTPTS[v{i}]")
        if audio:
            g.append(f"[{i}:a:0]aresample=48000,aformat=sample_fmts=fltp:channel_layouts=stereo,"
                     f"asetpts=PTS-STARTPTS[a{i}]")
    vin, ain, built = "v0", "a0", lens[0]
    for i in range(1, n):
        g.append(f"[{vin}][v{i}]xfade=transition=fade:duration={d}:offset={built - d:.3f}[vx{i}]")
        vin = f"vx{i}"
        if audio:
            g.append(f"[{ain}][a{i}]acrossfade=d={d}:c1=tri:c2=tri[ax{i}]")
            ain = f"ax{i}"
        built += lens[i] - d
    maps = ["-map", f"[{vin}]"] + (["-map", f"[{ain}]", "-c:a", "aac", "-b:a", "192k"] if audio else ["-an"])
    run_ffmpeg([*inputs, "-filter_complex", ";".join(g), *maps, "-sn", "-dn", "-map_chapters", "-1",
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                "-movflags", "+faststart", str(out)],
               lambda t: report(int(min(t, total) / max(total, 0.1) * 95), f"Cutting {n} parts"), cwd=CLIPS_DIR)


def render(video, base, segments, join, report, mode=None, cues=None, style=None):
    """Cut the segments (optionally into one file). report(percent, message). Returns file names.
    mode: None keeps the source shape; 'full' or 'blur' makes a 1080x1920 short. cues: [(start, end, text)] to burn in."""
    need_storage()
    CLIPS_DIR.mkdir(parents=True, exist_ok=True)
    joining = join and len(segments) > 1
    total = sum(b - a for a, b in segments) or 1
    done, parts, ok = 0.0, [], False
    tag = secrets.token_hex(6)
    listing = CLIPS_DIR / f".{tag}.txt"
    caption = CLIPS_DIR / f".cap-{tag}.ass"
    margin_v = 0
    if mode:
        style = style or DEFAULT_STYLE
        if mode == "full":
            margin_v = int(SHORT_H * (100 - style["pos"]) / 100)  # clear of the Shorts UI
        else:
            vw, vh = video_size(video)
            footage_h = vh * min(SHORT_W / vw, SHORT_H / vh)
            margin_v = int(SHORT_H - (SHORT_H + footage_h) / 2 + CAPTION_GAP)  # on the footage's bottom edge
    if joining and not mode and dissolve_len(segments):  # a plain clip: one pass, parts dissolve into each other
        final = CLIPS_DIR / f"{base}.mp4"
        try:
            render_dissolved(video, final, segments, report)
            if not final.is_file() or final.stat().st_size < 1000:
                raise ValueError("Nothing was produced. Is a part past the end of the video?")
        except Exception:
            final.unlink(missing_ok=True)
            raise
        return [final.name]
    try:
        for i, (a, b) in enumerate(segments, 1):
            if len(segments) == 1:
                name = f"{base}.mp4"
            elif joining:  # lossless audio in the parts avoids clicks at the joins
                name = f".{base} part{i:03d}.mkv"
            else:
                name = f"{base} part{i:03d}.mp4"
            out = CLIPS_DIR / name
            parts.append(out)
            message = f"Cutting {i} of {len(segments)}"

            def on_time(t, done=done, length=b - a, message=message):
                report(int((done + min(t, length)) / total * 95), message)

            on_time(0)
            audio = ["-c:a", "pcm_s16le"] if joining else ["-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart"]
            if mode and audio_filter(style):   # noise / compression / distortion; the plain stage-1 cut stays as recorded
                audio = ["-af", audio_filter(style)] + audio
            if mode:
                text = caption_file(cues, a, b, margin_v, style) if cues and HAS_ASS else None
                if text:
                    caption.write_text(text, encoding="utf-8")
                picture = ["-filter_complex", short_filter(mode, caption.name if text else None, style), "-map", "[v]"]
            else:
                picture = ["-map", "0:V:0", "-vf", "scale=trunc(iw*sar/2)*2:trunc(ih/2)*2,setsar=1"]
            run_ffmpeg(["-ss", f"{a:.3f}", "-t", f"{b - a:.3f}", "-i", video,
                        *picture, "-map", "0:a:0?", "-sn", "-dn", "-map_chapters", "-1",
                        "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                        "-ac", "2", "-ar", "48000", *audio, str(out)], on_time, cwd=CLIPS_DIR)
            if not out.is_file() or out.stat().st_size < 1000:
                raise ValueError(f"Nothing was produced at {clock(a)}. Is it past the end of the video?")
            done += b - a
        if joining:
            report(96, "Joining")
            listing.write_text("".join("file '%s'\n" % str(p).replace("'", "'\\''") for p in parts),
                               encoding="utf-8")
            final = CLIPS_DIR / f"{base}.mp4"
            try:
                run_ffmpeg(["-f", "concat", "-safe", "0", "-i", str(listing), "-c:v", "copy",
                            "-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", str(final)])
            except ValueError:
                final.unlink(missing_ok=True)
                raise
            names = [final.name]
        else:
            names = [p.name for p in parts]
        ok = True
        return names
    finally:
        listing.unlink(missing_ok=True)
        caption.unlink(missing_ok=True)
        if joining or not ok:
            for p in parts:
                p.unlink(missing_ok=True)


BLUR_LOCK = threading.Lock()  # blurred versions skip the clip queue, but run one at a time


def start_blur(target, video, track, segments, label, style, saved=None):
    """Make the blurred-background version of a finished short now, in the background.
    target gets blur / blur_state / blur_progress / blur_error; saved() is called after each change."""
    if target.get("blur_state") == "working":
        raise ValueError("The blurred version is already being made.")
    if not FFMPEG:
        raise ValueError("ffmpeg is not installed.")
    with STATE_LOCK:   # same lock Cancel all takes, so the job's generation and its "working" state agree
        gen = CANCEL["gen"]
        target.update(blur_state="working", blur_progress=0, blur_error="")
    saved and saved()

    def report(percent, message):
        target["blur_progress"] = percent

    key = (target["id"], "blur") if target.get("id") else None

    def work():
        token = begin_job(key, gen)
        try:
            try:
                cues = cue_entries(subtitle_raw(video, track)) if track else None
            except (ValueError, OSError, subprocess.TimeoutExpired):
                cues = None
            with BLUR_LOCK:
                name = render(video, file_base(f"{label} blur"), [tuple(s) for s in segments], True, report,
                              mode="blur", cues=cues, style=style)[0]
            with STATE_LOCK:
                stale = stopped(gen)
                if not stale:
                    old = target.get("blur")
                    target.update(blur=name, blur_state="done", blur_progress=100)
            if stale:   # finished just as Cancel all was pressed: throw it away
                (CLIPS_DIR / name).unlink(missing_ok=True)
            elif old and old != name:
                (CLIPS_DIR / old).unlink(missing_ok=True)
        except Exception as e:
            if not stopped(gen):   # a cancelled job was already reset by whoever cancelled it
                target.update(blur_state="failed", blur_error=str(e) or type(e).__name__)
        finally:
            end_job(key, token)
        saved and saved()
    threading.Thread(target=work, daemon=True).start()


def blur_status(target):
    return {k: target.get(k, "" if k != "blur_progress" else 0) for k in ("blur", "blur_state", "blur_progress", "blur_error")}



def run_job(job, video, label, segments, join, gen):
    key = ("job", job["id"])
    token = begin_job(key, gen)

    def report(percent, message):
        job["progress"], job["status"] = percent, f"{message}... {percent}%"

    try:
        with ENCODE_LOCK:
            check_cancel()   # stopped while it waited for the encoder
            job["files"] = render(video, file_base(label), segments, join, report)
        job["progress"], job["status"] = 100, "done"
    except (ValueError, OSError) as e:
        job["error"], job["status"] = str(e), "failed"
    finally:
        end_job(key, token)


def cancel_job(job_id):
    """Stop on a single 'Cut video' job: kill its ffmpeg; the job then reports 'Cancelled.'."""
    job = JOBS.get(str(job_id))
    if not job:
        raise ValueError("Job not found.")
    token = ACTIVE.get(("job", job["id"]))
    if token:
        STOPPED.add(token)
        kill_jobs({token})
    return job


def require_video(item):
    if not FFMPEG:
        raise ValueError("ffmpeg is not installed. Run: sudo apt install ffmpeg")
    if not item["path"]:
        raise ValueError("Pick a movie or episode first.")
    return item["path"]


def cue_loader(video, body):
    cache = []

    def get_cues():
        if not cache:
            cache.append(cue_times(read_track(video, str(body.get("track", "")))))
        return cache[0]
    return get_cues


def start_job(item, body):
    video = require_video(item)
    segments = build_segments(str(body.get("stamps", "")), body.get("mode"), cue_loader(video, body))
    join = bool(body.get("join"))
    if join:
        segments = merge_touching(segments)
    job = {"id": secrets.token_hex(6), "status": "Waiting...", "progress": 0, "files": [], "error": "",
           "segments": [f"{clock(a)} → {clock(b)}" for a, b in segments]}
    JOBS[job["id"]] = job
    threading.Thread(target=run_job, args=(job, video, item["label"], segments, join, CANCEL["gen"]), daemon=True).start()
    return job


def parse_shorts(text):
    text = re.sub(r"^\s*```(?:json)?|```\s*$", "", text.strip())
    try:
        data = json.loads(text)
    except ValueError as e:
        raise ValueError(f"That is not valid JSON: {e}")
    if isinstance(data, dict):
        data = data.get("shorts", [data])
    if not isinstance(data, list) or not data:
        raise ValueError('Expected {"shorts": [{"title": "...", "timestamps": ["00:01:02"]}]}')
    if len(data) > 50:
        raise ValueError("Too many shorts at once (limit 50).")
    shorts = []
    for n, entry in enumerate(data, 1):
        stamps = entry.get("timestamps") if isinstance(entry, dict) else None
        if not isinstance(stamps, list) or not stamps:
            raise ValueError(f'Short {n} needs a "timestamps" list.')
        for t in stamps:
            if not isinstance(t, str) or len(parse_request(t)) != 1:
                raise ValueError(f"Short {n} has a bad timestamp: {t!r}")
        shorts.append((str(entry.get("title") or f"Short {n}"), "\n".join(stamps)))
    return shorts


def run_batch(batch, video, label, plans, cues, gen):
    JOB.gen = gen
    with ENCODE_LOCK:
        for index, (short, segments) in enumerate(zip(batch["shorts"], plans)):
            def report(percent, message, short=short, index=index):
                short["progress"], short["status"] = percent, f"{message}... {percent}%"
                batch["progress"] = int((index * 100 + percent) / len(plans))

            try:
                check_cancel()
                short["file"] = render(video, file_base(f"{label} - {short['title']}"), segments, True, report,
                                       mode="full", cues=cues, style=DEFAULT_STYLE)[0]
                short["status"] = "done"
            except Cancelled as e:
                short["error"], short["status"] = str(e), "cancelled"
            except (ValueError, OSError) as e:
                short["error"], short["status"] = str(e), "failed"
            short["progress"] = 100
            batch["progress"] = int((index + 1) * 100 / len(plans))
    batch["done"] = True


def start_batch(item, body):
    video = require_video(item)
    vid = str(body.get("id", ""))
    if vid in BATCHES and not BATCHES[vid]["done"]:
        raise ValueError("A batch for this video is still running.")
    get_cues = cue_loader(video, body)
    shorts, plans = [], []
    for title, stamps in parse_shorts(str(body.get("json", ""))):
        try:
            segments = merge_touching(build_segments(stamps, "next", get_cues))
        except ValueError as e:
            raise ValueError(f"{title}: {e}")
        plans.append(segments)
        shorts.append({"title": title, "status": "Waiting...", "progress": 0, "file": "", "error": "",
                       "length": int(round(sum(b - a for a, b in segments))), "segments": [list(x) for x in segments]})
    try:
        cues = cue_entries(subtitle_raw(video, str(body.get("track", ""))))
    except (ValueError, OSError, subprocess.TimeoutExpired):
        cues = None  # still vertical, just without captions
    batch = {"shorts": shorts, "progress": 0, "done": False, "video": video, "track": str(body.get("track", "")),
             "label": item["label"]}
    BATCHES[vid] = batch
    threading.Thread(target=run_batch, args=(batch, video, item["label"], plans, cues, CANCEL["gen"]), daemon=True).start()
    return batch


# ---------------------------------------------------------------- daily batch

BATCH_SIZE = 5          # episodes per day
SHORTS_PER_EPISODE = 5
MIN_FRESH_LINES = 80    # skip episodes with fewer unused lines than this
PREVIEW_PAD = 10.0      # seconds of extra video either side in the trim editor

BATCH_PROMPT = """You are a short-form video editor. Below are subtitle scripts from {EPISODES} TV episodes. Each script starts with a header line like this:
=== FILE: /path/to/episode.mkv ===
Make {PER} YouTube Shorts from EACH episode, {TOTAL} shorts in total. Each short uses lines from one episode only.

STORY RULES
- Each short tells one complete story: a hook or setup, development, and a clear payoff.
- A viewer who hasn't seen the episode must be able to follow it.
- Choose stories that are funny, surprising, emotional or relatable.
- Read in order, the selected lines must form a coherent transcript.
- You may drop filler, tangents and unrelated scenes, and join distant parts of the same storyline.
- Never drop a line needed to understand a later one. Keep questions with their answers and don't cut sentences in half.
- End on the strongest punchline or reveal.
- Don't reuse lines across shorts.
- Some lines may be missing because earlier shorts already used them. Work only with the lines listed.

LENGTH RULES
- Each line is written as [HH:MM:SS +N.Ns] text. The +N.Ns part is how many seconds that line adds to the short.
- The selected lines in each short must add up to 65 to 170 seconds.

TIMESTAMP RULES
- Use only start times that appear in that episode's script. Never invent or estimate one.
- Write them as HH:MM:SS, without the +N.Ns part.
- List them in ascending order.
- Include every line to be kept, not just the first and last of a range.

FILE RULES
- Copy each file path exactly as it appears after "FILE: ", character for character. Don't shorten, rename or tidy it.

OUTPUT
Create a downloadable file named shorts.json and give me that file. Do not paste the JSON into the chat. The file must contain only valid JSON, with no markdown or commentary. Group the shorts by file, strongest first within each file:
{"shorts": [{"file": "/path/to/episode.mkv", "title": "Catchy title", "timestamps": ["00:00:08", "00:00:11"]}]}
"""

STATE_LOCK = threading.Lock()
TODAY_LOCK = threading.Lock()
PREVIEW_LOCK = threading.Lock()
QUEUE_WAKE = threading.Event()


def load_state():
    try:
        s = json.loads(STATE_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        s = {}
    s.setdefault("episodes", {})  # path -> {"picked": times in a clipped batch, "used": [stamps]}
    s.setdefault("today", {})     # {"date": "YYYY-MM-DD", "episodes": [{"path", "track", "label"}]}
    s.setdefault("clips", [])
    s.setdefault("rotation", {"shows": {}, "seasons": {}})   # when each show / show|season was last picked for a batch
    s.setdefault("podcasts", {})        # today's podcast batch: {"date", "episodes": [...]}
    s.setdefault("podcast_items", {})
    s.setdefault("groups", {})          # delivery groups: zip or one by one, Telegram or site
    s.setdefault("pod_pending", [])     # podcast JSONs waiting for "Done"
    s.setdefault("subpick", {})         # video path -> the subtitle track chosen for it (best_track)
    s.setdefault("needs_asr", [])       # videos with no usable text subtitles, waiting for the transcriber
    s.setdefault("redit", [])           # zips dropped on the Re-edit page: [{"sid", "created", "name", "ids"}]
    tg = s.setdefault("tg", {})   # Telegram bot: who it talks to, update offset, the clips it is delivering
    tg.setdefault("chat", 0)
    tg.setdefault("offset", 0)
    tg.setdefault("batch", [])
    tg.setdefault("msgs", {})    # Telegram message id of a sent short -> clip id, so a reply to it can open the editor
    for c in s["clips"]:
        if "output_full" in c:
            full = c.pop("output_full")
            if full:
                c["blur"], c["output"] = c.get("output", ""), full
                c["blur_state"] = "done" if c["blur"] else ""
        if c.get("blur_state") == "working":  # interrupted by a restart
            c["blur_state"] = ""
        for key, default in REFRAME_FIELDS.items():
            c.setdefault(key, default)
        for key in ("analysis_state", "reframe_state"):
            if c[key] == "working":  # interrupted by a restart
                c[key] = ""
        c.setdefault("manual", [])    # frame positions dragged by hand in the editor: [[seconds, position]]
        c.setdefault("verdict", "")   # "post" (green), "scrap" or ""
        c.setdefault("posted", "")    # its file name in POST_DIR once posted
    s.pop("style", None)  # captions default to DejaVu Sans; a style now belongs to one clip
    anim = s.setdefault("anim", {})
    anim.setdefault("projects", [])
    anim.setdefault("used", {})
    for p in anim["projects"]:
        for f in ("voice_state", "images_state", "render_state"):
            if p.get(f) == "working":   # interrupted by a restart: do it again
                p[f] = "queued"
        for im in p.get("images", []):
            if im.get("state") in ("working", "downloading"):
                im["state"] = "queued"
            elif im.get("state") == "cutting":
                im["state"] = "downloaded"
    return s


def save_state():
    """Call with STATE_LOCK held."""
    tmp = STATE_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(STATE, indent=1), encoding="utf-8")
    os.replace(tmp, STATE_FILE)


STATE = load_state()


def episode_state(path):
    return STATE["episodes"].setdefault(path, {"picked": 0, "used": []})


def subtitle_raw(path, track):
    """read_track with a disk cache: embedded tracks make ffmpeg read the whole video."""
    if str(track).startswith("srt:"):   # a podcast: its own SRT file (the video may not be downloaded yet)
        return podcast_srt(track)
    if not str(track).startswith("emb:"):   # files and transcripts are quick to read and may change: no cache
        return read_track(path, track)
    key = make_id(f"{path}|{track}|{Path(path).stat().st_mtime_ns}")
    cached = SUB_CACHE_DIR / (key + ".txt")
    try:
        return cached.read_text(encoding="utf-8")
    except OSError:
        pass
    raw = read_track(path, track)
    SUB_CACHE_DIR.mkdir(exist_ok=True)
    cached.write_text(raw, encoding="utf-8")
    return raw


def default_track(path):
    return best_track(path)


def script_lines(raw):
    """[(stamp, seconds, text)]. seconds is how long the 'until next line' cut for that stamp will be."""
    cues = cue_times(raw)
    out = []
    for row in plain_text(raw, True).splitlines():
        m = re.match(r"\[(\d\d:\d\d:\d\d)\] (.*)", row)
        if not m:
            continue
        st, text = m.groups()
        if out and out[-1][0] == st:  # two cues in the same second are cut together
            out[-1] = (st, out[-1][1], out[-1][2] + " " + text)
            continue
        a, b = until_next_subtitle(st, cues) if cues else (0, 0)
        out.append((st, b - a, text))
    return out


def fresh_lines(path, track):
    lines = script_lines(subtitle_raw(path, track))
    with STATE_LOCK:
        used = set(STATE["episodes"].get(path, {}).get("used", []))
    return lines, [l for l in lines if l[0] not in used]


def library_seasons():
    """{show title: {season number: [episode items]}} for every episode that has a file."""
    with LOCK:
        out = {}
        for show in LIBRARY["shows"]:
            for se in show["seasons"]:
                eps = [ITEMS[e["id"]] for e in se["episodes"] if e["id"] in ITEMS and ITEMS[e["id"]]["path"]]
                if eps:
                    out.setdefault(show["title"], {})[se["season"]] = eps
        return out


def pick_batch(randomly, avoid=(), say=None):
    """BATCH_SIZE episodes, each from a different show, rotating through shows and their seasons.
    Normal: the show used longest ago (never used = first) leads; inside it, its least recently used season;
    inside that, the least clipped episode. Random ties, so big shows get no more turns than small ones.
    randomly (Reroll): shows in random order, but the ones in `avoid` (the batch on screen now) go last.
    Every pick is remembered in STATE["rotation"], so the next day moves on to other shows and seasons."""
    shows = library_seasons()
    if not shows:
        raise ValueError("No TV episodes in the library yet. Add a shows folder, or wait for the scan to finish.")
    rng = secrets.SystemRandom()
    with STATE_LOCK:
        rot = STATE.setdefault("rotation", {"shows": {}, "seasons": {}})
        show_used, season_used = dict(rot["shows"]), dict(rot["seasons"])
        picked = {p: v.get("picked", 0) for p, v in STATE["episodes"].items()}
    order = list(shows)
    rng.shuffle(order)
    if randomly:
        order.sort(key=lambda name: name in avoid)
    else:
        order.sort(key=lambda name: show_used.get(name, 0))   # stable sort: the shuffle breaks ties

    def usable(it):
        try:
            track = default_track(it["path"])
            if track and len(fresh_lines(it["path"], track)[1]) >= MIN_FRESH_LINES:
                return {"path": it["path"], "track": track, "label": it["label"]}
        except (ValueError, OSError, subprocess.TimeoutExpired):
            pass
        return None

    def from_show(name, skip_seasons=()):
        seasons = [n for n in shows[name] if n not in skip_seasons]
        rng.shuffle(seasons)
        if not randomly:
            seasons.sort(key=lambda n: season_used.get(f"{name}|{n}", 0))
        for n in seasons:
            eps = list(shows[name][n])
            rng.shuffle(eps)
            eps.sort(key=lambda it: picked.get(it["path"], 0))
            for it in eps:
                got = usable(it)
                if got:
                    return n, got
        return None, None

    chosen, taken = [], {}   # taken: show -> seasons already in this batch
    say = say or (lambda *a: None)
    for k, name in enumerate(order):       # one episode from each show
        if len(chosen) == BATCH_SIZE:
            break
        say(f"Checking {name} ({len(chosen)} of {BATCH_SIZE} found)",
            int(5 + 60 * max(len(chosen) / BATCH_SIZE, k / max(len(order), 1) * 0.5)))
        n, got = from_show(name)
        if got:
            chosen.append(got)
            taken[name] = {n}
    for name in order:       # a small library (fewer usable shows than BATCH_SIZE): a second, different season
        if len(chosen) == BATCH_SIZE:
            break
        if name in taken:
            n, got = from_show(name, taken[name])
            if got and got["path"] not in {c["path"] for c in chosen}:
                chosen.append(got)
                taken[name].add(n)
    if not chosen:
        raise ValueError("No episodes with enough unused text subtitles were found.")
    with STATE_LOCK:   # a counter, not the clock: two rerolls a second apart must still rotate properly
        rot = STATE.setdefault("rotation", {"shows": {}, "seasons": {}})
        for name, seasons in taken.items():
            rot["n"] = rot.get("n", 0) + 1
            rot["shows"][name] = rot["n"]
            for n in seasons:
                rot["seasons"][f"{name}|{n}"] = rot["n"]
        save_state()
    return chosen


def today_batch(reroll=False, say=None):
    """Today's shows prompt. say(message, percent) reports progress. "new" says whether episodes were picked now."""
    date = time.strftime("%Y-%m-%d")
    say = say or (lambda *a: None)
    new = False
    with TODAY_LOCK:
        with STATE_LOCK:
            cached = STATE["today"].get("date") == date and STATE["today"].get("episodes")
        for attempt in range(2):
            if reroll or not cached:
                with STATE_LOCK:   # a reroll moves away from the shows on screen now
                    showing = {re.sub(r" S\d+E\d+$", "", e.get("label", "")) for e in STATE["today"].get("episodes", [])}
                eps = pick_batch(reroll, showing if reroll else (), say)
                new = True
                with STATE_LOCK:
                    STATE["today"] = {"date": date, "episodes": eps}
                    save_state()
            with STATE_LOCK:
                eps = [dict(e) for e in STATE["today"]["episodes"]]
            for e in eps:   # a batch saved before the subtitle fix may point at a forced or broken track
                try:
                    e["track"] = best_track(e["path"]) or e["track"]
                except OSError:
                    pass
            try:
                parts, out = [], []
                for k, e in enumerate(eps):
                    say(f"Reading the subtitles of {e['label']}", 65 + int(33 * k / max(len(eps), 1)))
                    lines, fresh = fresh_lines(e["path"], e["track"])
                    out.append({**e, "lines": len(lines), "fresh": len(fresh), "used": len(lines) - len(fresh)})
                    parts.append(f"=== FILE: {e['path']} ===\n" +
                                 "\n".join(f"[{st} +{n:.1f}s] {t}" for st, n, t in fresh))
                break
            except (ValueError, OSError, subprocess.TimeoutExpired):
                if attempt:
                    raise
                cached = False  # a saved episode vanished or broke: pick again
    prompt = (BATCH_PROMPT.replace("{EPISODES}", str(len(eps))).replace("{PER}", str(SHORTS_PER_EPISODE))
              .replace("{TOTAL}", str(len(eps) * SHORTS_PER_EPISODE)))
    return {"date": date, "episodes": out, "text": prompt + "\n" + "\n\n".join(parts), "new": new}


SHOWPICK = {"state": "idle", "progress": 0, "message": "", "error": "", "result": None}   # the background shows picker
SHOWPICK_LOCK = threading.Lock()


def run_show_pick(reroll, gen, source):
    begin_job(None, gen)

    def say(message, progress=None):
        SHOWPICK["message"] = message
        if progress is not None:
            SHOWPICK["progress"] = max(SHOWPICK["progress"], min(99, int(progress)))
    try:
        d = today_batch(reroll, say)
        SHOWPICK.update(state="done", progress=100, message=f"{len(d['episodes'])} episodes picked", error="", result=d)
        if d.get("new") or reroll:
            info = "\n".join(f"- {e['label']}: {e['fresh']} lines" for e in d["episodes"])
            notify("Shows picked", f"{len(d['episodes'])} episodes are ready. Copy the prompt for Claude.",
                   tg=source != "tg", doc=(f"clipper-today-{d['date']}.txt", d["text"]),
                   tg_text=f"Today's shows are picked ({d['date']})\n{info}\n\nGive the .txt to Claude, then send me the shorts.json.")
    except Exception as e:
        SHOWPICK.update(state="failed", error="Cancelled." if isinstance(e, Cancelled) else (str(e) or type(e).__name__))


def start_show_pick(reroll, source="site"):
    with SHOWPICK_LOCK:
        if SHOWPICK["state"] == "working":
            return dict(SHOWPICK)
        SHOWPICK.update(state="working", progress=0, message="Starting...", error="")
        threading.Thread(target=run_show_pick, args=(reroll, CANCEL["gen"], source), daemon=True).start()
    return dict(SHOWPICK)


def shows_overview():
    """The shows node: the picker's progress and today's prompt. Opening the page starts the day's pick if needed."""
    res = SHOWPICK.get("result")
    if SHOWPICK["state"] == "idle" or (SHOWPICK["state"] == "done" and (res or {}).get("date") != time.strftime("%Y-%m-%d")):
        start_show_pick(False)   # a failed pick waits for the Pick again button
    return {"job": {k: v for k, v in SHOWPICK.items() if k != "result"}, "batch": SHOWPICK.get("result")}


# ---------------------------------------------------------------- notifications (Chrome on the site, and Telegram)

NOTES = collections.deque(maxlen=60)
NOTE_SEQ = [0]


def notify(title, body, tg=True, doc=None, tg_text=None, photo=None, video=None, photos=()):
    """A notice for the site (shown as a Chrome notification) and, when tg, a Telegram message. doc: (name, text) sent
    as a .txt; photo / video: a file path sent with it. Never raises."""
    NOTE_SEQ[0] += 1
    NOTES.append({"seq": NOTE_SEQ[0], "title": title, "body": body, "at": time.time()})
    if not (tg and TG["token"] and tg_owner()):
        return

    def send():
        try:
            if doc:
                tg_file("sendDocument", "document", doc[0], doc[1].encode("utf-8"), "text/plain", (tg_text or body)[:1000])
            else:
                tg_say(tg_text or f"{title}\n{body}")
            pics = [Path(x) for x in ([photo] if photo else []) + list(photos) if x and Path(x).is_file()]
            for n, pic in enumerate(pics, 1):
                tg_file("sendDocument", "document", f"style {n}.jpg", pic.read_bytes(), "image/jpeg",
                        f"Style picture {n} of {len(pics)}: attach every one to Claude with the prompt file")
            if video and Path(video).is_file() and Path(video).stat().st_size <= TG_MAX:
                tg_file("sendDocument", "document", Path(video).name, Path(video), "video/mp4", title[:1000])
        except Exception as e:
            log("Telegram notice:", e)
    threading.Thread(target=send, daemon=True).start()


# ---------------------------------------------------------------- podcasts (YouTube)
# /podcasts picks PODCAST_COUNT channels from podcast_channels.json (next to this script), one recent episode from
# each that has English subtitles, and builds a prompt from a PODCAST_WINDOW_MIN-minute stretch of each transcript.
# Nothing big is downloaded then: a video is fetched (720p) only when a short from it is cut, so "Test 1 podcast"
# downloads one video. Needs yt-dlp (and Deno, which yt-dlp now uses for YouTube); see podcast_status().

PODCAST_CHANNELS_FILE = APP_DIR / "podcast_channels.json"
# PODCAST_DIR (set with the storage above): <channel>/<title> [id].srt now, and .mp4 once a short needs it
PODCAST_COUNT = 3                           # episodes per /podcast, each from a different channel (as often as you like)
PODCAST_SHORTS_PER = 3                      # shorts asked for per episode
PODCAST_WINDOW_MIN = 30                     # minutes of each transcript in the prompt (full episodes are too long)
PODCAST_MIN_MINUTES = 15                    # skip uploads shorter than this (clips, trailers)
PODCAST_MIN_SECONDS, PODCAST_MAX_SECONDS = 35, 90
PODCAST_FORMAT = "bv*[height<=720][ext=mp4]+ba[ext=m4a]/bv*[height<=720]+ba/b[height<=720]/b"
PODCAST_TAGS = "#shorts #youtubeshorts #podcast #podcastclips #viral #trending #fyp"
CATEGORY_TAGS = {"entertainment": "#comedy #funny", "self_improvement": "#motivation #mindset #selfimprovement",
                 "movie_critics": "#movies #film #moviereview", "tech": "#tech #technology #ai",
                 "girlie": "#girltalk #relationships", "true_crime": "#truecrime #mystery",
                 "business_finance": "#business #money #entrepreneur", "sports": "#sports #athlete",
                 "science_history": "#science #history", "relationships": "#relationships #dating",
                 "gaming": "#gaming #videogames", "music_culture": "#music #hiphop", "faith": "#faith #bible"}

PODCAST_PROMPT = """You are a short-form video editor for podcast clip channels. Below are transcript excerpts from {EPISODES} podcast episodes. Each excerpt starts with a header line like this:
=== FILE: /path/to/episode.mp4 ===
Make {PER} YouTube Shorts from EACH episode, {TOTAL} shorts in total. Each short uses lines from one episode only.

WHAT TO LOOK FOR
- Shareable conversation moments, not stories: a bold opinion, a surprising fact, a counterintuitive idea, a heated disagreement, a sharp piece of advice, a funny back-and-forth, a confession or a reveal.
- Something people would send to a friend, quote, or argue about in the comments.
- Skip long anecdotes, plot recaps, ad reads and sponsor segments, intros and outros.

HOOK RULES
- The FIRST timestamp of every short is its hook: one line that stops a scrolling viewer on its own, with no context (a bold claim, a provocative question, a surprising number, a strong "you're wrong about X").
- The hook may come from later in the same conversation (a cold open). After the hook, the remaining lines are in ascending order and play the conversation from its setup to its payoff.
- Don't repeat the hook line later in the short.
- Never start with a greeting, filler ("yeah", "so", "um", "right"), or a line that only makes sense after another one.

FLOW RULES
- Read in order, the selected lines must form a coherent exchange that someone who has never heard this podcast can follow.
- Keep questions with their answers, and don't cut a sentence in half.
- You may drop filler and tangents, and join distant parts of the same conversation.
- End on the strongest line: the punchline, the conclusion, or the most quotable sentence.
- Don't reuse lines across shorts.
- Some lines may be missing because earlier shorts already used them. Work only with the lines listed.

LENGTH RULES
- Each line is written as [HH:MM:SS +N.Ns] text. The +N.Ns part is how many seconds that line adds to the short.
- The selected lines in each short must add up to {MIN} to {MAX} seconds.

TIMESTAMP RULES
- Use only start times that appear in that episode's excerpt. Never invent or estimate one.
- Write them as HH:MM:SS, without the +N.Ns part.
- The hook first, then the other lines in ascending order.
- Include every line to be kept, not just the first and last of a range.

FILE RULES
- Copy each file path exactly as it appears after "FILE: ", character for character. Don't shorten, rename or tidy it.

OUTPUT
Create a downloadable file named shorts.json and give me that file. Do not paste the JSON into the chat. The file must contain only valid JSON, with no markdown or commentary. Titles are short and curiosity-driven, but true to what is said. Group the shorts by file, strongest first within each file:
{"shorts": [{"file": "/path/to/episode.mp4", "title": "Catchy title", "timestamps": ["00:41:08", "00:39:02", "00:39:05"]}]}
"""

PODPICK = {"state": "idle", "progress": 0, "message": "", "error": ""}   # the background podcast picker
PODPICK_LOCK = threading.Lock()


def podcast_status():
    """What the podcast feature still needs. yt-dlp is the downloader; Deno solves YouTube's JavaScript checks."""
    missing, hints = [], []
    if importlib.util.find_spec("yt_dlp") is None:
        missing.append("yt-dlp")
        hints.append('pip install -U "yt-dlp[default]"')
    if not (shutil.which("deno") or (Path.home() / ".deno" / "bin" / "deno").exists()):
        missing.append("deno")
        hints.append("curl -fsSL https://deno.land/install.sh | sh")
    if not PODCAST_CHANNELS_FILE.is_file():
        missing.append("podcast_channels.json")
        hints.append(f"put podcast_channels.json in {APP_DIR}")
    # Deno is strongly recommended, not strictly required: without it some videos fail or lose formats
    return {"ok": "yt-dlp" not in missing and FFMPEG is not None and PODCAST_CHANNELS_FILE.is_file(),
            "missing": missing, "hint": "\n".join(hints)}


def ydl_options(**extra):
    opts = {"quiet": True, "no_warnings": True, "noprogress": True, "socket_timeout": 30, "retries": 5}
    if FFMPEG:
        opts["ffmpeg_location"] = str(Path(FFMPEG).parent)
    deno = Path.home() / ".deno" / "bin"
    if not shutil.which("deno") and (deno / "deno").exists():   # the install script puts it here, off the PATH
        os.environ["PATH"] = f"{deno}{os.pathsep}{os.environ.get('PATH', '')}"
    opts.update(extra)
    return opts


def load_channels():
    """[(channel url, [categories])] from podcast_channels.json, each channel once."""
    try:
        data = json.loads(PODCAST_CHANNELS_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        raise ValueError(f"Could not read {PODCAST_CHANNELS_FILE.name}: {e}")
    found = {}
    for category, urls in (data.items() if isinstance(data, dict) else [("podcasts", data)]):
        for url in urls if isinstance(urls, list) else []:
            if isinstance(url, str) and url.startswith("http"):
                found.setdefault(url.rstrip("/"), []).append(str(category))
    if not found:
        raise ValueError(f"{PODCAST_CHANNELS_FILE.name} has no channel links.")
    return list(found.items())


def safe_name(text, limit=80):
    return re.sub(r"\s+", " ", re.sub(r"[^\w .()-]", "", str(text))).strip()[:limit] or "untitled"


def json3_to_srt(raw):
    """YouTube's json3 captions -> SRT. Rolling auto-captions become one cue per line, each ending when the next starts."""
    events = []
    for ev in json.loads(raw).get("events", []):
        if "segs" not in ev or "tStartMs" not in ev:
            continue
        text = re.sub(r"\s+", " ", "".join(seg.get("utf8", "") for seg in ev["segs"])).strip()
        if text:
            events.append([ev["tStartMs"] / 1000, (ev["tStartMs"] + ev.get("dDurationMs", 2000)) / 1000, text])
    events.sort(key=lambda e: e[0])
    out = []
    for i, (a, b, text) in enumerate(events):
        nxt = next((e[0] for e in events[i + 1:] if e[0] > a), None)
        if nxt is not None:
            b = min(b, nxt)
        if b - a < 0.05:
            b = a + 0.05
        stamp_ = lambda t: clock(t).replace(".", ",")
        out.append(f"{len(out) + 1}\n{stamp_(a)} --> {stamp_(b)}\n{html.unescape(text)}\n")
    return "\n".join(out)


def english_subtitles(ydl, info):
    """(kind, json3 text) for the best English track: uploaded subtitles first, then YouTube's automatic ones
    (only when the episode itself is in English, so a machine translation is never used). None if there is none."""
    manual = info.get("subtitles") or {}
    auto = info.get("automatic_captions") or {}
    lang = str(info.get("language") or "")
    picks = [("subtitles", manual, k) for k in sorted(manual) if re.fullmatch(r"en(-[A-Za-z]+)?", k)]
    if not lang or lang.startswith("en"):
        picks += [("auto captions", auto, k) for k in ("en-orig", "en") if k in auto]
    for kind, tracks, key in picks:
        fmt = next((f for f in tracks[key] if f.get("ext") == "json3" and f.get("url")), None)
        if not fmt:
            continue
        try:
            raw = ydl.urlopen(fmt["url"]).read().decode("utf-8", "replace")
            srt = json3_to_srt(raw)
        except Exception as e:
            log("subtitle fetch failed:", key, e, flush=True)
            continue
        if srt.count("-->") >= 50:
            return kind, srt
    return None


def pick_podcast_episode(url, categories, avoid_videos, say, step=lambda frac: None):
    """One episode of this channel with English subtitles, saved as an SRT. None if none of a few tries has any."""
    import yt_dlp
    rng = secrets.SystemRandom()
    with yt_dlp.YoutubeDL(ydl_options(extract_flat="in_playlist", playlistend=40)) as ydl:
        listing = ydl.extract_info(url + "/videos", download=False)
    channel = listing.get("channel") or listing.get("uploader") or listing.get("title") or url.rsplit("@", 1)[-1]
    channel = re.sub(r"\s*-\s*Videos$", "", str(channel))
    videos = [e for e in listing.get("entries") or [] if e and e.get("id") and e["id"] not in avoid_videos
              and (not e.get("duration") or e["duration"] >= PODCAST_MIN_MINUTES * 60)]
    rng.shuffle(videos)
    step(0.2)   # the channel's upload list is read
    with yt_dlp.YoutubeDL(ydl_options()) as ydl:
        for k, entry in enumerate(videos[:4]):
            check_cancel()
            step(0.2 + 0.2 * k)
            say(f"{channel}: checking subtitles of “{entry.get('title') or entry['id']}”")
            try:
                info = ydl.extract_info(f"https://www.youtube.com/watch?v={entry['id']}", download=False)
            except Exception as e:
                log("podcast info failed:", entry["id"], e, flush=True)
                continue
            if info.get("is_live") or (info.get("duration") or 0) < PODCAST_MIN_MINUTES * 60:
                continue
            found = english_subtitles(ydl, info)
            if not found:
                continue
            kind, srt = found
            need_storage()
            folder = PODCAST_DIR / safe_name(channel, 60)
            folder.mkdir(parents=True, exist_ok=True)
            stem = f"{safe_name(info.get('title'), 90)} [{info['id']}]"
            (folder / f"{stem}.srt").write_text(srt, encoding="utf-8")
            return {"path": str(folder / f"{stem}.mp4"), "srt": str(folder / f"{stem}.srt"),
                    "url": info.get("webpage_url") or f"https://www.youtube.com/watch?v={info['id']}",
                    "video_id": info["id"], "channel": str(channel), "title": str(info.get("title") or ""),
                    "label": f"{channel} - {info.get('title') or info['id']}"[:150], "category": categories[0],
                    "categories": categories, "duration": info.get("duration") or 0, "captions": kind}
    return None


def podcast_window(srt_text):
    """(start, end) seconds of the excerpt that goes into the prompt: a random PODCAST_WINDOW_MIN minutes,
    past the first 3 minutes (intros and ads), or the whole thing when the episode is short."""
    cues = cue_times(srt_text)
    if not cues:
        return 0.0, 0.0
    total, span = cues[-1][1], PODCAST_WINDOW_MIN * 60
    if total <= span + 360:
        return 0.0, total + 1
    start = secrets.SystemRandom().uniform(180, total - span - 60)
    return round(start, 1), round(start + span, 1)


def run_podcast_pick(reroll, gen, source="site"):
    """Background job: fill STATE["podcasts"] with PODCAST_COUNT new episodes. The bar moves inside every channel too:
    reading its upload list, then each episode whose subtitles are checked."""
    begin_job(None, gen)
    chosen = []

    def say(message, progress=None):
        PODPICK["message"] = message
        if progress is not None:
            PODPICK["progress"] = progress

    def step(frac):
        PODPICK["progress"] = max(PODPICK["progress"], int(min(99, (len(chosen) + min(frac, 0.95)) / PODCAST_COUNT * 100)))

    try:
        channels = load_channels()
        rng = secrets.SystemRandom()
        rng.shuffle(channels)
        with STATE_LOCK:
            rot = STATE.setdefault("rotation", {"shows": {}, "seasons": {}})
            used_ch, used_videos = dict(rot.get("channels", {})), set(rot.get("videos", []))
            showing = {e["channel_url"] for e in STATE.get("podcasts", {}).get("episodes", [])}
        if reroll:   # random, but away from the ones on screen
            channels.sort(key=lambda c: c[0] in showing)
        else:        # the channel used longest ago first; never used = first of all
            channels.sort(key=lambda c: used_ch.get(c[0], 0))
        for url, cats in channels:
            if len(chosen) == PODCAST_COUNT:
                break
            check_cancel()
            say(f"Looking at {url.rsplit('/', 1)[-1]} ({len(chosen)} of {PODCAST_COUNT} found)")
            step(0.02)
            try:
                ep = pick_podcast_episode(url, cats, used_videos, say, step)
            except Cancelled:
                raise
            except Exception as e:
                log("podcast channel skipped:", url, e, flush=True)
                continue
            if ep:
                ep["channel_url"] = url
                ep["window"] = podcast_window(Path(ep["srt"]).read_text(encoding="utf-8"))
                chosen.append(ep)
        if not chosen:
            raise ValueError("None of the channels had a recent long episode with English subtitles "
                             "(or YouTube refused: is yt-dlp up to date and Deno installed?).")
        with STATE_LOCK:
            rot = STATE.setdefault("rotation", {"shows": {}, "seasons": {}})
            rch, rvid = rot.setdefault("channels", {}), rot.setdefault("videos", [])
            for ep in chosen:
                rot["n"] = rot.get("n", 0) + 1
                rch[ep["channel_url"]] = rot["n"]
                rvid.append(ep["video_id"])
            del rvid[:-2000]
            STATE["podcasts"] = {"date": time.strftime("%Y-%m-%d"), "episodes": chosen}
            items = STATE.setdefault("podcast_items", {})
            for ep in chosen:
                items[ep["path"]] = ep
            save_state()
        PODPICK.update(state="done", progress=100, message=f"Found {len(chosen)} episodes.", error="")
        d = podcast_batch()
        if d:
            info = "\n".join(f"- {e['label'][:70]}" for e in d["episodes"])
            notify("Podcasts picked", f"{len(d['episodes'])} podcast episodes are ready. Copy the prompt for Claude.",
                   tg=source != "tg", doc=(f"clipper-podcasts-{time.strftime('%Y-%m-%d-%H%M')}.txt", d["text"]),
                   tg_text=f"{len(d['episodes'])} podcasts picked\n{info}\n\nGive the .txt to Claude, then send me the shorts.json.")
    except Exception as e:
        PODPICK.update(state="failed", error="Cancelled." if isinstance(e, Cancelled) else (str(e) or type(e).__name__))


def start_podcast_pick(reroll, source="site"):
    status = podcast_status()
    if not status["ok"]:
        raise ValueError("Podcasts need: " + ", ".join(status["missing"]) + "\n" + status["hint"])
    with PODPICK_LOCK:
        if PODPICK["state"] == "working":
            return dict(PODPICK)
        PODPICK.update(state="working", progress=0, message="Starting...", error="")
        threading.Thread(target=run_podcast_pick, args=(reroll, CANCEL["gen"], source), daemon=True).start()
    return dict(PODPICK)


def podcast_batch():
    """Today's podcast prompt (same shape as today_batch), or None if no podcasts were picked today."""
    with STATE_LOCK:
        pod = json.loads(json.dumps(STATE.get("podcasts") or {}))
        used = {p: set(v.get("used", [])) for p, v in STATE["episodes"].items()}
    if not pod.get("episodes"):   # the latest pick, whatever day it was made: podcasts are not one-a-day
        return None
    parts, out = [], []
    for ep in pod["episodes"]:
        try:
            lines = script_lines(Path(ep["srt"]).read_text(encoding="utf-8"))
        except OSError:
            continue
        a, b = ep.get("window") or (0, 1e9)
        inside = [l for l in lines if a <= seconds(l[0]) <= b]
        fresh = [l for l in inside if l[0] not in used.get(ep["path"], set())]
        out.append({**{k: ep.get(k) for k in ("label", "channel", "title", "url", "path", "category", "captions")},
                    "lines": len(inside), "fresh": len(fresh), "used": len(inside) - len(fresh),
                      "from": clock(a)[:8], "to": clock(min(b, seconds(lines[-1][0]) if lines else b))[:8],
                    "downloaded": Path(ep["path"]).is_file()})
        parts.append(f"=== FILE: {ep['path']} ===\n" + "\n".join(f"[{st} +{n:.1f}s] {t}" for st, n, t in fresh))
    if not out:
        return None
    prompt = (PODCAST_PROMPT.replace("{EPISODES}", str(len(out))).replace("{PER}", str(PODCAST_SHORTS_PER))
              .replace("{TOTAL}", str(len(out) * PODCAST_SHORTS_PER))
              .replace("{MIN}", str(PODCAST_MIN_SECONDS)).replace("{MAX}", str(PODCAST_MAX_SECONDS)))
    return {"date": pod["date"], "episodes": out, "text": prompt + "\n" + "\n\n".join(parts)}


def podcast_overview():
    return {"status": podcast_status(), "job": dict(PODPICK), "batch": podcast_batch(), "pending": pod_pending()}


def podcast_roots():
    """Every folder a podcast SRT may live in: the current one, the drive's and the one next to the script. Clipper
    started before the drive was mounted uses the second; the saved paths then still point at the first."""
    roots = []
    for r in (PODCAST_DIR, DRIVE / "clipper" / "youtube", APP_DIR / "podcasts"):
        try:
            r = r.resolve()
        except OSError:
            continue
        if r not in roots:
            roots.append(r)
    return roots


def find_podcast_srt(track_path):
    """The SRT behind a podcast track. Found where it was saved, or, if that folder moved, by its video id."""
    p = Path(track_path)
    roots = podcast_roots()
    try:
        rp = p.resolve()
    except OSError:
        rp = p
    if rp.suffix == ".srt" and any(r in rp.parents for r in roots) and rp.is_file():
        return rp
    m = re.search(r"\[([\w-]{11})\]\.srt$", p.name)
    if m:
        tail = f"[{m.group(1)}].srt"
        for r in roots:
            if r.is_dir():
                hit = next((x for x in r.rglob("*.srt") if x.name.endswith(tail)), None)
                if hit:
                    return hit
    return None


def podcast_srt(track):
    """The text of a podcast subtitle track ('srt:<path>'), only from inside the podcast folders."""
    path = find_podcast_srt(track[4:])
    if not path:
        raise ValueError("The subtitle file of this YouTube episode is missing (was it saved on a drive that is not mounted?)")
    return decode(path.read_bytes())


def refetch_podcast_srt(clip):
    """Download the episode's English subtitles from YouTube again and save them where the clip expects them."""
    if importlib.util.find_spec("yt_dlp") is None or not clip.get("url"):
        return None
    import yt_dlp
    with yt_dlp.YoutubeDL(ydl_options()) as ydl:
        info = ydl.extract_info(clip["url"], download=False)
        found = english_subtitles(ydl, info)
    if not found:
        return None
    need_storage()
    dest = Path(str(clip.get("track", ""))[4:]) if str(clip.get("track", "")).startswith("srt:") else None
    if not dest or not any(r in dest.resolve().parents for r in podcast_roots()):
        dest = Path(clip["file"]).with_suffix(".srt")
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(found[1], encoding="utf-8")
    return found[1]


DOWNLOAD_LOCK = threading.Lock()


def download_podcast(path, report):
    """Fetch a podcast episode's video (up to 720p) to `path`. report(percent, message) as it goes; the clip's Stop
    or Cancel all stops it (the half file is kept, and the next try resumes it)."""
    with STATE_LOCK:
        item = dict(STATE.get("podcast_items", {}).get(path) or {})
    if not item:
        raise ValueError("This podcast episode is not known any more. Pick podcasts again.")
    need_storage()
    if PODCAST_DIR.resolve() not in Path(path).resolve().parents:
        raise ValueError(f"This episode belongs in a folder that is not available now ({Path(path).parent}). "
                         f"Is {DRIVE} mounted?")
    if importlib.util.find_spec("yt_dlp") is None:
        raise ValueError('yt-dlp is not installed. Run: pip install -U "yt-dlp[default]"')
    import yt_dlp
    seen = []

    def hook(d):
        check_cancel()   # raising here stops yt-dlp mid-download
        if d.get("status") != "downloading":
            return
        name = d.get("filename") or ""
        if name not in seen:
            seen.append(name)
        part = seen.index(name)                    # the video stream first, then the audio
        total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
        frac = (d.get("downloaded_bytes") or 0) / total if total else 0
        pct = int(frac * 90) if part == 0 else 90 + int(frac * 9)
        speed, eta = d.get("speed"), d.get("eta")
        extra = (f" · {speed / 1048576:.1f} MB/s" if speed else "") + (f" · {int(eta) // 60}:{int(eta) % 60:02d} left" if eta else "")
        report(min(pct, 99), f"Downloading {'video' if part == 0 else 'audio'} (720p){extra}")

    report(0, "Downloading (720p)")
    opts = ydl_options(format=PODCAST_FORMAT, merge_output_format="mp4", noplaylist=True, continuedl=True,
                       outtmpl=str(Path(path).with_suffix("")) + ".%(ext)s", progress_hooks=[hook],
                       postprocessors=[{"key": "FFmpegVideoRemuxer", "preferedformat": "mp4"}])
    with DOWNLOAD_LOCK:
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                ydl.download([item["url"]])
        except Cancelled:
            raise
        except Exception as e:
            check_cancel()   # an error caused by the cancel is reported as the cancel
            raise ValueError(f"Download failed: {str(e)[-300:]}")
    if not Path(path).is_file():
        raise ValueError("The download finished but the .mp4 is missing.")
    report(100, "Downloaded")


def queue_shorts(text, limit=0):
    text = re.sub(r"^\s*```(?:json)?|```\s*$", "", text.strip())
    try:
        data = json.loads(text)
    except ValueError as e:
        raise ValueError(f"That is not valid JSON: {e}")
    if isinstance(data, dict):
        data = data.get("shorts", [data])
    if not isinstance(data, list) or not data:
        raise ValueError('Expected {"shorts": [{"file": "...", "title": "...", "timestamps": ["00:01:02"]}]}')
    if len(data) > 100:
        raise ValueError("Too many shorts at once (limit 100).")
    with LOCK:
        labels = {it["path"]: it["label"] for it in ITEMS.values() if it["path"]}
    with STATE_LOCK:
        pods = json.loads(json.dumps(STATE.get("podcast_items", {})))
    labels.update({p: v["label"] for p, v in pods.items()})
    by_name = {}
    for p in labels:
        by_name.setdefault(os.path.basename(p), []).append(p)
    with STATE_LOCK:
        tracks = {e["path"]: e["track"] for e in STATE["today"].get("episodes", [])}
        used = {p: set(v.get("used", [])) for p, v in STATE["episodes"].items()}
    scripts, added, skipped = {}, [], []
    for n, entry in enumerate(data, 1):
        if limit and len(added) >= limit:   # a test: stop at the first short that works
            break
        title = str(entry.get("title") or f"Short {n}")[:120] if isinstance(entry, dict) else f"Short {n}"
        try:
            if not isinstance(entry, dict):
                raise ValueError("not a JSON object")
            f = str(entry.get("file", "")).strip()
            path = f if f in labels else None
            if not path and len(by_name.get(os.path.basename(f), [])) == 1:
                path = by_name[os.path.basename(f)][0]  # path got mangled but the file name is unique
            if not path:
                raise ValueError(f"file not found in the library: {f!r}")
            stamps = entry.get("timestamps")
            if not isinstance(stamps, list) or not stamps or not all(isinstance(t, str) for t in stamps):
                raise ValueError('needs a "timestamps" list')
            norm = []
            for t in stamps:
                m = re.search(TIME, t)
                if not m:
                    raise ValueError(f"bad timestamp {t!r}")
                norm.append(stamp(m.group(0)))
            if path not in scripts:
                track = ("srt:" + pods[path]["srt"]) if path in pods else (tracks.get(path) or default_track(path))
                if not track:
                    raise ValueError("this episode has no text subtitle track")
                raw = subtitle_raw(path, track)
                scripts[path] = (track, raw, {st for st, _, _ in script_lines(raw)}, cue_times(raw))
            track, raw, known, cues = scripts[path]
            invented = [t for t in norm if t not in known]
            if invented:
                raise ValueError("timestamps not in the subtitles: " + ", ".join(invented[:5]))
            reused = [t for t in norm if t in used.get(path, set())]
            if reused:
                raise ValueError("lines already used in another short: " + ", ".join(reused[:5]))
            segments = merge_touching(build_segments("\n".join(norm), "next", lambda: cues))
            used.setdefault(path, set()).update(norm)
            added.append({"id": secrets.token_hex(6), "file": path, "track": track, "label": labels[path],
                          "title": title, "stamps": norm, "segments": [[a, b] for a, b in segments],
                          "length": int(round(sum(b - a for a, b in segments))), "created": time.time(),
                          "state": "queued", "status": "Waiting...", "progress": 0, "error": "", "output": "",
                          "blur": "", "blur_state": "", "blur_progress": 0, "blur_error": "", **REFRAME_FIELDS,
                          **({"podcast": True, **{k: pods[path].get(k, "") for k in ("channel", "url", "category")}}
                             if path in pods else {})})
        except (ValueError, OSError, subprocess.TimeoutExpired) as e:
            skipped.append(f"Short {n} ({title}): {e}")
    if added:
        with STATE_LOCK:
            for c in added:
                ep = episode_state(c["file"])
                ep["used"] = sorted(set(ep["used"]) | set(c["stamps"]))
            for path in {c["file"] for c in added}:
                episode_state(path)["picked"] += 1
            STATE["clips"].extend(added)
            save_state()
        wake_queue()
    return {"added": len(added), "skipped": skipped, "ids": [c["id"] for c in added]}


def find_clip(clip_id):
    """Call with STATE_LOCK held."""
    clip = next((c for c in STATE["clips"] if c["id"] == clip_id), None)
    if clip is None:
        raise ValueError("Clip not found.")
    return clip


def run_clip(clip, gen=None):
    key = (clip["id"], "cut")
    token = begin_job(key, gen)

    def report(percent, message):
        clip["progress"], clip["status"] = percent, f"{message}... {percent}%"

    old, old_blur, old_reframe = clip.get("output"), clip.get("blur"), clip.get("reframe")
    try:
        if not FFMPEG:
            raise ValueError("ffmpeg is not installed. Run: sudo apt install ffmpeg")
        if clip.get("podcast") and not Path(clip["file"]).is_file():
            download_podcast(clip["file"], report)   # first short from this episode: fetch the video (720p)
        if not clip.get("tailed"):
            report(0, "Listening for the last line")
            try:
                cues = cue_entries(subtitle_raw(clip["file"], clip["track"]))
                segs = trim_tail(clip["file"], clip["segments"], cues)
            except Exception as e:   # no numpy, no audio, no subtitles: the clip is simply left as it was
                log("tail trim skipped:", e, flush=True)
                segs = clip["segments"]
            check_cancel()
            with STATE_LOCK:
                clip.update(segments=segs, length=int(round(sum(b - a for a, b in segs))), tailed=True)
        with ENCODE_LOCK:  # stage 1 is only a cut: same shape as the source, no crop, no captions
            check_cancel()
            name = render(clip["file"], file_base(f"{clip['label']} - {clip['title']}"),
                          [tuple(s) for s in clip["segments"]], True, report)[0]
        with STATE_LOCK:
            if stopped(gen):   # finished just as it was cancelled: the canceller already set the clip's state
                (CLIPS_DIR / name).unlink(missing_ok=True)
                return
            # an edit makes the blurred version, the face analysis and the reframed short out of date,
            # so they go; the buttons make new ones
            clip.update(output=name, blur="", blur_state="", blur_progress=0, blur_error="",
                        state="done", status="done", progress=100, error="", manual=[], **REFRAME_FIELDS)
            save_state()
        analysis_path(clip["id"]).unlink(missing_ok=True)
        live_path(clip["id"]).unlink(missing_ok=True)
        LIVE_LAST.pop(clip["id"], None)
        for f in (old, old_blur, old_reframe):
            if f and f != name:
                (CLIPS_DIR / f).unlink(missing_ok=True)
    except Exception as e:  # keep the worker alive whatever happens
        with STATE_LOCK:
            if stopped(gen):  # the canceller already set this clip's state and gave its lines back
                return
            clip.update(state="failed", status="failed", progress=100, error=str(e) or type(e).__name__)
            if not old:  # never produced: give its lines back
                ep = episode_state(clip["file"])
                ep["used"] = sorted(set(ep["used"]) - set(clip["stamps"]))
            save_state()
    finally:
        end_job(key, token)


DL_WAKE = threading.Event()


def wake_queue():
    QUEUE_WAKE.set()
    DL_WAKE.set()


def needs_download(c):
    """A YouTube clip whose episode video is not on disk yet."""
    return bool(c.get("podcast")) and not Path(c["file"]).is_file()


def queue_worker():
    """Cuts clips one at a time, in order, skipping the ones whose YouTube video is still downloading: the download
    worker fetches those in parallel and hands them back, so a long download never holds up the shows behind it."""
    while True:
        QUEUE_WAKE.clear()
        with STATE_LOCK:
            clip = next((c for c in STATE["clips"] if c["state"] == "queued" and not needs_download(c)), None)
            if clip:
                clip.update(state="working", status="Starting...", progress=0, error="")
                gen = CANCEL["gen"]
        if clip:
            run_clip(clip, gen)
        else:
            QUEUE_WAKE.wait(5)


def run_download(clip, gen):
    key = (clip["id"], "cut")   # the clip's Stop and Cancel all stop a download like a cut
    token = begin_job(key, gen)

    def report(percent, message):
        clip["progress"], clip["status"] = percent, f"{message}... {percent}%"
    try:
        download_podcast(clip["file"], report)
        with STATE_LOCK:
            if stopped(gen):
                return
            clip.update(state="queued", status="Downloaded, waiting to be cut", progress=0, error="")
            save_state()
        wake_queue()
    except Exception as e:
        with STATE_LOCK:
            if stopped(gen):   # the canceller already set the clip's state
                return
            clip.update(state="failed", status="failed", progress=100, error=str(e) or type(e).__name__)
            if not clip.get("output"):   # never produced: give its lines back
                ep = episode_state(clip["file"])
                ep["used"] = sorted(set(ep["used"]) - set(clip["stamps"]))
            save_state()
    finally:
        end_job(key, token)


def download_worker():
    """Fetches YouTube episodes for queued clips (one download at a time) while other clips are cut and analysed."""
    while True:
        DL_WAKE.clear()
        with STATE_LOCK:
            clip = next((c for c in STATE["clips"] if c["state"] == "queued" and needs_download(c)), None)
            if clip:
                clip.update(state="working", status="Downloading...", progress=0, error="")
                gen = CANCEL["gen"]
        if clip:
            run_download(clip, gen)
        else:
            DL_WAKE.wait(5)


def edit_clip(body):
    segs = body.get("segments")
    if not isinstance(segs, list) or not 0 < len(segs) <= 200:
        raise ValueError("Bad segments.")
    clean = []
    for s in segs:
        if not isinstance(s, list) or len(s) != 2:
            raise ValueError("Bad segment.")
        a, b = float(s[0]), float(s[1])
        if not (math.isfinite(a) and math.isfinite(b)) or a < 0 or not 0.1 <= b - a <= 600:
            raise ValueError(f"Bad segment {clock(a)} to {clock(b)}.")
        clean.append([round(a, 3), round(b, 3)])
    style = check_style(body.get("style"))
    with STATE_LOCK:
        clip = find_clip(body.get("id"))
        if clip["state"] in ("queued", "working"):
            raise ValueError("That clip is still in the queue.")
        if clip.get("blur_state") == "working":
            raise ValueError("Wait for the blurred version to finish first.")
        if "working" in (clip.get("analysis_state"), clip.get("reframe_state")):
            raise ValueError("Wait for the reframe to finish first.")
        clip.update(segments=clean, length=int(round(sum(b - a for a, b in clean))), state="queued",
                    status="Waiting...", progress=0, error="", style=style, tailed=not body.get("retail"))
        save_state()
        result = dict(clip)
    wake_queue()
    return result


def blur_target(q):
    """The clip, or the per-episode batch short, a blurred version is for, plus its source details."""
    if q.get("batch"):
        batch = BATCHES.get(str(q.get("batch")))
        try:
            short = batch["shorts"][int(q.get("index", -1))]
        except (TypeError, IndexError, ValueError):
            raise ValueError("Short not found (was the service restarted?)")
        if not short.get("file"):
            raise ValueError("That short has not finished yet.")
        return short, (batch["video"], batch["track"], short["segments"],
                       f"{batch['label']} - {short['title']}", DEFAULT_STYLE), None
    with STATE_LOCK:
        clip = find_clip(q.get("id"))
        if clip["state"] != "done":
            raise ValueError("Wait for the clip to finish first.")
        source = (clip["file"], clip["track"], [list(x) for x in clip["segments"]],
                  f"{clip['label']} - {clip['title']}", clip_style(clip))

    def saved():
        with STATE_LOCK:
            save_state()
    return clip, source, saved


def make_blur(q):
    target, source, saved = blur_target(q)
    start_blur(target, *source, saved=saved)
    return blur_status(target)


def preview(q):
    if not FFMPEG:
        raise ValueError("ffmpeg is not installed.")
    with STATE_LOCK:
        clip = dict(find_clip(q.get("id")))
    a, b = float(q.get("a", "")), float(q.get("b", ""))
    if not (math.isfinite(a) and math.isfinite(b)) or b <= a or b - a > 600:
        raise ValueError("Bad range.")
    start, end = max(0.0, a - PREVIEW_PAD), b + PREVIEW_PAD
    need_storage()
    CLIPS_DIR.mkdir(parents=True, exist_ok=True)
    for old in CLIPS_DIR.glob(".preview-*.mp4"):
        try:
            if time.time() - old.stat().st_mtime > 3600:
                old.unlink()
        except OSError:
            pass
    name = f".preview-{secrets.token_hex(6)}.mp4"
    with PREVIEW_LOCK:  # small and fast, so it doesn't wait behind the encode queue
        run_ffmpeg(["-ss", f"{start:.3f}", "-i", clip["file"], "-t", f"{end - start:.3f}",
                    "-map", "0:V:0", "-map", "0:a:0?", "-sn", "-dn", "-map_chapters", "-1",
                    "-vf", "scale=-2:360", "-c:v", "libx264", "-preset", "ultrafast", "-crf", "30",
                    "-pix_fmt", "yuv420p", "-ac", "2", "-c:a", "aac", "-b:a", "96k",
                    "-movflags", "+faststart", str(CLIPS_DIR / name)])
    try:
        raw = subtitle_raw(clip["file"], clip["track"]) if clip.get("track") else ""
    except (ValueError, OSError, subprocess.TimeoutExpired):
        raw = ""
    cues = [[s, e, t] for s, e, t in cue_entries(raw) if e > start and s < end]
    return {"name": name, "start": start, "end": end, "cues": cues}


def save_clip_style(body):
    """Captions / sharpness / flip / volume for one clip, without cutting it again (the next reframe uses them)."""
    style = check_style(body.get("style"))
    with STATE_LOCK:
        clip = find_clip(body.get("id"))
        clip["style"] = style
        save_state()
    return {"style": style}


def recent_clips():
    """The newest 150 clips, plus every clip that is posted or on the Re-edit page."""
    with STATE_LOCK:
        keep = {i for r in STATE["redit"] for i in r["ids"]}
        ordered = sorted(STATE["clips"], key=lambda c: -c["created"])
        clips = json.loads(json.dumps([c for n, c in enumerate(ordered)
                                       if n < 150 or c["id"] in keep or c.get("verdict") == "post"]))
    for c in clips:   # the same title and description the Telegram bot sends, for the copy buttons
        c["post_title"], c["post_desc"] = post_text(c)
        c["style"] = clip_style(c)
        c["track_label"] = "" if c.get("imported") else track_label(c["file"], c["track"])
    return clips


# ---------------------------------------------------------------- reframe (YOLO faces + mouth tracking)
# Stage 1 cuts a plain clip. Stage 2 (this section) reads that clip: YOLO finds the faces, a landmark model
# finds each face's lips, and whoever's mouth is moving is the speaker. The 9:16 window then follows the
# speaker at the SAME scale as the source (no zoom): it only slides, never leaves the picture, and keeps the
# speaker's face clear of the window's edges. Everything tunable is in this block.

ANALYZE_FPS = 12        # faces are looked at this many times a second (cut detection looks at every frame)
YOLO_IMGSZ = 960        # YOLO input size; bigger finds smaller faces but is slower
YOLO_CONF = 0.40        # YOLO confidence needed to call something a face
MIN_FACE = 0.03         # ignore faces shorter than this fraction of the frame height
MAX_FACES = 6           # per frame
CUT_DIFF = 18           # average pixel change (0-255) between neighbouring frames that counts as a hard cut
TALK_STD = 0.008        # how much the lips wobble (as a fraction of face height) before it counts as talking
ACT_WINDOW = 0.45       # seconds either side of a moment that are used to judge talking
MIN_TURN = 0.7          # seconds someone has to keep talking before the camera moves to them
FACE_SMOOTH = 0.5       # seconds of smoothing on a face's position
CAM_SMOOTH = 0.1        # seconds of easing when the camera moves from one person to another (smaller = snappier)
EDGE_MARGIN = 0.06      # share of the window's width kept clear around the speaker's face

FACE_MODEL_URL = "https://github.com/akanametov/yolo-face/releases/download/1.0.0/yolov11n-face.pt"
LANDMARK_URL = ("https://storage.googleapis.com/mediapipe-models/face_landmarker/face_landmarker/"
                "float16/1/face_landmarker.task")
# Landmark numbers (of the 478 the model gives) that are drawn as dots: outline, brows, eyes, nose, lips.
DOT_IDS = [10, 297, 284, 389, 454, 361, 397, 379, 400, 152, 176, 150, 172, 132, 234, 162, 54, 67,
           70, 63, 105, 66, 107, 336, 296, 334, 293, 300,
           33, 160, 158, 133, 153, 144, 362, 385, 387, 263, 373, 380,
           168, 6, 1, 4,
           61, 40, 37, 267, 270, 291, 321, 314, 84, 91, 78, 81, 13, 311, 308, 402, 14, 178]

ANALYZE_LOCK = threading.Lock()   # one analysis at a time (YOLO is heavy)
LIVE = {}                         # clip id -> the frame being analysed right now (small JPEG + its faces), for the live view
LIVE_WIDTH = 640                  # longest side of those live frames, in pixels
VISION_LOCK = threading.Lock()
_VISION = {}


def vision_status():
    pkgs = {"cv2": "opencv-python-headless", "numpy": "numpy", "ultralytics": "ultralytics", "mediapipe": "mediapipe"}
    missing = [p for m, p in pkgs.items() if importlib.util.find_spec(m) is None]
    return {"ok": not missing and bool(FFMPEG), "missing": missing, "ffmpeg": bool(FFMPEG),
            "hint": ("pip install " + " ".join(missing)) if missing else ""}


MODELS = {"state": "idle", "progress": 0, "message": "Not loaded yet", "error": ""}   # for the Models node


def fetch_model(url, path, label="model", lo=0, hi=100):
    if path.exists():
        return path
    MODELS_DIR.mkdir(exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".part")

    def hook(blocks, size, total):
        got = blocks * size
        frac = min(got / total, 1) if total > 0 else 0
        MODELS.update(progress=int(lo + (hi - lo) * frac),
                      message=f"Downloading {label}: {got / 1048576:.1f}" + (f" of {total / 1048576:.1f} MB" if total > 0 else " MB"))
    try:
        urllib.request.urlretrieve(url, tmp, hook)
        os.replace(tmp, path)
    except Exception as e:
        tmp.unlink(missing_ok=True)
        raise ValueError(f"Could not download {path.name} ({e}). Download {url} yourself and save it as {path}")
    return path


def make_mesh(lo=45, hi=80):
    """A function that takes an RGB image of one face and returns its 478 (x, y) landmarks, 0..1, or None."""
    import mediapipe as mp
    from mediapipe.tasks.python import BaseOptions, vision
    path = fetch_model(LANDMARK_URL, MODELS_DIR / "face_landmarker.task", "face landmark model", lo, hi)
    MODELS.update(progress=92, message="Loading the face landmark model")
    landmarker = vision.FaceLandmarker.create_from_options(vision.FaceLandmarkerOptions(
        base_options=BaseOptions(model_asset_path=str(path)), running_mode=vision.RunningMode.IMAGE, num_faces=1,
        min_face_detection_confidence=0.3, min_face_presence_confidence=0.3))

    def run(rgb):
        result = landmarker.detect(mp.Image(image_format=mp.ImageFormat.SRGB, data=rgb))
        return [(p.x, p.y) for p in result.face_landmarks[0]] if result.face_landmarks else None
    return run


def vision():
    """Load OpenCV, YOLO and the landmark model once (the first Reframe takes a little while). MODELS shows how far."""
    with VISION_LOCK:
        if not _VISION:
            try:
                MODELS.update(state="working", progress=2, message="Importing OpenCV, NumPy and Ultralytics", error="")
                import cv2
                import numpy
                from ultralytics import YOLO
                weights = fetch_model(FACE_MODEL_URL, MODELS_DIR / "yolo-face.pt", "YOLO face weights", 5, 40)
                MODELS.update(progress=42, message="Loading YOLO into memory")
                yolo = YOLO(str(weights))
                mesh = make_mesh(45, 88)
                _VISION.update(cv2=cv2, np=numpy, yolo=yolo, mesh=mesh)
                MODELS.update(state="ready", progress=100, message="YOLO face + landmark model loaded")
            except Exception as e:
                MODELS.update(state="failed", error=str(e) or type(e).__name__, message="Loading failed")
                raise
        return _VISION


def load_models_async():
    status = vision_status()
    if not status["ok"]:
        raise ValueError("Missing: " + (status["hint"] or "ffmpeg"))
    if MODELS["state"] in ("working", "ready"):
        return dict(MODELS)
    MODELS.update(state="working", progress=0, message="Starting", error="")
    threading.Thread(target=lambda: _safe(vision), daemon=True).start()
    return dict(MODELS)


def _safe(fn):
    try:
        fn()
    except Exception as e:
        log("models:", e)


def iou(a, b):
    w = max(0, min(a[2], b[2]) - max(a[0], b[0]))
    h = max(0, min(a[3], b[3]) - max(a[1], b[1]))
    union = (a[2] - a[0]) * (a[3] - a[1]) + (b[2] - b[0]) * (b[3] - b[1]) - w * h
    return w * h / union if union > 0 else 0.0


class FaceTracker:
    """Gives a face the same id from one look to the next (nearest overlapping box). Reset on a hard cut."""

    def __init__(self):
        self.alive, self.next = {}, 1

    def reset(self):
        self.alive = {}

    def update(self, boxes, k):
        pairs = []
        for j, b in enumerate(boxes):
            for tid, (tb, tk) in self.alive.items():
                size = max(b[2] - b[0], tb[2] - tb[0], 1)
                near = math.hypot((b[0] + b[2] - tb[0] - tb[2]) / 2, (b[1] + b[3] - tb[1] - tb[3]) / 2) / size
                overlap = iou(b, tb)
                if overlap > 0.1 or near < 0.5:
                    pairs.append((overlap + (1 - min(near, 1)) * 0.3, j, tid))
        ids, used = [None] * len(boxes), set()
        for _, j, tid in sorted(pairs, reverse=True):
            if ids[j] is None and tid not in used:
                ids[j] = tid
                used.add(tid)
        for j, b in enumerate(boxes):
            if ids[j] is None:
                ids[j] = self.next
                self.next += 1
            self.alive[ids[j]] = (b, k)
        self.alive = {t: v for t, v in self.alive.items() if k - v[1] <= 4}  # a face can be missed for a few looks
        return ids


class LiveTalk:
    """A running guess at who is talking while the clip is still being read, only for the live view.
    (The real decision is made at the end by plan_camera, which can also look ahead.)"""

    def __init__(self, rate):
        self.size = max(4, 2 * round(ACT_WINDOW * rate) + 1)   # how many recent looks are judged together
        self.gaps = {}

    def update(self, faces):
        """faces: [{"id", "gap"...}]. Returns the id of the face whose lips wobble the most, or None."""
        best, who = TALK_STD, None
        for f in faces:
            if f["gap"] is None:
                continue
            g = self.gaps.setdefault(f["id"], [])
            g.append(f["gap"])
            del g[:-self.size]
            if len(g) >= 4:
                mean = sum(g) / len(g)
                wobble = math.sqrt(sum((x - mean) ** 2 for x in g) / len(g))
                if wobble > best:
                    best, who = wobble, f["id"]
        return who


def read_faces(v, frame):
    """[(box, dots, mouth_gap)] for each face YOLO finds in one frame. dots is flat [x, y, x, y...] in pixels.
    mouth_gap is the opening between the lips as a fraction of the face's height (None if no landmarks)."""
    cv2, np = v["cv2"], v["np"]
    H, W = frame.shape[:2]
    res = v["yolo"].predict(frame, imgsz=YOLO_IMGSZ, conf=YOLO_CONF, verbose=False)[0]
    found = sorted(zip(res.boxes.conf.tolist(), res.boxes.xyxy.tolist()), reverse=True)[:MAX_FACES]
    out = []
    for _, (x1, y1, x2, y2) in found:
        if y2 - y1 < H * MIN_FACE:
            continue
        side = max(x2 - x1, y2 - y1) * 1.5  # the landmark model wants some room around the face
        cx, cy = (x1 + x2) / 2, (y1 + y2) / 2
        a, b, c, d = int(max(0, cx - side / 2)), int(max(0, cy - side / 2)), int(min(W, cx + side / 2)), int(min(H, cy + side / 2))
        dots, gap = [], None
        if c - a > 8 and d - b > 8:
            crop = cv2.cvtColor(frame[b:d, a:c], cv2.COLOR_BGR2RGB)
            if min(crop.shape[:2]) < 256:
                scale = 256 / min(crop.shape[:2])
                crop = cv2.resize(crop, None, fx=scale, fy=scale, interpolation=cv2.INTER_CUBIC)
            pts = v["mesh"](np.ascontiguousarray(crop))
            if pts:
                P = [(a + px * (c - a), b + py * (d - b)) for px, py in pts]
                face_h = math.dist(P[10], P[152])
                if face_h > 1:
                    gap = round(math.dist(P[13], P[14]) / face_h, 4)
                dots = [int(round(P[i][k])) for i in DOT_IDS for k in (0, 1)]
        out.append(([int(x1), int(y1), int(x2), int(y2)], dots, gap))
    return out


def fill_gaps(arr, np):
    """Fill NaNs by joining the neighbouring values; None if there is nothing to join."""
    good = ~np.isnan(arr)
    if not good.any():
        return None
    idx = np.arange(len(arr))
    return np.interp(idx, idx[good], arr[good])


def gauss(values, sigma, bounds, np):
    """Gaussian smoothing that never mixes the two sides of a cut. bounds: [(start, end)] of each shot."""
    out = np.array(values, dtype=float)
    if sigma <= 0.05:
        return out
    r = int(math.ceil(3 * sigma))
    kern = np.exp(-0.5 * (np.arange(-r, r + 1) / sigma) ** 2)
    kern /= kern.sum()
    for a, b in bounds:
        if b > a:
            out[a:b] = np.convolve(np.pad(out[a:b], r, mode="edge"), kern, mode="valid")
    return out


def plan_camera(samples, ts, cuts, W, H):
    """Who is talking at each look, and where the crop window goes. Returns the plan as plain JSON data.
    samples[k] = [{"id", "box", "dots", "gap"}], ts[k] = seconds, cuts = seconds a new shot starts."""
    import numpy as np
    n = len(samples)
    rate = (n - 1) / (ts[-1] - ts[0]) if n > 1 and ts[-1] > ts[0] else ANALYZE_FPS
    if W / H >= 9 / 16:  # slide sideways; the window is as tall as the picture, so nothing is zoomed
        axis, cw, ch = 0, int(H * 9 / 16) // 2 * 2, H
        a0, a1, c0, c1, length, win, cross = 0, 2, 1, 3, W, cw, H
    else:                # a narrow picture: slide up and down instead
        axis, cw, ch = 1, W, int(W * 16 / 9) // 2 * 2
        a0, a1, c0, c1, length, win, cross = 1, 3, 0, 2, H, ch, W

    shot = [bisect.bisect_right(cuts, t) for t in ts]
    bounds, start = [], 0
    for k in range(1, n + 1):
        if k == n or shot[k] != shot[start]:
            bounds.append((start, k))
            start = k

    tracks = {}
    for k, faces in enumerate(samples):
        for f in faces:
            tr = tracks.setdefault(f["id"], {"gap": np.full(n, np.nan), "box": np.full((n, 4), np.nan)})
            tr["box"][k] = f["box"]
            tr["gap"][k] = np.nan if f["gap"] is None else f["gap"]

    # How much each face's lips wobble around each moment. Steady (closed, smiling, yawning) is not talking.
    w = max(2, round(ACT_WINDOW * rate))
    for tr in tracks.values():
        tr["act"] = np.zeros(n)
        for k in np.flatnonzero(~np.isnan(tr["box"][:, 0])):
            near = tr["gap"][max(0, k - w):k + w + 1]
            near = near[~np.isnan(near)]
            if len(near) >= max(4, w):
                tr["act"][k] = near.std()

    label = [None] * n
    for k, faces in enumerate(samples):
        best = TALK_STD
        for f in faces:
            if tracks[f["id"]]["act"][k] > best:
                best, label[k] = tracks[f["id"]]["act"][k], f["id"]

    min_run = max(1, round(MIN_TURN * rate))
    guessed = [False] * n  # True where nobody was seen talking: one face is framed anyway and the page marks it yellow
    for a, b in bounds:
        first = next((x for x in label[a:b] if x is not None), None)
        if first is None:  # nobody's mouth moves in this shot: frame the one biggest face, and stay on it
            area = {}
            for k in range(a, b):
                for f in samples[k]:
                    area[f["id"]] = area.get(f["id"], 0) + (f["box"][2] - f["box"][0]) * (f["box"][3] - f["box"][1])
            pick = max(area, key=area.get, default=None)
            for k in range(a, b):
                label[k] = pick
                guessed[k] = pick is not None
        else:              # hold the last speaker through pauses; the shot's first speaker covers its start
            last = first
            for k in range(a, b):
                if label[k] is None:
                    label[k] = last
                else:
                    last = label[k]
        runs = []
        for k in range(a, b):
            if runs and runs[-1][0] == label[k]:
                runs[-1][2] = k + 1
            else:
                runs.append([label[k], k, k + 1])
        for i, run in enumerate(runs):  # a short interruption ("mm-hm") does not steal the camera
            if run[2] - run[1] < min_run and len(runs) > 1:
                run[0] = runs[i - 1][0] if i else runs[1][0]
                label[run[1]:run[2]] = [run[0]] * (run[2] - run[1])

    for tr in tracks.values():  # where each face is, with gaps filled and jitter smoothed
        tr["fill"] = np.stack([fill_gaps(tr["box"][:, j], np) for j in range(4)], axis=1)
        tr["mid"] = gauss((tr["fill"][:, a0] + tr["fill"][:, a1]) / 2, FACE_SMOOTH * rate, bounds, np)

    target = np.full(n, np.nan)
    for k in range(n):
        if label[k] is not None:
            target[k] = tracks[label[k]]["mid"][k]
    for a, b in bounds:  # a shot with nobody in it keeps the middle of the picture
        filled = fill_gaps(target[a:b], np)
        target[a:b] = filled if filled is not None else length / 2
    left = gauss(target, CAM_SMOOTH * rate, bounds, np) - win / 2

    margin = EDGE_MARGIN * win
    for k in range(n):  # the speaker's face plus a margin must sit inside the window
        if label[k] is None:
            continue
        box = tracks[label[k]]["fill"][k]
        low, high = box[a1] + margin - win, box[a0] - margin
        if low <= high:
            left[k] = min(max(left[k], low), high)
    left = np.clip(left, 0, length - win)  # never past the picture's edge

    talking = off = cut = edge = 0
    for k in range(n):
        if label[k] is None:
            continue
        box = tracks[label[k]]["fill"][k]
        talking += 1
        off += abs((box[a0] + box[a1]) / 2 - (left[k] + win / 2)) > 0.1 * win
        cut += box[a0] < left[k] - 1 or box[a1] > left[k] + win + 1
        edge += box[c0] < 0.01 * cross or box[c1] > 0.99 * cross
    warnings = []
    if not tracks:
        warnings.append("No faces were found, so the crop stays in the middle.")
    if talking:
        if off:
            warnings.append(f"The speaker could not be centred in {round(100 * off / talking)}% of the clip "
                            "(they are too close to the edge of the picture).")
        if cut:
            warnings.append(f"The speaker's face touches the crop's edge in {round(100 * cut / talking)}% of the clip.")
        if edge:
            warnings.append(f"The speaker's face touches the top or bottom of the picture in {round(100 * edge / talking)}% "
                            "of the clip (not zooming out means that can't be fixed).")
    return {"axis": axis, "win": [cw, ch], "cam": [round(float(x), 1) for x in left], "speakers": label, "guessed": guessed,
            "warnings": warnings}


def analyze_clip(path, report, live=None, joins=()):
    """Read a plain clip: faces, mouths, hard cuts, then plan the camera. report(percent) as it goes.
    live(frame, faces, t) is called with every frame that gets looked at, so the page can show it."""
    check_cancel()
    v = vision()
    check_cancel()
    cv2, np = v["cv2"], v["np"]
    cap = cv2.VideoCapture(str(path))
    if not cap.isOpened():
        raise ValueError("Could not open the clip.")
    fps = cap.get(cv2.CAP_PROP_FPS) or 30.0
    total = int(cap.get(cv2.CAP_PROP_FRAME_COUNT)) or 1
    W, H = int(cap.get(cv2.CAP_PROP_FRAME_WIDTH)), int(cap.get(cv2.CAP_PROP_FRAME_HEIGHT))
    if abs(W / max(H, 1) - 9 / 16) < 0.02:
        cap.release()
        raise ValueError("This clip is already vertical, so there is nothing to reframe. You can still post or scrap it.")
    step = max(1, round(fps / ANALYZE_FPS))
    samples, ts, cuts, tracker, prev, idx = [], [], [], FaceTracker(), None, 0
    talk = LiveTalk(fps / step)
    joins, nj = sorted(joins), 0   # dissolves are too soft for the frame-difference test, so they are told to it
    try:
        while True:
            check_cancel()   # Cancel all stops the analysis at the next frame
            ok, frame = cap.read()
            if not ok:
                break
            t = idx / fps
            small = cv2.cvtColor(cv2.resize(frame, (32, 18), interpolation=cv2.INTER_AREA), cv2.COLOR_BGR2GRAY).astype("int16")
            joined = False
            while nj < len(joins) and t >= joins[nj]:
                joined, nj = True, nj + 1
            if prev is not None and (joined or float(np.abs(small - prev).mean()) > CUT_DIFF):
                cuts.append(round(t, 4))
                tracker.reset()
            prev = small
            if idx % step == 0:
                found = read_faces(v, frame)
                ids = tracker.update([f[0] for f in found], len(samples))
                samples.append([{"id": i, "box": b, "dots": d, "gap": g} for i, (b, d, g) in zip(ids, found)])
                ts.append(round(t, 4))
                if live:
                    talker = talk.update(samples[-1])
                    guess = None
                    if talker is None and samples[-1]:  # nobody talking: the biggest face gets the yellow mark
                        guess = max(samples[-1], key=lambda f: (f["box"][2] - f["box"][0]) * (f["box"][3] - f["box"][1]))["id"]
                    live(frame, [{"box": f["box"], "dots": f["dots"],
                                  "speaking": True if f["id"] == talker else "guess" if f["id"] == guess else False}
                                 for f in samples[-1]], t)
            idx += 1
            if idx % 6 == 0:
                report(min(94, max(1, int(idx / total * 94))))
    finally:
        cap.release()
    if not samples:
        raise ValueError("The clip has no video frames.")
    report(95)
    plan = plan_camera(samples, ts, cuts, W, H)
    return {"version": 1, "fps": fps, "width": W, "height": H, "duration": round(idx / fps, 3), "rate": fps / step,
            "ts": ts, "samples": samples, "cuts": cuts, **plan}


def cam_at(t, ts, cam, cuts):
    """Window position at time t: eased between looks, but it jumps (never glides) across a hard cut."""
    i = bisect.bisect_right(ts, t) - 1
    if i < 0:
        return cam[0]
    if i >= len(ts) - 1:
        return cam[-1]
    j = bisect.bisect_right(cuts, ts[i])
    if j < len(cuts) and cuts[j] <= ts[i + 1]:
        return cam[i] if t < cuts[j] - 1e-3 else cam[i + 1]
    return cam[i] + (cam[i + 1] - cam[i]) * (t - ts[i]) / (ts[i + 1] - ts[i])


def clip_cues(cues, segments):
    """Subtitle cues from the source video, moved onto the joined clip's own timeline."""
    out = []
    for (a, b), offset in zip(segments, segment_starts(segments)):
        out += [(max(s, a) - a + offset, min(e, b) - a + offset, text) for s, e, text in cues if e > a and s < b]
    return sorted(out)


def manual_at(t, keys, cuts):
    """The hand-placed window position at t, or None. A key holds from its time until the next key or hard cut."""
    i = bisect.bisect_right([k[0] for k in keys], t) - 1
    if i < 0:
        return None
    j = bisect.bisect_right(cuts, keys[i][0])
    if j < len(cuts) and cuts[j] <= t:
        return None
    return keys[i][1]


def render_reframe(src, data, cues, style, report, manual=None):
    """The plain clip -> 1080x1920. The crop window follows the planned camera, captions are burned in.
    The window is moved with ffmpeg's sendcmd (one command whenever it moves by a pixel)."""
    fps, duration, axis = data["fps"], data["duration"], data["axis"]
    cw, ch = data["win"]
    length, win = (data["width"], cw) if axis == 0 else (data["height"], ch)
    need_storage()
    CLIPS_DIR.mkdir(parents=True, exist_ok=True)
    tag = secrets.token_hex(6)
    cmds, caption = CLIPS_DIR / f".rf-{tag}.txt", CLIPS_DIR / f".rf-{tag}.ass"
    frames = max(1, int(round(duration * fps)))
    keys = sorted([float(a), float(b)] for a, b in manual or [])

    def where(t):
        hand = manual_at(t, keys, data["cuts"]) if keys else None
        return cam_at(t, data["ts"], data["cam"], data["cuts"]) if hand is None else hand
    pos = [int(round(min(max(where(f / fps), 0), length - win))) for f in range(frames)]
    lines = [f"{(f - 0.5) / fps:.4f} crop@r {'x' if axis == 0 else 'y'} {p};"
             for f, p in enumerate(pos) if f and p != pos[f - 1]]
    graph = ""
    if lines:
        cmds.write_text("\n".join(lines) + "\n", encoding="utf-8")
        graph = f"sendcmd=f={cmds.name},"
    graph += f"crop@r=w={cw}:h={ch}:x={pos[0] if axis == 0 else 0}:y={pos[0] if axis == 1 else 0}:exact=1"
    if style.get("flip"):   # mirror after the crop, so the window still follows the same speaker
        graph += ",hflip"
    graph += f",scale={SHORT_W}:{SHORT_H}:flags=lanczos,setsar=1"
    graph += sharpen_filter(style)   # after scaling, so it is the final pixels that get crisper
    graph += ",format=yuv420p"
    text = caption_file(cues, 0, duration + 1, int(SHORT_H * (100 - style["pos"]) / 100), style) if cues and HAS_ASS else None
    if text:
        caption.write_text(text, encoding="utf-8")
        graph += f",ass={caption.name}"
    out = CLIPS_DIR / f"{file_base(Path(src).stem + ' reframed')}.mp4"
    try:
        run_ffmpeg(["-i", str(src), "-vf", graph, "-map", "0:V:0", "-map", "0:a:0?", "-sn", "-dn", "-map_chapters", "-1",
                    "-c:v", "libx264", "-preset", "veryfast", "-crf", "20", "-pix_fmt", "yuv420p",
                    *audio_args(style, copy_ok=True), "-movflags", "+faststart", str(out)],
                   lambda t: report(int(min(t, duration) / max(duration, 0.1) * 99)), cwd=CLIPS_DIR)
        if not out.is_file() or out.stat().st_size < 1000:
            raise ValueError("Nothing was produced.")
    except Exception:
        out.unlink(missing_ok=True)
        raise
    finally:
        cmds.unlink(missing_ok=True)
        caption.unlink(missing_ok=True)
    return out.name


def analysis_path(clip_id):
    return ANALYSIS_DIR / f"{clip_id}.json"


def reframe_status(clip):
    return {k: clip.get(k, d) for k, d in REFRAME_FIELDS.items()}


LIVE_LAST = collections.OrderedDict()   # clip id -> its last analysed frame, read from disk once (small cache)


def live_path(clip_id):
    return ANALYSIS_DIR / f"{clip_id}.frame.json"


def live_frame(q):
    """The frame the analysis is on right now, or, once it is done, the last frame it looked at (kept on disk, so every
    clip shows its own picture). If the page already has it (same seq), only the seq comes back."""
    cid = str(q.get("id", ""))
    d = LIVE.get(cid)
    if d is None:
        d = LIVE_LAST.get(cid)
        if d is None and re.fullmatch(r"[0-9a-f]{6,32}", cid):
            try:
                d = json.loads(live_path(cid).read_text(encoding="utf-8"))
                d["done"] = True
                LIVE_LAST[cid] = d
                while len(LIVE_LAST) > 40:
                    LIVE_LAST.popitem(last=False)
            except (OSError, ValueError):
                d = None
    if d is None:
        return {"seq": -1}
    return {"seq": d["seq"], "done": d.get("done", False)} if str(d["seq"]) == q.get("seq") else d


def start_analysis(q):
    status = vision_status()
    if not status["ok"]:
        raise ValueError("Missing for reframing: " + (status["hint"] or "ffmpeg") + " (see the install commands)")
    with STATE_LOCK:
        clip = find_clip(q.get("id"))
        if clip["state"] != "done" or not clip["output"]:
            raise ValueError("Wait for the clip to finish first.")
        if "working" in (clip["analysis_state"], clip["reframe_state"]):
            raise ValueError("This clip is already being worked on.")
        clip.update(analysis_state="working", analysis_progress=0, analysis_error="")
        save_state()
        output, gen = clip["output"], CANCEL["gen"]
    threading.Thread(target=run_analysis, args=(clip, output, gen), daemon=True).start()
    return reframe_status(clip)


def run_analysis(clip, output, gen=None):
    key = (clip["id"], "analysis")
    token = begin_job(key, gen)

    def report(percent):
        clip["analysis_progress"] = percent

    def live(frame, faces, t):
        cv2 = vision()["cv2"]
        h, w = frame.shape[:2]
        scale = min(1.0, LIVE_WIDTH / max(w, h))
        small = cv2.resize(frame, (max(1, int(w * scale)), max(1, int(h * scale))), interpolation=cv2.INTER_AREA) if scale < 1 else frame
        ok, jpg = cv2.imencode(".jpg", small, [cv2.IMWRITE_JPEG_QUALITY, 72])
        if ok:  # boxes and dots stay in the clip's own pixels; the page scales them to the picture
            LIVE[clip["id"]] = {"seq": time.time_ns() // 1_000_000, "jpg": base64.b64encode(jpg.tobytes()).decode(),
                                "w": w, "h": h, "t": round(t, 2), "faces": faces}

    try:
        LIVE.pop(clip["id"], None)
        LIVE_LAST.pop(clip["id"], None)
        with ANALYZE_LOCK:
            data = analyze_clip(CLIPS_DIR / output, report, live, join_times([tuple(s) for s in clip["segments"]]))
        data["output"] = output
        ANALYSIS_DIR.mkdir(exist_ok=True)
        last = LIVE.get(clip["id"])
        if last:   # the clip's own picture for the analysis node, after the analysis is over
            live_path(clip["id"]).write_text(json.dumps(last), encoding="utf-8")
        tmp = analysis_path(clip["id"]).with_suffix(".tmp")
        tmp.write_text(json.dumps(data, separators=(",", ":")), encoding="utf-8")
        os.replace(tmp, analysis_path(clip["id"]))
        with STATE_LOCK:
            if not stopped(gen):   # a cancelled analysis stays reset
                clip.update(analysis_state="done", analysis_progress=100, analysis_error="")
                save_state()
    except Exception as e:  # keep the thread's failure visible on the card
        with STATE_LOCK:
            if not stopped(gen):
                clip.update(analysis_state="failed", analysis_error=str(e) or type(e).__name__)
                save_state()
    finally:
        LIVE.pop(clip["id"], None)
        end_job(key, token)


def reframe_data(q):
    """The saved analysis as JSON bytes, if it belongs to the clip's current file."""
    with STATE_LOCK:
        clip = find_clip(q.get("id"))
        output = clip["output"]
    try:
        raw = analysis_path(clip["id"]).read_bytes()
    except OSError:
        raise ValueError("This clip has not been analysed yet.")
    if json.loads(raw).get("output") != output:
        raise ValueError("The analysis is for an older cut of this clip. Analyse it again.")
    return raw


def start_reframe_render(q):
    if not FFMPEG:
        raise ValueError("ffmpeg is not installed.")
    with STATE_LOCK:
        clip = find_clip(q.get("id"))
        if clip["state"] != "done" or clip["analysis_state"] != "done":
            raise ValueError("Analyse the clip first.")
        if "working" in (clip["analysis_state"], clip["reframe_state"]):
            raise ValueError("This clip is already being worked on.")
        clip.update(reframe_state="working", reframe_progress=0, reframe_error="")
        save_state()
        job = {"file": clip["file"], "track": clip["track"], "segments": [tuple(s) for s in clip["segments"]],
               "style": clip_style(clip), "output": clip["output"], "gen": CANCEL["gen"],
               "manual": [list(k) for k in clip.get("manual") or []], "own": bool(clip.get("podcast") or clip.get("imported")),
               "podcast": bool(clip.get("podcast")), "url": clip.get("url", ""), "title": clip.get("title", "")}
    threading.Thread(target=run_reframe, args=(clip, job), daemon=True).start()
    return reframe_status(clip)


def clip_captions(job):
    """(cues on the clip's timeline or None, note for the page). If the clip's own track cannot be read any more,
    the best track of the episode is used instead, so a short is not silently made without captions."""
    if not job["track"]:
        return None, "No captions: this clip has no subtitles (an imported video)."
    if job.get("podcast"):
        return podcast_captions(job)
    try:
        cues = clip_cues(cue_entries(subtitle_raw(job["file"], job["track"])), job["segments"])
        return cues or None, "" if cues else "No captions: no subtitle line falls inside this clip."
    except (ValueError, OSError, subprocess.TimeoutExpired) as e:
        first = str(e)[:160]
    alt = None if job.get("own") else best_track(job["file"], refresh=True)
    if alt and alt != job["track"]:
        try:
            cues = clip_cues(cue_entries(subtitle_raw(job["file"], alt)), job["segments"])
            return cues or None, f"Captions from {track_label(job['file'], alt)} (the clip's own track could not be read)."
        except (ValueError, OSError, subprocess.TimeoutExpired):
            pass
    return None, f"No captions: {first}"


def podcast_captions(job):
    """Captions for a YouTube clip, the same way shows got fixed: never silently without them.
    1. the episode's saved SRT (found again by its video id if its folder moved), 2. its subtitles fetched from
    YouTube again, 3. Whisper on the finished cut itself (seconds for a one-minute clip, and timed to the cut)."""
    tried = []

    def from_raw(raw):
        cues = clip_cues(cue_entries(raw), job["segments"])
        speech = sum(b - a for a, b, _ in cues)
        length = sum(b - a for a, b in job["segments"])
        return cues if cues and speech >= min(4.0, length * 0.25) else None   # a stray line or two is not captions
    try:
        cues = from_raw(subtitle_raw(job["file"], job["track"]))
        if cues:
            return cues, ""
        tried.append("the saved subtitles have no lines in this clip")
    except (ValueError, OSError, subprocess.TimeoutExpired) as e:
        tried.append(str(e)[:120])
    try:
        raw = refetch_podcast_srt(job)
        cues = from_raw(raw) if raw else None
        if cues:
            log(f"Captions for {job.get('title', '')}: subtitles fetched from YouTube again")
            return cues, "Captions from YouTube (fetched again: the saved file could not be used)."
        tried.append("YouTube gave no usable subtitles" if raw is None else "YouTube's subtitles have no lines here")
    except Exception as e:
        tried.append(f"YouTube: {str(e)[:100]}")
    if asr_available() and job.get("output"):
        try:
            cues = transcribe_clip(CLIPS_DIR / job["output"])
            if cues:
                log(f"Captions for {job.get('title', '')}: transcribed with Whisper")
                return cues, "Captions transcribed by Whisper (the YouTube subtitles did not cover this clip)."
            tried.append("Whisper heard no speech")
        except Cancelled:
            raise
        except Exception as e:
            tried.append(f"Whisper: {str(e)[:100]}")
    elif not asr_available():
        tried.append("pip install faster-whisper to transcribe clips without subtitles")
    return None, "No captions: " + "; ".join(tried)


def run_reframe(clip, job):
    gen, key = job["gen"], (clip["id"], "reframe")
    token = begin_job(key, gen)

    def report(percent):
        clip["reframe_progress"] = percent

    old = clip.get("reframe")
    try:
        data = json.loads(analysis_path(clip["id"]).read_bytes())
        if data.get("output") != job["output"]:
            raise ValueError("The analysis is for an older cut of this clip. Analyse it again.")
        cues, note = clip_captions(job)
        with ENCODE_LOCK:
            check_cancel()   # stopped while it waited for the encoder
            name = render_reframe(CLIPS_DIR / job["output"], data, cues, job["style"], report, job["manual"])
        with STATE_LOCK:
            if stopped(gen):   # finished just as it was cancelled: throw it away
                (CLIPS_DIR / name).unlink(missing_ok=True)
                return
            clip.update(reframe=name, reframe_state="done", reframe_progress=100, reframe_error="", caption_note=note)
            if clip.get("verdict") == "post":   # a posted short that is rendered again: the posted file follows
                try:
                    publish(clip)
                except (OSError, ValueError) as e:
                    log("could not update the posted file:", e)
            save_state()
        if old and old != name:
            (CLIPS_DIR / old).unlink(missing_ok=True)
    except Exception as e:
        with STATE_LOCK:
            if not stopped(gen):
                clip.update(reframe_state="failed", reframe_error=str(e) or type(e).__name__)
                save_state()
    finally:
        end_job(key, token)


def reset_cut(c):
    """A queued or running cut that is being cancelled (call with STATE_LOCK held). A re-render of a finished clip
    keeps its previous cut; a clip that was never made gives its subtitle lines back."""
    if c.get("output"):
        c.update(state="done", status="done", progress=100, error="Re-render cancelled; this is still the previous cut.")
    else:
        c.update(state="failed", status="cancelled", progress=100, error="Cancelled.")
        ep = episode_state(c["file"])
        ep["used"] = sorted(set(ep["used"]) - set(c["stamps"]))


def cancel_clip(cid):
    """Stop on one clip: stop whatever it is doing now (waiting, downloading, cutting, analysing, rendering, blurring).
    Finished files stay. Returns a short message."""
    what = []
    with STATE_LOCK:
        c = find_clip(cid)
        if c["state"] in ("queued", "working"):
            what.append("download" if str(c.get("status", "")).startswith("Downloading") else "cut")
            reset_cut(c)
        for stage, field in (("analysis", "analysis"), ("render", "reframe"), ("blurred version", "blur")):
            if c.get(field + "_state") == "working":
                what.append(stage)
                c.update({field + "_state": "", field + "_progress": 0, field + "_error": ""})
        tokens = {ACTIVE.get((cid, s)) for s in ("cut", "analysis", "reframe", "blur")} - {None}
        STOPPED.update(tokens)
        for b in STATE["tg"]["batch"]:   # the Telegram pipeline skips it quietly
            if b["id"] == cid and not b.get("sent") and not b.get("error"):
                b["error"] = "cancelled"
        save_state()
    kill_jobs(tokens)
    if c["id"] in LIVE and "analysis" in what:
        LIVE.pop(c["id"], None)
    TG_WAKE.set()
    return {"stopped": what, "message": ("Stopped the " + " and ".join(what) + ".") if what else "Nothing was running.",
            **{k: c.get(k) for k in ("state", "status", "error")}}


def cancel_all():
    """Stop every job: queued and running cuts, analyses, reframe renders, blurred versions, per-episode batches
    and the Telegram send list. Finished files stay. Returns {what: how many} and a one-line summary."""
    n = {"cuts": 0, "analyses": 0, "renders": 0, "blurs": 0, "telegram": 0, "batches": 0, "animations": 0, "ffmpeg": 0}
    with STATE_LOCK:
        CANCEL["gen"] += 1
        for c in STATE["clips"]:
            if c["state"] in ("queued", "working"):
                n["cuts"] += 1
                reset_cut(c)
            if c.get("analysis_state") == "working":
                n["analyses"] += 1
                c.update(analysis_state="", analysis_progress=0, analysis_error="")
            if c.get("reframe_state") == "working":
                n["renders"] += 1
                c.update(reframe_state="", reframe_progress=0, reframe_error="")
            if c.get("blur_state") == "working":
                n["blurs"] += 1
                c.update(blur_state="", blur_progress=0, blur_error="")
        for b in STATE["tg"]["batch"]:
            if not b.get("sent") and not b.get("error"):
                n["telegram"] += 1
                b["error"] = "cancelled"
        for g in STATE.get("groups", {}).values():
            if g["state"] in ("working", "zipping"):
                g.update(state="cancelled", note="Cancel all")
        GROQ["stop"] = True
        for p in STATE.get("anim", {}).get("projects", []):
            reset_images(p)
            busy = False
            for f in ("voice", "images", "render"):
                if p.get(f + "_state") in ("queued", "working"):
                    busy = True
                    p.update({f + "_state": "", f + "_progress": 0, f + "_error": "Cancelled."})
            n["animations"] += busy
        save_state()
    for batch in list(BATCHES.values()):   # the per-episode "Clip all" batches on the subtitle page
        if not batch["done"]:
            n["batches"] += 1
        for short in batch["shorts"]:
            if short.get("blur_state") == "working":
                n["blurs"] += 1
                short.update(blur_state="", blur_progress=0, blur_error="")
    for job in JOBS.values():   # single "Cut video" jobs stop through their ffmpeg being killed
        if job["status"] not in ("done", "failed"):
            n["cuts"] += 1
    n["ffmpeg"] = kill_jobs()
    LIVE.clear()
    TG_BUF["text"] = ""
    TEST_ARMED["on"] = False
    TG_WAKE.set()
    names = {"cuts": ("cut", "cuts"), "analyses": ("face analysis", "face analyses"),
             "renders": ("reframe render", "reframe renders"), "blurs": ("blurred version", "blurred versions"),
             "telegram": ("Telegram short", "Telegram shorts"), "batches": ("episode batch", "episode batches"),
             "animations": ("animation", "animations")}
    words = [f"{n[k]} {one if n[k] == 1 else many}" for k, (one, many) in names.items() if n[k]]
    summary = ("Cancelled " + ", ".join(words) + ".") if words else "Nothing was running."
    return {"cancelled": n, "summary": summary + " Finished clips are kept."}


# ---------------------------------------------------------------- telegram bot
# /today sends the day's picked episodes as a .txt. Send the JSON reply back (as a message or a .json/.txt file) and
# every short is cut, face-analysed, reframed and sent here: a before/after picture, then the video as a file.
# /status shows the progress as bars. The token is read from grok_key.txt (TG_BOT_TOKEN=...); it is never printed.

def load_secrets():
    """KEY=value lines from grok_key.txt (and .env); quotes around the value are fine."""
    out = {}
    for name in ("grok_key.txt", ".env"):
        try:
            lines = (APP_DIR / name).read_text(encoding="utf-8-sig").splitlines()
        except OSError:
            continue
        for line in lines:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            key, _, value = line.partition("=")
            out.setdefault(key.strip().removeprefix("export ").strip(), value.strip().strip("\"'").strip())
    return out


SECRETS = load_secrets()
TG_API = "https://api.telegram.org"
TG = {"token": SECRETS.get("TG_BOT_TOKEN", ""), "chat": int(SECRETS["TG_CHAT_ID"]) if SECRETS.get("TG_CHAT_ID", "").lstrip("-").isdigit() else 0}
SERVER = {"port": 8899}
TG_WAKE = threading.Event()
TG_BUF = {"text": "", "at": 0.0}   # a long JSON arrives as several messages; the pieces are joined here
TG_MAX = 49 * 1024 * 1024          # Telegram bots can send files up to 50 MB
TEST_ARMED = {"on": False}   # /1test was sent: the next shorts.json only makes its first short


def tg_rerun(cid):
    """/1test as a reply to a short: cut it again from scratch with today's settings and send the result."""
    clip = tg_clip(cid)
    if clip is None or clip["state"] != "done":
        return tg_say("That clip is not ready to be redone.")
    try:
        edit_clip({"id": cid, "segments": clip["segments"], "style": clip.get("style"), "retail": True})
    except ValueError as e:
        return tg_say(f"Could not redo it: {e}")
    tg_requeue(cid)


TG_HELP = ("Clipper bot\n"
           "/1test  try it on one clip: send it, then the shorts.json (only the first short is made). "
           "Or reply /1test to a short I sent to make that one again\n"
           "/today  today's picked episodes as a .txt (paste it into Claude)\n"
           "/reroll  a random batch instead\n"
           "/podcast  3 new podcast episodes (with subtitles) as a .txt, as often as you like. Send the JSON back and "
           "I hold it and ask: another 3, or Done. Podcasts always come back as a zip\n"
           "/waiting  podcast shorts waiting to start\n"
           "/status  progress of the shorts\n"
           "/cancelall  stop every job (cutting, analysing, rendering, sending). Finished shorts are kept\n"
           "/cancel  forget a half-sent JSON\n\n"
           "The buttons under the message box do /today, /podcasts, /status and /cancelall. "
           "/1test works the same for shows and podcasts: only the first short is cut (and only its video downloaded).\n\n"
           "Reply to any short I sent and I will answer with a link to the editor, where you can trim it and send it back.\n\n"
           "Give the .txt to Claude. It replies with a shorts.json file: send that file back here (no pasting). "
           "For shows I ask: Zip or One by one. Shows and podcasts share one queue.")

GREEN_BGR, YELLOW_BGR, WHITE_BGR = (122, 255, 43), (63, 210, 255), (235, 235, 235)
# the same face skeleton the page draws: [first dot, end dot, closed loop?] over the DOT_IDS list
SKELETON = [(0, 18, True), (18, 23, False), (23, 28, False), (28, 34, True), (34, 40, True), (40, 44, False),
            (44, 54, True), (54, 62, True)]


def tg_call(method, params=None, files=None, timeout=70):
    """One Bot API call. files = {field: (file name, bytes, content type)} makes it a multipart upload."""
    url = f"{TG_API}/bot{TG['token']}/{method}"
    if files:
        boundary = secrets.token_hex(16)
        parts = [f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8")
                 for k, v in (params or {}).items()]
        for k, (fname, data, ctype) in files.items():
            parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"; filename="{fname}"\r\n'
                         f'Content-Type: {ctype}\r\n\r\n'.encode("utf-8") + data + b"\r\n")
        parts.append(f"--{boundary}--\r\n".encode())
        body, ctype = b"".join(parts), f"multipart/form-data; boundary={boundary}"
    else:
        body, ctype = json.dumps(params or {}).encode("utf-8"), "application/json"
    try:
        with urllib.request.urlopen(urllib.request.Request(url, body, {"Content-Type": ctype}), timeout=timeout) as r:
            res = json.loads(r.read())
    except urllib.error.HTTPError as e:
        try:
            res = json.loads(e.read())
        except ValueError:
            res = {"ok": False, "description": f"HTTP {e.code}"}
    except (urllib.error.URLError, OSError) as e:
        raise ValueError(f"Telegram could not be reached ({type(e).__name__})")
    if not res.get("ok"):
        raise ValueError("Telegram: " + str(res.get("description")))
    return res["result"]


def tg_owner():
    with STATE_LOCK:
        return TG["chat"] or STATE["tg"].get("chat", 0)


BTN_STATUS, BTN_CANCEL = "Status", "Cancel all"
# two buttons that stay under the message box once the bot has sent them (with /start, /help or a new batch)
BTN_TODAY, BTN_PODCASTS = "Today", "Podcasts"
KEYBOARD = {"keyboard": [[{"text": BTN_TODAY}, {"text": BTN_PODCASTS}], [{"text": BTN_STATUS}, {"text": BTN_CANCEL}]],
            "resize_keyboard": True, "is_persistent": True}


def tg_say(text, html_mode=False, keyboard=False, buttons=None):
    """A message to the owner. Never raises: a notification must not break the work.
    buttons: [[(label, callback data), ...], ...] shown under the message (answered in tg_callback)."""
    chat = tg_owner()
    if not chat:
        return
    params = {"chat_id": chat, "text": text[:4000]}
    if html_mode:
        params.update(parse_mode="HTML", disable_web_page_preview=True)
    if keyboard:
        params["reply_markup"] = KEYBOARD
    if buttons:
        params["reply_markup"] = {"inline_keyboard": [[{"text": t, "callback_data": d} for t, d in row] for row in buttons]}
    try:
        tg_call("sendMessage", params)
    except ValueError as e:
        log("Telegram:", e, flush=True)


NET = {"state": "idle", "label": "", "sent": 0, "total": 0, "speed": 0.0, "error": "", "history": []}
NET_LOCK = threading.Lock()   # one upload at a time, so the network bar means something
UPLOAD_CHUNK = 256 * 1024


def tg_connection(timeout):
    """HTTPS to Telegram, through the http(s) proxy in the environment if one is set (CONNECT tunnel)."""
    proxy = urllib.request.getproxies().get("https")
    if proxy:
        p = urlparse(proxy if "://" in proxy else "http://" + proxy)
        conn = http.client.HTTPSConnection(p.hostname, p.port or 8080, timeout=timeout)
        conn.set_tunnel("api.telegram.org", 443)
        return conn
    return http.client.HTTPSConnection("api.telegram.org", timeout=timeout)


def tg_upload(method, params, field, name, data, ctype, timeout=300):
    """A Bot API upload that reports its progress in NET as it goes. data: bytes or a Path (streamed from disk)."""
    boundary = secrets.token_hex(16)
    head = b"".join(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8")
                    for k, v in params.items())
    head += (f'--{boundary}\r\nContent-Disposition: form-data; name="{field}"; filename="{name}"\r\n'
             f'Content-Type: {ctype}\r\n\r\n').encode("utf-8")
    tail = f"\r\n--{boundary}--\r\n".encode()
    size = data.stat().st_size if isinstance(data, Path) else len(data)
    total = len(head) + size + len(tail)
    with NET_LOCK:
        NET.update(state="sending", label=name, sent=0, total=total, speed=0.0, error="")
        start, sent = time.time(), 0
        conn = tg_connection(timeout)
        try:
            conn.putrequest("POST", f"/bot{TG['token']}/{method}")
            conn.putheader("Content-Type", f"multipart/form-data; boundary={boundary}")
            conn.putheader("Content-Length", str(total))
            conn.endheaders()

            def push(chunk):
                nonlocal sent
                conn.send(chunk)
                sent += len(chunk)
                NET.update(sent=sent, speed=sent / max(time.time() - start, 1e-3))
            push(head)
            if isinstance(data, Path):
                with open(data, "rb") as f:
                    for chunk in iter(lambda: f.read(UPLOAD_CHUNK), b""):
                        check_cancel()
                        push(chunk)
            else:
                for i in range(0, len(data), UPLOAD_CHUNK):
                    check_cancel()
                    push(data[i:i + UPLOAD_CHUNK])
            push(tail)
            NET.update(state="waiting")
            r = conn.getresponse()
            raw, code = r.read(), r.status
        except Cancelled:
            NET.update(state="idle", error="Cancelled")
            raise
        except (OSError, http.client.HTTPException) as e:
            NET.update(state="failed", error=f"{type(e).__name__}: {e}"[:200])
            raise ValueError(f"Telegram could not be reached ({type(e).__name__})")
        finally:
            conn.close()
    try:
        res = json.loads(raw)
    except ValueError:
        res = {"ok": False, "description": f"HTTP {code}"}
    secs = round(time.time() - start, 1)
    NET["history"] = ([{"name": name, "size": size, "secs": secs, "ok": bool(res.get("ok")), "at": time.time()}]
                      + NET["history"])[:8]
    if not res.get("ok"):
        NET.update(state="failed", error=str(res.get("description"))[:200])
        raise ValueError("Telegram: " + str(res.get("description")))
    NET.update(state="idle")
    return res["result"]


def tg_file(method, field, name, data, ctype, caption=""):
    return tg_upload(method, {"chat_id": tg_owner(), "caption": caption[:1000]}, field, name, data, ctype)


def ascii_bar(percent, width=10):
    n = round(width * max(0, min(100, percent)) / 100)
    return "█" * n + "░" * (width - n)


def tg_stage(c, b):
    """(percent, stage word) for one clip: cut 25%, face analysis 45%, reframe render 25%, sending 5%."""
    if b.get("sent"):
        return 100, ("in zip" if b.get("mode") == "zip" else "sent" if b.get("dest", "tg") == "tg" else "done")
    if b.get("error") == "cancelled":
        return 0, "cancelled"
    if b.get("error") or (c and c["state"] == "failed"):
        return 0, "FAILED"
    if c is None:
        return 0, "missing"
    if c["state"] == "queued":
        return 0, "queued"
    if c["state"] == "working":
        if str(c.get("status", "")).startswith("Downloading"):
            return int(c.get("progress", 0) * 0.15), "download"
        return int(c.get("progress", 0) * 0.25), "cutting"
    if c["analysis_state"] == "working":
        return 25 + int(c["analysis_progress"] * 0.45), "analysing"
    if c["reframe_state"] == "working":
        return 70 + int(c["reframe_progress"] * 0.25), "rendering"
    if c["reframe_state"] == "done":
        return 95, "sending"
    return (70 if c["analysis_state"] == "done" else 25), "waiting"


def tg_status():
    with STATE_LOCK:
        batch = [dict(b) for b in STATE["tg"]["batch"]]
        clips = {c["id"]: c for c in STATE["clips"]}
        rows = []
        for n, b in enumerate(batch, 1):
            c = clips.get(b["id"])
            pct, stage = tg_stage(c, b)
            rows.append((n, pct, stage, c["title"] if c else "?", b.get("error") or (c.get("error") if c else "")))
    if not rows:
        return "<pre>" + html.escape("Nothing is running. Send /today, give the .txt to Claude, then send me the shorts.json it makes.", quote=False) + "</pre>"
    overall = sum(r[1] for r in rows) // len(rows)
    sent = sum(r[2] in ("sent", "in zip", "done") for r in rows)
    lines = [f"ALL [{ascii_bar(overall, 20)}] {overall:>3}%  {sent}/{len(rows)} done", ""]
    for n, pct, stage, title, err in rows:
        lines.append(f"{n:>2} [{ascii_bar(pct)}] {pct:>3}% {stage:<9} {title[:26]}")
    for n, pct, stage, title, err in rows:
        if stage == "FAILED" and err:
            lines.append(f"!  {n}: {err[:160]}")
    return "<pre>" + html.escape("\n".join(lines), quote=False) + "</pre>"


def draw_face(cv2, np, img, f, color, label=None):
    th = max(1, round(img.shape[1] / 700))
    x1, y1, x2, y2 = f["box"]
    cv2.rectangle(img, (x1, y1), (x2, y2), color, th * (2 if label else 1))
    dots = f["dots"]
    if len(dots) >= 124:
        pts = np.array(dots, np.int32).reshape(-1, 2)
        for a, b, loop in SKELETON:
            cv2.polylines(img, [pts[a:b]], loop, color, th, cv2.LINE_AA)
    for i in range(0, len(dots), 2):
        cv2.circle(img, (dots[i], dots[i + 1]), th + (1 if label else 0), color, -1, cv2.LINE_AA)
    if label:
        cv2.putText(img, label, (x1, max(14, y1 - 8)), cv2.FONT_HERSHEY_SIMPLEX, 0.35 + 0.18 * th, color, th, cv2.LINE_AA)


def report_image(c, out):
    """The reframe window as the page shows it (first frame: dimmed outside the 9:16 window, face skeletons, the
    speaker green, a framed-but-silent face yellow, who-talks strip) next to the first frame of the final render."""
    import cv2
    import numpy as np
    data = json.loads(analysis_path(c["id"]).read_bytes())
    cap = cv2.VideoCapture(str(CLIPS_DIR / data["output"]))
    ok, frame = cap.read()
    cap.release()
    if not ok:
        raise ValueError("could not read the first frame")
    H, W = frame.shape[:2]
    axis, (cw, ch) = data["axis"], data["win"]
    p = int(min(max(round(data["cam"][0]), 0), (W - cw) if axis == 0 else (H - ch)))
    shown = (frame * 0.3).astype(np.uint8)   # everything the short will not show is dimmed
    if axis == 0:
        shown[:, p:p + cw] = frame[:, p:p + cw]
        corner, far = (p, 0), (p + cw - 1, H - 1)
    else:
        shown[p:p + ch, :] = frame[p:p + ch, :]
        corner, far = (0, p), (W - 1, p + ch - 1)
    th = max(1, round(W / 700))
    cv2.rectangle(shown, corner, far, YELLOW_BGR, th * 2)
    cv2.putText(shown, "9:16 SHORT", (corner[0] + 10, corner[1] + 12 + 10 * th), cv2.FONT_HERSHEY_SIMPLEX,
                0.35 + 0.18 * th, YELLOW_BGR, th, cv2.LINE_AA)
    guessed = data.get("guessed") or [False] * len(data["ts"])
    speaker, guess = data["speakers"][0], bool(guessed[0])
    faces = data["samples"][0]
    for f in faces:
        if f["id"] != speaker:
            draw_face(cv2, np, shown, f, WHITE_BGR)
    for f in faces:
        if f["id"] == speaker:
            draw_face(cv2, np, shown, f, YELLOW_BGR if guess else GREEN_BGR, "FRAMED" if guess else "SPEAKING")

    cap = cv2.VideoCapture(str(CLIPS_DIR / c["reframe"]))
    ok, after = cap.read()
    cap.release()
    if not ok:  # fall back to a plain crop of the same window
        after = frame[:, p:p + cw] if axis == 0 else frame[p:p + ch, :]

    PH, pad, top, gap, strip = 720, 24, 44, 28, 26
    left = cv2.resize(shown, (int(W * PH / H), PH), interpolation=cv2.INTER_AREA)
    right = cv2.resize(after, (int(after.shape[1] * PH / after.shape[0]), PH), interpolation=cv2.INTER_AREA)
    lw, rw = left.shape[1], right.shape[1]
    canvas = np.full((top + PH + 14 + strip + pad, pad + lw + gap + rw + pad, 3), (20, 17, 16), np.uint8)
    canvas[top:top + PH, pad:pad + lw] = left
    canvas[top:top + PH, pad + lw + gap:pad + lw + gap + rw] = right
    for text, x in (("BEFORE  analysed, first frame", pad), ("AFTER  final render", pad + lw + gap)):
        cv2.putText(canvas, text, (x, 30), cv2.FONT_HERSHEY_SIMPLEX, 0.7, (215, 215, 215), 1, cv2.LINE_AA)
    ts, dur, y0 = data["ts"], max(data["duration"], 0.1), top + PH + 14
    for k, t in enumerate(ts):
        a = pad + int(t / dur * lw)
        b = pad + int((ts[k + 1] if k + 1 < len(ts) else dur) / dur * lw)
        who = data["speakers"][k]
        if who is None:
            color = (54, 46, 43)
        elif guessed[k]:
            color = YELLOW_BGR
        else:
            r, g, bl = colorsys.hls_to_rgb((who * 67 % 360) / 360, 0.55, 0.7)
            color = (int(bl * 255), int(g * 255), int(r * 255))
        canvas[y0:y0 + strip, a:max(a + 1, b)] = color
    for x in data["cuts"]:
        canvas[y0:y0 + strip, pad + int(x / dur * lw)] = (255, 255, 255)
    cv2.imwrite(str(out), canvas, [cv2.IMWRITE_JPEG_QUALITY, 92])


def fit_telegram(path):
    """(file to send, is_temporary). Re-encodes with a bitrate that fits when the file is over Telegram's limit."""
    if path.stat().st_size <= TG_MAX or not FFPROBE:
        return path, False
    need_storage()
    r = subprocess.run([FFPROBE, "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0", str(path)],
                       capture_output=True, timeout=60)
    seconds_long = float(r.stdout.decode().strip() or 0) or 60.0
    kbps = max(300, int(45 * 8 * 1024 / seconds_long) - 128)
    out = CLIPS_DIR / f".tg-{secrets.token_hex(4)}.mp4"
    try:
        with ENCODE_LOCK:
            run_ffmpeg(["-i", str(path), "-c:v", "libx264", "-preset", "veryfast", "-b:v", f"{kbps}k",
                        "-maxrate", f"{kbps}k", "-bufsize", f"{2 * kbps}k", "-pix_fmt", "yuv420p",
                        "-c:a", "copy", "-movflags", "+faststart", str(out)], cwd=CLIPS_DIR)
    except Exception:
        out.unlink(missing_ok=True)
        raise
    return out, True


def editor_url(cid):
    """Link to the page that opens the trim editor for one clip. PUBLIC_URL=https://... in grok_key.txt makes it
    work away from home; without it the link uses this machine's LAN address."""
    base = SECRETS.get("PUBLIC_URL", "").strip().rstrip("/")
    if not base:
        try:
            with socket.socket(socket.AF_INET, socket.SOCK_DGRAM) as sk:
                sk.connect(("10.255.255.255", 1))
                ip = sk.getsockname()[0]
        except OSError:
            ip = "localhost"
        base = f"http://{ip}:{SERVER['port']}"
    return f"{base}/#edit={cid}"


def tg_reply_edit(msg):
    """Someone replied to one of the shorts: answer with a link that opens that clip in the editor."""
    replied = (msg.get("reply_to_message") or {}).get("message_id")
    with STATE_LOCK:
        cid = STATE["tg"]["msgs"].get(str(replied))
        clip = next((c for c in STATE["clips"] if c["id"] == cid), None) if cid else None
    if not clip:
        return False
    note = "" if SECRETS.get("PUBLIC_URL") else "\n(This link only works on your home network. Put PUBLIC_URL=... in grok_key.txt to use it anywhere.)"
    try:
        tg_call("sendMessage", {"chat_id": tg_owner(), "reply_to_message_id": msg["message_id"],
                                "disable_web_page_preview": True,
                                "text": f"Edit {clip['title']}\n{editor_url(cid)}\n\n"
                                        f"Trim it, press Save & send back, and the new cut arrives here.{note}"[:4000]})
    except ValueError as e:
        log("Telegram:", e, flush=True)
    return True


def tg_requeue(cid):
    """An edited clip goes through the whole Telegram pipeline again: cut, analyse, reframe, send."""
    with STATE_LOCK:
        batch = STATE["tg"]["batch"]
        batch[:] = [b for b in batch if b["id"] != cid]
        batch.append({"id": cid, "sent": False, "error": ""})
        save_state()
    TG_WAKE.set()
    clip = tg_clip(cid)
    tg_say(f"Re-rendering {clip['title'] if clip else cid}. I will send it here when it is done.")


def tg_clip(cid):
    with STATE_LOCK:
        return next((c for c in STATE["clips"] if c["id"] == cid), None)


def tg_mark(cid, **fields):
    with STATE_LOCK:
        for b in STATE["tg"]["batch"]:
            if b["id"] == cid:
                b.update(fields)
        save_state()


def tg_fail(cid, message):
    c = tg_clip(cid)
    tg_mark(cid, error=message)
    if entry_of(cid).get("dest", "tg") == "tg":   # site batches show the error on the card instead
        tg_say(f"Failed: {c['title'] if c else cid}: {message}")


BASE_TAGS = "#shorts #youtubeshorts #viral #trending #fyp #tvshows #tvseries #seriesclips #showclips #television"
FUNNY_TAGS = "#funny #comedy #funnyclips #memes #hilarious"
# Sitcoms get FUNNY_TAGS as well. Names are compared without "the", punctuation or case ("Fresh Prince of Bel-Air" works).
SITCOMS = {"friends", "seinfeld", "two and a half men", "fresh prince of bel air", "big bang theory",
           "how i met your mother", "office", "parks and recreation", "brooklyn nine nine", "modern family",
           "community", "arrested development", "curb your enthusiasm", "new girl", "king of queens",
           "everybody loves raymond", "frasier", "cheers", "scrubs", "30 rock", "that 70s show",
           "its always sunny in philadelphia", "family guy", "simpsons", "futurama", "south park",
           "malcolm in the middle", "married with children", "will and grace", "mom", "young sheldon",
           "brooklyn 99", "schitts creek", "veep", "silicon valley", "superstore", "kimmy schmidt",
           "unbreakable kimmy schmidt", "george lopez", "my name is earl", "sex and the city",
           "abbott elementary", "good place", "what we do in the shadows", "ted lasso", "black ish", "blackish",
           "fresh off the boat", "everybody hates chris", "middle", "last man standing", "goldbergs",
           "mike and molly", "2 broke girls", "two broke girls", "home improvement", "full house", "fuller house",
           "boy meets world", "family matters", "martin", "living single", "my wife and kids", "girlfriends",
           "bernie mac show", "steve harvey show", "moesha", "sister sister", "jeffersons", "all in the family",
           "i love lucy", "golden girls", "bobs burgers", "american dad", "rick and morty", "king of the hill",
           "cleveland show", "workaholics", "it crowd", "peep show", "fawlty towers", "inbetweeners",
           "derry girls", "friday night dinner", "letterkenny", "kims convenience", "reno 911",
           "anger management", "rules of engagement", "cougar town", "happy endings",
           "neighborhood", "bob hearts abishola", "ghosts", "young sheldon", "mixed ish", "grown ish",
           "ranch", "one day at a time", "reba", "8 simple rules", "according to jim", "yes dear",
           "hannah montana", "drake and josh", "icarly", "big time rush", "suite life of zack and cody"}


def sitcom_key(name):
    k = re.sub(r"[^a-z0-9]+", " ", name.lower().replace("&", " and ").replace("'", "")).strip()
    k = re.sub(r" (19|20)\d\d$", "", k)   # "Friends (1994)" -> "friends"
    return re.sub(r"^the ", "", k)


def post_text(c):
    """(title, description) to paste with the short: the show, season and episode, then the hashtags.
    A podcast short credits the channel and links the full episode instead."""
    if c.get("desc_override"):   # a clip that came back in a zip keeps the description it had
        return c["title"], c["desc_override"]
    if c.get("podcast"):
        tags = PODCAST_TAGS + (" " + CATEGORY_TAGS[c.get("category")] if c.get("category") in CATEGORY_TAGS else "")
        episode = c.get("label", "")[len(c.get("channel", "")) + 3:] if c.get("channel") else c.get("label", "")
        return c["title"], (f"{c.get('channel', '')}\n{episode}\nFull episode: {c.get('url', '')}\n\n{tags}")
    m = re.fullmatch(r"(.*?) S(\d+)E(\d+)", c.get("label", ""))
    if m:
        show, line = m.group(1), f"{m.group(1)} - Season {int(m.group(2))}, Episode {int(m.group(3))}"
    else:
        show, line = c.get("label", ""), c.get("label", "")
    tags = BASE_TAGS + (" " + FUNNY_TAGS if m and sitcom_key(show) in SITCOMS else "")
    return c["title"], f"{line}\n\n{tags}"


def tg_send_result(c):
    name = c["reframe"]
    title = c["title"]
    pic = CLIPS_DIR / f".tg-{secrets.token_hex(4)}.jpg"
    sent_ids = []
    try:  # the picture is a bonus: if it cannot be made the video is still sent
        report_image(c, pic)
        sent_ids.append(tg_file("sendPhoto", "photo", "before-after.jpg", pic.read_bytes(), "image/jpeg",
                                f"{title}\nbefore / after · green = speaker, yellow = nobody talking so one face is framed")["message_id"])
    except Exception as e:
        tg_say(f"(no before/after picture for {title}: {e})")
    finally:
        pic.unlink(missing_ok=True)
    path = CLIPS_DIR / name
    check_cancel()
    send, temp = fit_telegram(path)
    try:
        check_cancel()   # nothing more goes out once Cancel all is pressed
        safe = (re.sub(r"[^\w .()-]", "", title).strip()[:60] or "short") + ".mp4"
        sent_ids.append(tg_file("sendDocument", "document", safe, send, "video/mp4",
                                f"{title}\n{c.get('length', 0)} s · {send.stat().st_size / 1048576:.1f} MB")["message_id"])
        title_text, desc_text = post_text(c)   # tap a grey box in Telegram to copy it
        tg_say(f"Title\n<code>{html.escape(title_text, quote=False)}</code>\n\n"
               f"Description\n<code>{html.escape(desc_text, quote=False)}</code>", html_mode=True)
    finally:
        if temp:
            send.unlink(missing_ok=True)
        with STATE_LOCK:  # replying to either message opens the editor; only the newest 300 are kept
            msgs = STATE["tg"]["msgs"]
            msgs.update({str(i): c["id"] for i in sent_ids})
            for old in list(msgs)[:-300]:
                del msgs[old]
            save_state()


# ---------------------------------------------------------------- delivery groups (zip or one by one)
# Every JSON that is queued becomes a group: its shorts go through the same pipeline (cut, analyse, reframe), and
# then either each short is delivered on its own ("single") or, once all are done, they go out together as a zip.
# dest "tg": delivered in Telegram; dest "site": nothing is sent, the site shows the cards and the zip link.
# Zips stay on the server in clips/zips. Podcasts are always zipped.

# ZIPS_DIR is set with the storage at the top
ZIPJOB = {"state": "idle", "name": "", "done": 0, "total": 0, "note": ""}   # the zip being written now (Zip node)


def new_group(ids, kind, mode, dest):
    """Put these queued clips into the pipeline as one group. kind: shows / podcasts; mode: zip / single."""
    gid = secrets.token_hex(4)
    with STATE_LOCK:
        groups = STATE.setdefault("groups", {})
        groups[gid] = {"id": gid, "kind": kind, "mode": mode, "dest": dest, "ids": list(ids), "created": time.time(),
                       "state": "working", "told": [], "zips": [], "note": ""}
        for old in sorted(groups, key=lambda g: groups[g]["created"])[:-40]:
            del groups[old]
        working = {g for g, v in groups.items() if v["state"] == "working"}
        batch = STATE["tg"]["batch"]   # finished entries of finished groups are dropped, so /status shows what is current
        batch[:] = [b for b in batch if not (b.get("sent") or b.get("error")) or b.get("group") in working]
        batch.extend({"id": i, "sent": False, "error": "", "group": gid, "dest": dest, "mode": mode} for i in ids)
        save_state()
    TG_WAKE.set()
    return gid


def entry_of(cid):
    """The pipeline entry of a clip (its latest one), as a copy."""
    with STATE_LOCK:
        return dict(next((b for b in reversed(STATE["tg"]["batch"]) if b["id"] == cid), {}))


def groups_tick():
    """Move every working group on: tell Telegram about newly finished shorts of a zip group, and when every
    short of a group is finished (or failed), deliver it. Runs on the pipeline thread after every clip."""
    ready = []
    with STATE_LOCK:
        batch = STATE["tg"]["batch"]
        clips = {c["id"]: c for c in STATE["clips"]}
        for g in STATE.setdefault("groups", {}).values():
            if g["state"] != "working":
                continue
            entries = {b["id"]: b for b in batch if b.get("group") == g["id"]}
            done = [i for i in g["ids"] if entries.get(i, {}).get("sent")]
            failed = [i for i in g["ids"] if entries.get(i, {}).get("error")]
            new = [i for i in done if i not in g["told"]]
            if g["mode"] == "zip" and g["dest"] == "tg":   # "Done 2/5: title" as each short is ready
                for k, i in enumerate(new, len(g["told"]) + 1):
                    ready.append(("say", f"Done {k}/{len(g['ids'])}: {clips.get(i, {}).get('title', i)}"))
            g["told"] += new
            if len(done) + len(failed) >= len(g["ids"]):
                g["state"] = "zipping" if g["mode"] == "zip" and done else "done"
                stopped_ = sum(1 for i in failed if entries.get(i, {}).get("error") == "cancelled")
                g["result"] = {"done": len(done), "failed": len(failed) - stopped_, "cancelled": stopped_}
                ready.append(("finish", g["id"]))
        save_state()
    for what, arg in ready:
        if what == "say":
            tg_say(arg)
        else:
            finish_group(arg)


def plural(n, word):
    return f"{n} {word}" + ("" if n == 1 else "s")


def finish_group(gid):
    with STATE_LOCK:
        g = dict(STATE["groups"][gid])
    res, label = g["result"], ("Podcasts" if g["kind"] == "podcasts" else "Shows")
    extra = (f", {res['failed']} failed (see /status)" if res["failed"] else "") + \
            (f", {res['cancelled']} cancelled" if res.get("cancelled") else "")
    if g["state"] == "done":   # one by one: everything was already delivered
        if g["dest"] == "tg":
            tg_say(f"{label} batch finished: {res['done']} {'sent' if g['mode'] == 'single' else 'done'}{extra}.")
        return
    try:
        if g["dest"] == "tg":
            tg_say(f"All {label.lower()} done ({res['done']} ready{extra}). Zipping...")
        names = build_zips(g)
        with STATE_LOCK:
            STATE["groups"][gid].update(state="done", zips=names)
            save_state()
    except Exception as e:
        with STATE_LOCK:
            STATE["groups"][gid].update(state="failed", note=str(e) or type(e).__name__)
            save_state()
        if g["dest"] == "tg":
            tg_say(f"Could not make the {label.lower()} zip: {e}")


def zip_folder(c):
    """The folder a short goes in inside the zip: one per source video (an episode, or a YouTube episode)."""
    if c.get("podcast"):
        ep = c.get("label", "")[len(c.get("channel", "")) + 3:] if c.get("channel") else c.get("label", "")
        name = f"{c.get('channel', '')} - {ep}" if c.get("channel") else ep
    else:
        name = c.get("label") or "Imported"
    return safe_name(name, 90)


def zip_link(name):
    """A link that downloads a zip from this server (PUBLIC_URL makes it work away from home)."""
    return editor_url("x").rsplit("/#", 1)[0] + "/zip?name=" + quote(name)


def build_zips(g):
    """Zip the group's finished shorts into ONE zip, with a folder for every source video (each holding its shorts and
    their titles and descriptions), plus one list of everything at the top. Saved in the zips folder. For Telegram the
    zip is sent as one file when it fits the bot's 50 MB limit; a bigger one is sent as a download link instead."""
    with STATE_LOCK:
        clips = [dict(c) for i in g["ids"] for c in STATE["clips"] if c["id"] == i]
    items = []
    for n, c in enumerate([c for c in clips if c.get("reframe") and (CLIPS_DIR / c["reframe"]).is_file()], 1):
        title, desc = post_text(c)
        folder = zip_folder(c)
        items.append({"n": n, "path": CLIPS_DIR / c["reframe"], "folder": folder,
                      "name": f"{folder}/{n:02d} {safe_name(c['title'], 60)}.mp4",
                      "post": f"{n:02d}. {title}\n{desc}", "id": c["id"], "title": title, "desc": desc})
    if not items:
        raise ValueError("none of the shorts finished")
    need_storage()
    ZIPS_DIR.mkdir(parents=True, exist_ok=True)
    name = f"{'Podcasts' if g['kind'] == 'podcasts' else 'Shows'} {time.strftime('%Y-%m-%d %H%M')} {g['id']}.zip"
    ZIPJOB.update(state="working", name=name, done=0, total=sum(it["path"].stat().st_size for it in items), note="")
    folders = {}
    for it in items:
        folders.setdefault(it["folder"], []).append(it)
    manifest = {"clipper": 2, "clips": [{"file": it["name"], "clip": it["id"], "title": it["title"],
                                         "desc": it["desc"]} for it in items]}
    try:
        try:
            with zipfile.ZipFile(ZIPS_DIR / name, "w", zipfile.ZIP_STORED, allowZip64=True) as z:   # mp4 does not compress
                for folder, part in folders.items():
                    for it in part:
                        ZIPJOB["note"] = f"Packing {it['name']}"
                        info = zipfile.ZipInfo(it["name"], date_time=time.localtime()[:6])
                        with open(it["path"], "rb") as src, z.open(info, "w", force_zip64=True) as dst:
                            for chunk in iter(lambda: src.read(1 << 20), b""):
                                check_cancel()
                                dst.write(chunk)
                                ZIPJOB["done"] += len(chunk)
                    z.writestr(f"{folder}/titles and descriptions.txt", "\n\n".join(it["post"] for it in part) + "\n")
                z.writestr("titles and descriptions.txt", "\n\n".join(
                    f"[{folder}]\n" + "\n\n".join(it["post"] for it in part) for folder, part in folders.items()) + "\n")
                z.writestr("clipper.json", json.dumps(manifest, indent=1))   # lets the Re-edit page find the clips again
        except Exception:
            (ZIPS_DIR / name).unlink(missing_ok=True)
            raise
        size = (ZIPS_DIR / name).stat().st_size
        if g["dest"] == "tg":
            check_cancel()
            caption = (f"{name}\n{len(items)} shorts in {plural(len(folders), 'folder')}: "
                       + ", ".join(folders) + "\nTitles and descriptions are in the zip.")
            if size <= TG_MAX:
                ZIPJOB["note"] = f"Sending {name}"
                tg_file("sendDocument", "document", name, ZIPS_DIR / name, "application/zip", caption)
            else:
                note = "" if SECRETS.get("PUBLIC_URL") else "\n(Works on your home network. Put PUBLIC_URL=... in grok_key.txt to use it anywhere.)"
                tg_say(f"{caption}\n\nThe zip is {size / 1048576:.0f} MB, over Telegram's 50 MB bot limit, so here is the "
                       f"download link instead:\n{zip_link(name)}{note}")
        ZIPJOB.update(state="done", note=f"{plural(len(items), 'short')} in {plural(len(folders), 'folder')}, {size / 1048576:.1f} MB")
        return [name]
    except Exception as e:
        ZIPJOB.update(state="failed", note=str(e)[:200])
        raise


def send_group(gid):
    """Send a finished group's shorts to Telegram as zip parts now (a site batch, or again)."""
    if not (TG["token"] and tg_owner()):
        raise ValueError("The Telegram bot is not set up.")
    with STATE_LOCK:
        g = dict(STATE.get("groups", {}).get(gid) or {})
    if not g:
        raise ValueError("Batch not found.")
    if g.get("state") in ("working", "zipping"):
        raise ValueError("That batch is still being made.")
    g["dest"], gen = "tg", CANCEL["gen"]

    def work():
        JOB.gen = gen
        try:
            build_zips(g)
        except Exception as e:
            log("send zip:", e)
            tg_say(f"Could not send the zip: {e}")
    threading.Thread(target=work, daemon=True).start()
    return {"ok": True}


def groups_overview():
    """The newest groups for the site: progress and zip downloads."""
    with STATE_LOCK:
        batch = list(STATE["tg"]["batch"])
        out = []
        for g in sorted(STATE.get("groups", {}).values(), key=lambda g: -g["created"])[:12]:
            entries = {b["id"]: b for b in batch if b.get("group") == g["id"]}
            done = sum(1 for i in g["ids"] if entries.get(i, {}).get("sent"))
            failed = sum(1 for i in g["ids"] if entries.get(i, {}).get("error"))
            out.append({**{k: g.get(k) for k in ("id", "kind", "mode", "dest", "state", "zips", "note", "created")},
                        "total": len(g["ids"]), "done": g.get("result", {}).get("done", done),
                        "failed": g.get("result", {}).get("failed", failed)})
    return out


# ---------------------------------------------------------------- waiting podcast batches
# A podcast JSON is not queued straight away: it waits here until "Done" (bot button or site button), so several
# /podcast rounds can be collected first. Then they are all queued together as one zip.

def json_kind(text):
    """'podcasts' if the JSON's shorts point at podcast episodes, else 'shows', plus how many shorts it has."""
    text = re.sub(r"^\s*```(?:json)?|```\s*$", "", text.strip())
    try:
        data = json.loads(text)
    except ValueError as e:
        raise ValueError(f"That is not valid JSON: {e}")
    if isinstance(data, dict):
        data = data.get("shorts", [data])
    if not isinstance(data, list) or not data:
        raise ValueError('Expected {"shorts": [...]}')
    with STATE_LOCK:
        pods = set(STATE.get("podcast_items", {}))
    names = {os.path.basename(p) for p in pods}
    files = [str(e.get("file", "")).strip() for e in data if isinstance(e, dict)]
    pod = any(f in pods or os.path.basename(f) in names for f in files)
    return ("podcasts" if pod else "shows"), len(data)


def pod_pending():
    with STATE_LOCK:
        p = STATE.setdefault("pod_pending", [])
        return {"batches": len(p), "shorts": sum(x["shorts"] for x in p)}


def pod_pending_add(text):
    kind, n = json_kind(text)
    if kind != "podcasts":
        raise ValueError("These shorts are not from the picked podcast episodes (is it a shows JSON?).")
    with STATE_LOCK:
        STATE.setdefault("pod_pending", []).append({"text": text, "shorts": n, "at": time.time()})
        save_state()
    return {"added": n, **pod_pending()}


def pod_pending_start(dest):
    """Done: queue every waiting podcast JSON as one zip group."""
    with STATE_LOCK:
        waiting = STATE.setdefault("pod_pending", [])
        texts = [x["text"] for x in waiting]
        waiting.clear()
        save_state()
    if not texts:
        raise ValueError("No podcast shorts are waiting. Send or paste a podcasts JSON first.")
    ids, skipped = [], []
    for t in texts:
        try:
            r = queue_shorts(t)
            ids += r["ids"]
            skipped += r["skipped"]
        except ValueError as e:
            skipped.append(str(e))
    gid = new_group(ids, "podcasts", "zip", dest) if ids else None
    return {"added": len(ids), "skipped": skipped, "group": gid}


def pod_pending_clear():
    with STATE_LOCK:
        STATE["pod_pending"] = []
        save_state()
    return pod_pending()


def queue_for(text, test, mode, dest):
    """Queue a JSON from the site or the bot as one group. Podcasts are always zipped; a test is one short, single."""
    kind, _ = json_kind(text)
    res = queue_shorts(text, 1 if test else 0)
    if res["added"]:
        res["group"] = new_group(res["ids"], kind, "single" if test else ("zip" if kind == "podcasts" else mode), dest)
    res["kind"] = kind
    return res


SENDING = set()   # clips whose finished short is being uploaded to Telegram right now


def send_one(cid, gen):
    """Upload one finished short (a one-by-one Telegram group) on its own thread, so the pipeline keeps moving."""
    JOB.gen = gen
    try:
        c = tg_clip(cid)
        tg_send_result(c)
        tg_mark(cid, sent=True)
    except Exception as e:
        if not cancelled(gen) and entry_of(cid).get("error") != "cancelled":
            tg_fail(cid, f"could not send ({e}). The file is in {CLIPS_DIR}")
    finally:
        SENDING.discard(cid)
        TG_WAKE.set()


def pipeline_tick():
    """Move every clip in the pipeline one step on, without waiting on any of them: cut (queue worker, downloads run
    beside it) -> face analysis (one at a time) -> reframe render (one at a time) -> deliver. So while one clip's
    YouTube video downloads, the clips behind it are cut, analysed and rendered."""
    with STATE_LOCK:
        entries = [dict(b) for b in STATE["tg"]["batch"] if not b.get("sent") and not b.get("error")]
        clips = {c["id"]: c for c in STATE["clips"]}
        analysing = any(c.get("analysis_state") == "working" for c in STATE["clips"])
        rendering = any(c.get("reframe_state") == "working" for c in STATE["clips"])
    for b in entries:
        cid, c = b["id"], clips.get(b["id"])
        if c is None:
            tg_mark(cid, error="the clip is gone")
            continue
        if c["state"] in ("queued", "working"):
            continue
        if c["state"] != "done":
            tg_fail(cid, c.get("error") or "the cut failed")
            continue
        if c["analysis_state"] == "failed":
            tg_fail(cid, "analysis: " + (c.get("analysis_error") or "failed"))
            continue
        if c["analysis_state"] != "done":
            if c["analysis_state"] != "working" and not analysing:
                try:
                    start_analysis({"id": cid})
                    analysing = True
                except ValueError as e:
                    if "already" not in str(e):
                        tg_fail(cid, str(e))
            continue
        if c["reframe_state"] == "failed":
            tg_fail(cid, "reframe: " + (c.get("reframe_error") or "failed"))
            continue
        if c["reframe_state"] == "working":
            continue
        if not (c["reframe_state"] == "done" and c.get("reframe")):
            if not rendering:
                try:
                    start_reframe_render({"id": cid})
                    rendering = True
                except ValueError as e:
                    if "already" not in str(e):
                        tg_fail(cid, str(e))
            continue
        if b.get("dest", "tg") == "tg" and b.get("mode", "single") == "single":
            if cid not in SENDING:
                SENDING.add(cid)
                threading.Thread(target=send_one, args=(cid, CANCEL["gen"]), daemon=True).start()
        else:
            tg_mark(cid, sent=True)   # zip groups: ready, waiting for the rest of the group


def tg_pipeline():
    while True:
        TG_WAKE.clear()
        try:
            pipeline_tick()
        except Exception as e:   # keep the pipeline alive whatever happens
            log("pipeline:", e)
        try:
            groups_tick()
        except Exception as e:
            log("groups:", e)
        TG_WAKE.wait(2)


def tg_today(reroll):
    try:
        tg_say("Picking episodes (embedded subtitles can take a minute the first time)...")
        start_show_pick(reroll, "tg")
        while SHOWPICK["state"] == "working":
            time.sleep(1.5)
        if SHOWPICK["state"] != "done" or not SHOWPICK.get("result"):
            return tg_say("Could not pick today's batch: " + (SHOWPICK["error"] or "stopped"))
        d = SHOWPICK["result"]
        info = "\n".join(f"• {e['label']}: {e['fresh']} lines" for e in d["episodes"])
        tg_file("sendDocument", "document", f"clipper-today-{d['date']}.txt", d["text"].encode("utf-8"), "text/plain",
                f"Today's batch, {d['date']}\n{info}\n\nGive it to Claude, then send me the shorts.json file it creates.")
    except Exception as e:
        tg_say(f"Could not pick today's batch: {e}")


def tg_podcasts(reroll=False):
    """/podcast: PODCAST_COUNT new podcast episodes as a .txt, every time it is sent (no daily limit)."""
    try:
        start_podcast_pick(reroll, "tg")
        tg_say(f"Picking {PODCAST_COUNT} podcast episodes and checking their subtitles (about a minute)...")
        while PODPICK["state"] == "working":
            time.sleep(2)
        if PODPICK["state"] != "done":
            return tg_say("Could not pick podcasts: " + (PODPICK["error"] or "stopped"))
        d = podcast_batch()
        if not d:
            return tg_say("No podcast episodes with subtitles were found.")
        info = "\n".join(f"• {e['label'][:70]} ({e['from']}–{e['to']}, {e['fresh']} lines)" for e in d["episodes"])
        tg_file("sendDocument", "document", f"clipper-podcasts-{time.strftime('%Y-%m-%d-%H%M')}.txt", d["text"].encode("utf-8"),
                "text/plain", f"{len(d['episodes'])} podcasts\n{info}\n\nGive it to Claude, then send me the shorts.json. "
                "I will ask before starting, so you can do another /podcast round first.")
    except Exception as e:
        tg_say(f"Could not pick podcasts: {e}")


POD_BUTTONS = [[("Another 3 podcasts", "pod:more"), ("Done, start", "pod:done")], [("Forget the waiting ones", "pod:clear")]]
SHOW_BUTTONS = [[("Zip", "show:zip"), ("One by one", "show:single")]]


def tg_queued(res, how):
    skipped = "".join("\n• " + x[:160] for x in res["skipped"][:8])
    tg_say(f"Queued {res['added']} {how}." + (f" Skipped {len(res['skipped'])}:{skipped}" if res["skipped"] else "")
           + ("\n/status shows progress, /cancelall stops it." if res["added"] else ""), keyboard=bool(res["added"]))


def tg_incoming(text, test=False):
    """A shorts.json arrived. /1test: queue its first short now. Podcasts: hold it and ask for another round or Done.
    Shows: ask whether the shorts come back as a zip or one by one."""
    try:
        kind, n = json_kind(text)
        if test:
            res = queue_for(text, True, "single", "tg")
            return tg_queued(res, "test short (sent on its own)")
        if kind == "podcasts":
            p = pod_pending_add(text)
            return tg_say(f"Got {plural(n, 'podcast short')}. Waiting to start: {plural(p['shorts'], 'short')} from "
                          f"{p['batches']} batch{'es' if p['batches'] > 1 else ''}.\nDo another 3 podcasts, or start?",
                          buttons=POD_BUTTONS)
        with STATE_LOCK:
            STATE["tg"]["pending_show"] = text
            save_state()
        tg_say(f"Got {plural(n, 'show short')}. How do you want them?\nZip: each one is rendered on its own and kept on the "
               "server, I tell you as each one is done, then send them all as a zip.\nOne by one: each short is sent as "
               "soon as it is ready.",
               buttons=SHOW_BUTTONS)
    except ValueError as e:
        tg_say(f"Could not read that: {e}")


def tg_callback(cq):
    """A button under one of the bot's messages was pressed."""
    msg = cq.get("message") or {}
    if (msg.get("chat") or {}).get("id") != tg_owner():
        return
    try:
        tg_call("answerCallbackQuery", {"callback_query_id": cq["id"]})
        tg_call("editMessageReplyMarkup", {"chat_id": tg_owner(), "message_id": msg.get("message_id"),
                                           "reply_markup": {"inline_keyboard": []}})   # buttons work once
    except ValueError:
        pass
    data = cq.get("data", "")
    if data.startswith("show:"):
        with STATE_LOCK:
            text = STATE["tg"].pop("pending_show", None)
            save_state()
        if not text:
            return tg_say("Nothing is waiting. Send the shorts.json again.")
        mode = "zip" if data == "show:zip" else "single"
        try:
            res = queue_for(text, False, mode, "tg")
        except ValueError as e:
            return tg_say(f"Could not read that: {e}")
        tg_queued(res, "show shorts as a zip (I will tell you as each one is done)" if mode == "zip"
                  else "show shorts, sent one by one")
    elif data == "pod:more":
        threading.Thread(target=tg_podcasts, daemon=True).start()
    elif data == "pod:done":
        try:
            res = pod_pending_start("tg")
        except ValueError as e:
            return tg_say(str(e))
        tg_queued(res, "podcast shorts. They come back as a zip; I will tell you as each one is done")
    elif data == "pod:clear":
        pod_pending_clear()
        tg_say("Forgot the waiting podcast shorts.")


def tg_json(piece):
    """Text that is meant to be Claude's JSON. A long reply reaches Telegram in several messages, so pieces are joined."""
    if time.time() - TG_BUF["at"] > 120:
        TG_BUF["text"] = ""
    TG_BUF.update(text=TG_BUF["text"] + piece, at=time.time())
    full = TG_BUF["text"]
    if not re.match(r"\s*(```|[\[{])", full):
        TG_BUF["text"] = ""
        return tg_say("Send the shorts.json file Claude made (as a file, not pasted text). /help lists the commands.")
    try:
        json.loads(re.sub(r"^\s*```(?:json)?|```\s*$", "", full.strip()))
    except ValueError as e:
        return tg_say(f"Got {len(full)} characters, but it is not complete JSON yet ({str(e)[:80]}). "
                      "If it is split in parts, send the rest. /cancel forgets it.")
    TG_BUF["text"] = ""
    test, TEST_ARMED["on"] = TEST_ARMED["on"], False
    tg_incoming(full, test)


def tg_handle(msg):
    chat = (msg.get("chat") or {}).get("id")
    if not chat:
        return
    text = (msg.get("text") or "").strip()
    cmd = text.split()[0].split("@")[0].lower() if text.startswith("/") else ""
    owner = tg_owner()
    if not owner:  # the first person to press /start becomes the owner; everyone else is ignored
        if cmd != "/start":
            return
        with STATE_LOCK:
            STATE["tg"]["chat"] = chat
            save_state()
    elif chat != owner:
        return
    if cmd == "/1test":
        replied = (msg.get("reply_to_message") or {}).get("message_id")
        with STATE_LOCK:
            cid = STATE["tg"]["msgs"].get(str(replied))
        if cid:
            return tg_rerun(cid)
        TEST_ARMED["on"] = True
        return tg_say("Test mode: send the shorts.json and I will only make its first short. "
                      "(Or send the file with /1test as its caption.) /cancel turns it off.")
    if msg.get("reply_to_message") and not cmd and not msg.get("document") and tg_reply_edit(msg):
        return
    if text in (BTN_STATUS, BTN_TODAY, BTN_PODCASTS):     # the keyboard buttons send their own label as text
        cmd = {BTN_STATUS: "/status", BTN_TODAY: "/today", BTN_PODCASTS: "/podcast"}[text]
    elif text == BTN_CANCEL:
        cmd = "/cancelall"
    if cmd in ("/start", "/help"):
        tg_say(TG_HELP, keyboard=True)
    elif cmd in ("/cancelall", "/stop"):
        tg_say(cancel_all()["summary"])
    elif cmd in ("/podcast", "/podcasts", "/podreroll"):
        threading.Thread(target=tg_podcasts, daemon=True).start()
    elif cmd == "/waiting":
        p = pod_pending()
        tg_say(f"Waiting to start: {p['shorts']} podcast shorts from {p['batches']} batches." if p["batches"]
               else "No podcast shorts are waiting.", buttons=POD_BUTTONS if p["batches"] else None)
    elif cmd in ("/today", "/reroll"):
        threading.Thread(target=tg_today, args=(cmd == "/reroll",), daemon=True).start()
    elif cmd == "/status":
        tg_say(tg_status(), html_mode=True)
    elif cmd == "/cancel":
        TG_BUF["text"] = ""
        TEST_ARMED["on"] = False
        tg_say("Cleared.")
    elif msg.get("document"):
        doc = msg["document"]
        if doc.get("file_size", 0) > 5_000_000:
            return tg_say("That file is too big to be the JSON.")
        tg_say(f"Reading {doc.get('file_name') or 'the file'}...")
        info = tg_call("getFile", {"file_id": doc["file_id"]})
        with urllib.request.urlopen(f"{TG_API}/file/bot{TG['token']}/{info['file_path']}", timeout=60) as r:
            test = TEST_ARMED["on"] or (msg.get("caption") or "").strip().lower().startswith("/1test")
            TEST_ARMED["on"] = False
            tg_incoming(decode(r.read(5_000_001)), test)
    elif text and not cmd:
        tg_json(text)


def tg_bot():
    with STATE_LOCK:
        offset = STATE["tg"].get("offset", 0)
    try:
        tg_call("setMyCommands", {"commands": [
            {"command": "today", "description": "Today's picked episodes as a .txt"},
            {"command": "reroll", "description": "A random batch instead"},
            {"command": "podcast", "description": "3 new podcast episodes as a .txt (as often as you like)"},
            {"command": "waiting", "description": "Podcast shorts waiting to start"},
            {"command": "1test", "description": "Try it on one clip"},
            {"command": "status", "description": "Progress of the shorts"},
            {"command": "cancelall", "description": "Stop every job (finished shorts are kept)"},
            {"command": "cancel", "description": "Forget a half-sent JSON"}]})
    except ValueError as e:
        log("Telegram:", e, flush=True)
    while True:
        try:
            updates = tg_call("getUpdates", {"offset": offset, "timeout": 30,
                                             "allowed_updates": ["message", "callback_query"]}, timeout=50)
        except ValueError as e:
            log("Telegram:", e, flush=True)
            time.sleep(5)
            continue
        for u in updates:
            offset = u["update_id"] + 1
            try:
                if u.get("callback_query"):
                    tg_callback(u["callback_query"])
                else:
                    tg_handle(u.get("message") or {})
            except Exception as e:  # a bad message must not stop the bot
                tg_say(f"Something went wrong: {e}")
        if updates:
            with STATE_LOCK:
                STATE["tg"]["offset"] = offset
                save_state()


# ---------------------------------------------------------------- post / scrap, hand-placed frames

def final_file(c):
    """The file a clip is posted as: the reframed short, or the plain cut when it is already vertical."""
    for name in (c.get("reframe"), c.get("output")):
        if name and (CLIPS_DIR / name).is_file():
            return name
    return None


def publish(c):
    """Link the clip's final file into POST_DIR (call with STATE_LOCK held)."""
    name = final_file(c)
    if not name:
        raise ValueError("This clip has no finished file to post yet.")
    need_storage()
    POST_DIR.mkdir(parents=True, exist_ok=True)
    dest = POST_DIR / f"{safe_name(c['title'], 70)} {c['id']}.mp4"
    if c.get("posted") and c["posted"] != dest.name:
        (POST_DIR / c["posted"]).unlink(missing_ok=True)
    link_or_copy(CLIPS_DIR / name, dest)
    c["posted"] = dest.name


def set_verdict(body):
    verdict = str(body.get("verdict", ""))
    if verdict not in ("post", "scrap", ""):
        raise ValueError("Bad verdict.")
    with STATE_LOCK:
        c = find_clip(body.get("id"))
        if verdict == "post":
            publish(c)
        elif c.get("posted"):
            (POST_DIR / c["posted"]).unlink(missing_ok=True)
            c["posted"] = ""
        c["verdict"] = verdict
        save_state()
        return {"verdict": verdict, "posted": c["posted"]}


def save_frame(body):
    """The editor's hand-placed window positions and caption style for one clip (used by the next render)."""
    keys = body.get("manual") or []
    if not isinstance(keys, list) or len(keys) > 2000:
        raise ValueError("Bad keyframes.")
    clean = []
    for k in keys:
        t, p = float(k[0]), float(k[1])
        if not (math.isfinite(t) and math.isfinite(p)) or t < 0 or p < 0:
            raise ValueError("Bad keyframe.")
        clean.append([round(t, 3), round(p, 1)])
    style = check_style(body.get("style"))
    with STATE_LOCK:
        c = find_clip(body.get("id"))
        c.update(manual=sorted(clean), style=style)
        save_state()
    return {"manual": c["manual"], "style": style}


def clip_cue_list(q):
    """Subtitle lines on the clip's own timeline, for the editor's caption preview."""
    with STATE_LOCK:
        c = dict(find_clip(q.get("id")))
    if not c.get("track"):
        return {"cues": []}
    try:
        cues = clip_cues(cue_entries(subtitle_raw(c["file"], c["track"])), [tuple(x) for x in c["segments"]])
    except (ValueError, OSError, subprocess.TimeoutExpired) as e:
        return {"cues": [], "error": str(e)}
    return {"cues": [[round(a, 3), round(b, 3), t] for a, b, t in cues]}


def posted_list():
    with STATE_LOCK:
        clips = [dict(c) for c in STATE["clips"] if c.get("verdict") == "post" and c.get("posted")]
    out = []
    for c in sorted(clips, key=lambda c: -c["created"]):
        f = POST_DIR / c["posted"]
        if f.is_file():
            title, desc = post_text(c)
            out.append({"id": c["id"], "title": c["title"], "label": c.get("label", ""), "file": c["posted"],
                        "size": f.stat().st_size, "length": c.get("length", 0), "post_title": title, "post_desc": desc})
    return {"posted": out, "folder": str(POST_DIR)}


# ---------------------------------------------------------------- re-edit: a zip of clips dropped on the page
# Zips made by Clipper carry clipper.json, which names the clip behind every video, so those clips open in the
# editor with their plain cut, analysis and subtitles (move the frame, the captions, render again). Older zips are
# matched on their titles. Anything else becomes a new clip from the video itself (no subtitles, so no captions).

REDIT_MAX = 8 * 1024 ** 3


def video_duration(path):
    try:
        return float(probe(str(path), "V:0", "format=duration").splitlines()[0])
    except (ValueError, IndexError):
        return 0.0


def zip_titles(text):
    """{number: (title, description)} from a zip's 'titles and descriptions.txt'."""
    out, cur = {}, None
    for line in text.replace("\r\n", "\n").split("\n"):
        if re.fullmatch(r"\[[^\]]*\]", line.strip()):   # a folder heading in the zip's top list
            cur = None
            continue
        m = re.match(r"^(\d{2,3})\. (.*)$", line)
        if m:
            cur = int(m.group(1))
            out[cur] = [m.group(2).strip(), []]
        elif cur is not None:
            out[cur][1].append(line)
    return {k: (t, "\n".join(d).strip()) for k, (t, d) in out.items()}


def redit_import(stream, length, filename):
    if length <= 0 or length > REDIT_MAX:
        raise ValueError("Drop a zip of up to 8 GB.")
    need_storage()
    REDIT_DIR.mkdir(parents=True, exist_ok=True)
    sid = time.strftime("%Y%m%d-%H%M%S-") + secrets.token_hex(2)
    folder, tmp = REDIT_DIR / sid, REDIT_DIR / f".{sid}.zip"
    left = length
    try:
        with open(tmp, "wb") as f:
            while left > 0:
                chunk = stream.read(min(left, 1 << 20))
                if not chunk:
                    raise ValueError("The upload was cut off.")
                f.write(chunk)
                left -= len(chunk)
        try:
            z = zipfile.ZipFile(tmp)
        except zipfile.BadZipFile:
            raise ValueError("That is not a zip file.")
        with z:
            names = [i for i in z.infolist() if not i.is_dir()]
            manifest, titles = {}, {}
            for i in names:
                base = os.path.basename(i.filename)
                if base == "clipper.json":
                    try:
                        manifest = {m["file"]: m for m in json.loads(z.read(i)).get("clips", [])}
                    except (ValueError, KeyError, TypeError, AttributeError):
                        manifest = {}
                elif base.lower().endswith(".txt") and "title" in base.lower():
                    titles.update(zip_titles(decode(z.read(i))))
            videos = [i for i in names if Path(i.filename).suffix.lower() in VIDEO_EXT
                      and not os.path.basename(i.filename).startswith((".", "__MACOSX"))
                      and "__MACOSX" not in i.filename]
            if not videos:
                raise ValueError("No videos in that zip.")
            folder.mkdir()
            with STATE_LOCK:
                by_id = {c["id"]: c for c in STATE["clips"]}
                by_title = {}
                for c in STATE["clips"]:
                    by_title.setdefault(safe_name(c["title"], 60).lower(), c)
            ids, known, imported = [], 0, 0
            for i in sorted(videos, key=lambda x: x.filename):
                base = os.path.basename(i.filename)
                m = re.match(r"^(\d{2,3}) (.*)$", Path(base).stem)
                title, desc = titles.get(int(m.group(1)), ("", "")) if m else ("", "")
                entry = manifest.get(i.filename) or manifest.get(base) or {}
                clip = by_id.get(entry.get("clip", ""))
                if clip is None and m:
                    clip = by_title.get((safe_name(title, 60) if title else m.group(2)).lower())
                if clip is not None:
                    ids.append(clip["id"])
                    known += 1
                    continue
                dest = folder / f"{len(ids):03d} {safe_name(base, 110)}"   # two folders may hold the same name
                with z.open(i) as src, open(dest, "wb") as out:
                    shutil.copyfileobj(src, out, 1 << 20)
                dur = video_duration(dest)
                if dur <= 0.3:
                    dest.unlink(missing_ok=True)
                    continue
                title = (entry.get("title") or title or (m.group(2) if m else Path(base).stem))[:120]
                desc = entry.get("desc") or desc
                cid = secrets.token_hex(6)
                with STATE_LOCK:
                    STATE["clips"].append({
                        "id": cid, "file": str(dest), "track": "", "label": "Imported", "title": title, "stamps": [],
                        "segments": [[0.0, round(dur, 3)]], "length": int(round(dur)), "created": time.time(),
                        "state": "queued", "status": "Waiting...", "progress": 0, "error": "", "output": "", "blur": "",
                        "blur_state": "", "blur_progress": 0, "blur_error": "", **REFRAME_FIELDS, "imported": True,
                        "tailed": True, "manual": [], "verdict": "", "posted": "",
                        **({"desc_override": desc} if desc else {})})
                ids.append(cid)
                imported += 1
    finally:
        tmp.unlink(missing_ok=True)
    if not ids:
        raise ValueError("Nothing usable was in that zip.")
    with STATE_LOCK:
        STATE["redit"].insert(0, {"sid": sid, "created": time.time(), "name": str(filename)[:120], "ids": ids})
        del STATE["redit"][30:]
        save_state()
    wake_queue()
    log(f"Re-edit: {filename}: {known} known clips, {imported} imported")
    return {"sid": sid, "known": known, "imported": imported, "ids": ids}


def redit_list():
    with STATE_LOCK:
        return {"sessions": json.loads(json.dumps(STATE["redit"]))}


# ---------------------------------------------------------------- animator (animated faceless shorts)
# Flow, one project per script:
#   1. Scripts: animator_channels.json lists channel slots (slot-success, slot-english...) and only their scopes.
#      Groq picks the day's topic in every scope and writes a title and plain narration, one request per scope.
#   2. Voice: Kokoro-FastAPI (Docker, started by Clipper) reads each script; its word timings go to timing.json.
#   3. Scene: the scene prompt (script + word timings, plus your style picture, attached by hand) asks Claude for two
#      files: images.json (every picture, and whether its background is removed) and scene.py (the Manim code).
#   4. Images: each picture is searched (ddgs), the best resolution is downloaded; the ones marked cutout go through
#      rem.it (or rembg) and their cut sides are measured, so a photo cut at the chest is glued to the frame's edge.
#   5. Render: Manim renders 1080x1920 with clipkit.py (helpers + timing + assets); the voice is muxed in.
# Everything is saved on the drive in <clipper>/animator/<slot>/<date> <title> <id>/.

ANIM_CHANNELS_FILE = APP_DIR / "animator_channels.json"
KOKORO_URL = (os.environ.get("KOKORO_URL") or SECRETS.get("KOKORO_URL") or "http://127.0.0.1:8880").rstrip("/")
KOKORO_IMAGE = os.environ.get("KOKORO_IMAGE") or SECRETS.get("KOKORO_IMAGE") or "ghcr.io/remsky/kokoro-fastapi-cpu:latest"
KOKORO_CONTAINER = os.environ.get("KOKORO_CONTAINER") or "kokoro"
REMIT_URL = (os.environ.get("REMIT_URL") or SECRETS.get("REMIT_URL") or "http://127.0.0.1:8686").rstrip("/")
DOCKER_SOCK = os.environ.get("DOCKER_SOCK") or "/var/run/docker.sock"
ANIM_FPS = 30
ANIM_WORDS = (135, 170)          # words per script: about 55 to 65 seconds at Kokoro's pace
ANIM_MAX_IMAGES = 10
ANIM_FIELDS = {"voice_state": "", "voice_progress": 0, "voice_error": "", "images_state": "", "images_progress": 0,
               "images_error": "", "render_state": "", "render_progress": 0, "render_error": ""}

DOCKER = {"state": "idle", "step": "", "progress": 0, "message": "Not started", "error": "", "container": ""}
KOKORO = {"state": "idle", "progress": 0, "message": "Not loaded", "error": "", "voices": [], "url": KOKORO_URL}
REMIT = {"state": "unknown", "message": ""}
KOKORO_LOCK = threading.Lock()
ANIM_WAKES = {k: threading.Event() for k in ("voice", "images", "render")}
ANIM_JOB = {"voice": "", "images": "", "render": ""}   # project id each worker is on now


def anim_wake():
    for e in ANIM_WAKES.values():
        e.set()


def anim_data():
    """Call with STATE_LOCK held."""
    a = STATE.setdefault("anim", {})
    a.setdefault("projects", [])
    a.setdefault("used", {})     # slot -> topics already made, so the story prompt does not repeat them
    return a


def anim_find(pid):
    """Call with STATE_LOCK held."""
    p = next((x for x in anim_data()["projects"] if x["id"] == pid), None)
    if p is None:
        raise ValueError("Animation project not found.")
    return p


def proj_dir(p):
    return Path(p["folder"])


# ------------------------------------------------ channels and Groq (writes one script per scope, one request at a time)
# animator_channels.json only lists each channel's scopes. Groq picks the day's topic inside every scope and writes
# its title and narration. Each scope is its own request, sent one after another with a pause, so a run never hits
# the context limit and rate limits are waited out (the Groq node shows the wait and Groq's remaining quota).

GROQ_URL = os.environ.get("GROQ_URL") or "https://api.groq.com/openai/v1/chat/completions"
GROQ_MODEL = os.environ.get("GROQ_MODEL") or SECRETS.get("GROQ_MODEL") or "openai/gpt-oss-120b"
GROQ_GAP = 2.0          # seconds between two requests
GROQ_MAX_WAIT = 900     # a rate limit asking for a longer wait than this (a daily cap) stops the run
GROQ = {"state": "idle", "slot": "", "done": 0, "total": 0, "current": "", "message": "Not started", "error": "",
        "wait_until": 0.0, "limits": {}, "items": [], "model": GROQ_MODEL, "stop": False, "requests": 0}
GROQ_LOCK = threading.Lock()


def groq_key():
    return os.environ.get("GROQ_API_KEY") or load_secrets().get("GROQ_API_KEY", "")   # read each time: no restart needed


def load_slots():
    """{slot id: slot} from animator_channels.json."""
    try:
        data = json.loads(ANIM_CHANNELS_FILE.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        raise ValueError(f"Could not read {ANIM_CHANNELS_FILE.name} (put it next to clipper.py): {e}")
    slots = {}
    for s in data.get("slots", []):
        if isinstance(s, dict) and s.get("slot") and s.get("scopes"):
            slots[s["slot"]] = s
    if not slots:
        raise ValueError(f"{ANIM_CHANNELS_FILE.name} has no slots.")
    return slots, {}


GROQ_SYSTEM = ("You write narration for faceless YouTube Shorts. A text-to-speech voice reads your script exactly as you "
               "write it, character for character. You only state facts you are sure are true. You answer with JSON only.")

GROQ_PROMPT = """Channel: {NAME}: {DESC}
Audience: {AUDIENCE}
Tone: {TONE}

Scope: {SCOPE}. {BRIEF}
Choose ONE specific topic inside this scope: the most interesting, surprising or useful one you can tell well in about a minute. It must be clearly different from every topic this channel already made:
{USED}

Write:
- title: a YouTube title, under 70 characters.
- script: the narration, {MIN} to {MAX} words.
  - It opens with the hook: one or two short sentences, under 16 words together, that make someone stop scrolling: a bold claim, a surprising number, a sharp contrast. Never open with "Did you know", "In this video", "Hey guys" or the channel name.
  - Then one clear arc: setup, build-up, and a payoff that rewards the hook. Concrete names, places, years and amounts. Short sentences, one idea each.
  - The last sentence is exactly: {CTA}

A text-to-speech voice reads the script exactly as written, so:
- Plain statements only. Do not use question marks at all: turn every question into a statement ("Here is why it failed." instead of "Why did it fail?").
- No emotion tags, sound tags or stage directions, no brackets, no asterisks, no quotation marks, no emojis, no hashtags, no headings, no lists, no line breaks.
- Write numbers as words the way they are said: "one point five billion dollars", "in two thousand eight", "seventy percent".
- No symbols ($ % & # @ /) and no abbreviations a voice would misread (write "for example", not "e.g.").

Accuracy: only well documented facts. Never invent quotes, numbers, dates or events. Leave out anything you are not sure of.

Answer with JSON only, exactly these keys: {"topic": "the specific topic in a few words", "title": "...", "script": "..."}"""


def clean_script(text):
    """The narration exactly as Kokoro will read it: no tags, asides, symbols or emojis, and no question marks
    (Kokoro reads them badly), so what is stored is what is spoken."""
    t = str(text)
    t = re.sub(r"\[[^\]]*\]|\([^)]*\)|\{[^}]*\}|<[^>]*>", " ", t)
    t = re.sub("[\U0001F000-\U0001FAFF☀-➿️]", "", t)
    t = t.replace("&", " and ").replace("%", " percent").replace("$", "")
    t = re.sub(r"[*_#~`|\\/\"“”@^=+<>]", " ", t)
    t = t.replace("?", ".").replace("…", ".")
    t = re.sub(r"([.!])[.!]+", r"\1", t)
    t = re.sub(r"\s+([.,!;:])", r"\1", t)
    return re.sub(r"\s+", " ", t).strip()


class GroqError(Exception):
    def __init__(self, code, message, retry=None):
        super().__init__(message)
        self.code, self.retry = code, retry


def parse_dur(text):
    """'7.66s', '1m2.5s', '120ms', '2h3m' -> seconds (0 when it cannot be read)."""
    total = 0.0
    for num, unit in re.findall(r"([\d.]+)\s*(ms|h|m|s)", str(text)):
        try:
            total += float(num) * {"ms": 0.001, "s": 1, "m": 60, "h": 3600}[unit]
        except ValueError:
            pass
    return total


def groq_limits(headers):
    if not headers:
        return
    lim = {}
    for k in ("limit-requests", "remaining-requests", "limit-tokens", "remaining-tokens"):
        v = headers.get(f"x-ratelimit-{k}")
        if v and v.isdigit():
            lim[k] = int(v)
    for k in ("reset-requests", "reset-tokens"):
        v = headers.get(f"x-ratelimit-{k}")
        if v:
            lim[k] = round(parse_dur(v), 1)
    if lim:
        lim["at"] = time.time()
        GROQ["limits"] = lim


def groq_request(messages, temperature=0.9, max_tokens=4000):
    key = groq_key()
    if not key:
        raise GroqError(401, "No GROQ_API_KEY. Put GROQ_API_KEY=... in grok_key.txt next to clipper.py.")
    req_body = {"model": GROQ_MODEL, "messages": messages, "temperature": temperature, "max_tokens": max_tokens,
                "response_format": {"type": "json_object"}}
    if "gpt-oss" in GROQ_MODEL or "qwen3" in GROQ_MODEL:   # reasoning models: keep the thinking short, leave room for the script
        req_body["reasoning_effort"] = "low"
    body = json.dumps(req_body).encode()
    req = urllib.request.Request(GROQ_URL, body, {"Content-Type": "application/json", "Authorization": f"Bearer {key}",
                                                  "User-Agent": "Clipper/1.0"})
    GROQ["requests"] += 1
    try:
        with urllib.request.urlopen(req, timeout=120) as r:
            groq_limits(r.headers)
            return json.loads(r.read())
    except urllib.error.HTTPError as e:
        groq_limits(e.headers)
        raw = e.read().decode(errors="replace")
        try:
            msg = json.loads(raw).get("error", {}).get("message", raw)
        except ValueError:
            msg = raw
        retry = None
        if e.headers and e.headers.get("retry-after"):
            try:
                retry = float(e.headers["retry-after"])
            except ValueError:
                retry = None
        m = re.search(r"try again in ([\dhms.]+)", msg)
        if m:
            retry = max(retry or 0, parse_dur(m.group(1)))
        raise GroqError(e.code, msg[:300], retry)
    except (urllib.error.URLError, OSError) as e:
        raise GroqError(0, f"Groq could not be reached ({e})")


def groq_wait(secs, why, gen):
    """Wait secs (shown as a countdown on the Groq node); False if stopped meanwhile."""
    GROQ.update(state="waiting", wait_until=time.time() + secs, message=why)
    while time.time() < GROQ["wait_until"]:
        if GROQ["stop"] or stopped(gen):
            return False
        time.sleep(0.5)
    GROQ.update(state="working", wait_until=0.0, message=f"Trying again: {GROQ.get('current') or 'the next script'}")
    return True


def used_topics(slot):
    with STATE_LOCK:
        return list(anim_data()["used"].get(slot, []))[-60:]


def write_one(s, sc, gen):
    """One scope -> (topic, title, script) from Groq, retrying rate limits and bad answers."""
    used = used_topics(s["slot"])
    prompt = (GROQ_PROMPT.replace("{NAME}", s.get("name", s["slot"])).replace("{DESC}", s.get("description", ""))
              .replace("{AUDIENCE}", s.get("audience", "a broad, curious audience")).replace("{TONE}", s.get("tone", "clear and vivid"))
              .replace("{SCOPE}", sc["name"]).replace("{BRIEF}", sc.get("brief", ""))
              .replace("{USED}", "\n".join(f"- {u}" for u in used) or "- nothing yet")
              .replace("{MIN}", str(ANIM_WORDS[0])).replace("{MAX}", str(ANIM_WORDS[1]))
              .replace("{CTA}", s.get("cta", "Follow for more.")))
    messages = [{"role": "system", "content": GROQ_SYSTEM}, {"role": "user", "content": prompt}]
    limited = bad = 0
    while True:
        if GROQ["stop"] or stopped(gen):
            return None
        lim = GROQ.get("limits") or {}
        if lim.get("remaining-tokens") is not None and lim["remaining-tokens"] < 2500 and lim.get("reset-tokens"):
            left = lim["reset-tokens"] - (time.time() - lim["at"])
            if left > 0 and not groq_wait(left + 1, f"Saving tokens: {lim['remaining-tokens']} left this minute, waiting for the reset", gen):
                return None
        try:
            d = groq_request(messages)
            data = json.loads(d["choices"][0]["message"]["content"])
            script = clean_script(data.get("script", ""))
            words = len(script.split())
            if words < ANIM_WORDS[0] - 25 or words > ANIM_WORDS[1] + 40:
                bad += 1
                if bad <= 2:
                    messages += [{"role": "assistant", "content": d["choices"][0]["message"]["content"]},
                                 {"role": "user", "content": f"The script has {words} words. Rewrite it with {ANIM_WORDS[0]} to "
                                                             f"{ANIM_WORDS[1]} words, same rules, same JSON keys."}]
                    GROQ["message"] = f"{sc['name']}: {words} words, asking for a rewrite"
                    continue
            if not script or not data.get("title"):
                raise ValueError("an empty title or script")
            return str(data.get("topic") or data["title"])[:200], str(data["title"])[:100], script
        except GroqError as e:
            if e.code in (401, 403):
                raise ValueError(f"Groq refused the key: {e}")
            if e.code == 429 or e.code == 0 or e.code >= 500:
                limited += 1
                wait = e.retry if e.retry else min(90, 5 * 2 ** limited)
                if wait > GROQ_MAX_WAIT:
                    raise ValueError(f"Groq's limit is used up for now (it asks to wait {wait / 60:.0f} minutes): {e}")
                if limited > 8:
                    raise ValueError(f"Still rate limited after 8 tries: {e}")
                why = (f"Rate limited by Groq, waiting {wait:.0f}s (try {limited})" if e.code == 429
                       else f"Groq error {e.code or 'network'}, retrying in {wait:.0f}s")
                GROQ["error"] = str(e)[:300]
                if not groq_wait(wait, why, gen):
                    return None
                continue
            raise ValueError(f"Groq {e.code}: {e}")
        except (ValueError, KeyError, IndexError, TypeError) as e:
            bad += 1
            if bad > 3:
                raise ValueError(f"Groq kept answering with something unusable ({e})")
            GROQ["message"] = f"{sc['name']}: unusable answer, asking again"
            time.sleep(1)


def run_groq(slot_id, gen):
    begin_job(None, gen)
    try:
        slots, _ = load_slots()
        s = slots[slot_id]
        items = [{"scope": sc["id"], "name": sc["name"], "state": "queued", "title": "", "error": "", "project": ""}
                 for sc in s["scopes"]]
        GROQ.update(items=items, done=0, total=len(items))
        written = 0
        for k, (it, sc) in enumerate(zip(items, s["scopes"])):
            if GROQ["stop"] or stopped(gen):
                break
            it["state"] = "writing"
            GROQ.update(state="working", current=sc["name"], message=f"Writing {k + 1} of {len(items)}: {sc['name']}")
            try:
                got = write_one(s, sc, gen)
            except ValueError as e:
                it.update(state="failed", error=str(e)[:300])
                GROQ["error"] = str(e)[:300]
                if "refused the key" in str(e) or "used up" in str(e):
                    raise
                continue
            if got is None:
                it["state"] = "stopped"
                break
            topic, title, script = got
            p = create_project(slot_id, {"scope": sc["id"], "topic": topic, "title": title, "script": script})
            it.update(state="done", title=title, project=p["id"])
            written += 1
            GROQ.update(done=written, error="")
            anim_wake()   # its voice starts while Groq writes the next one
            t0 = time.time()
            while time.time() - t0 < GROQ_GAP and not GROQ["stop"]:
                time.sleep(0.2)
        stopped_ = GROQ["stop"] or stopped(gen)
        for it in items:
            if it["state"] in ("queued", "writing"):
                it["state"] = "stopped"
        GROQ.update(state="stopped" if stopped_ else "done", current="", wait_until=0.0,
                    message=f"Wrote {written} of {len(items)} scripts" + (" (stopped)" if stopped_ else ""))
        if written:
            notify(f"Groq wrote {written} scripts", f"{s.get('name', slot_id)}: voices are being made now.")
    except Exception as e:
        GROQ.update(state="failed", error=str(e)[:400], current="", wait_until=0.0, message="Stopped by an error")


def start_groq(slot_id):
    slots, _ = load_slots()
    if slot_id not in slots:
        raise ValueError("Pick a channel first.")
    if not groq_key():
        raise ValueError("No GROQ_API_KEY. Put GROQ_API_KEY=... in grok_key.txt next to clipper.py.")
    need_storage()
    with GROQ_LOCK:
        if GROQ["state"] in ("working", "waiting"):
            raise ValueError("Groq is already writing scripts. Stop it first.")
        GROQ.update(state="working", slot=slot_id, done=0, total=len(slots[slot_id]["scopes"]), current="", error="",
                    message="Starting", wait_until=0.0, stop=False, items=[])
        threading.Thread(target=run_groq, args=(slot_id, CANCEL["gen"]), daemon=True).start()
    return {"ok": True}


def create_project(slot, sc):
    """A new animation project from one script (title + narration), queued for its voice."""
    narration = clean_script(sc.get("script", ""))
    title = str(sc.get("title") or sc.get("topic") or "Short")[:100]
    pid = secrets.token_hex(5)
    folder = ANIM_DIR / safe_name(slot, 40) / f"{time.strftime('%Y-%m-%d')} {safe_name(title, 60)} {pid}"
    folder.mkdir(parents=True, exist_ok=True)
    p = {"id": pid, "slot": slot, "scope": str(sc.get("scope", "")), "topic": str(sc.get("topic", ""))[:200],
         "title": title, "script": narration, "words": len(narration.split()), "folder": str(folder),
         "created": time.time(), "duration": 0, "voice": "", "images": [], "scene_saved": 0, "output": "",
         **ANIM_FIELDS, "voice_state": "queued"}
    (folder / "script.json").write_text(json.dumps({k: p[k] for k in ("slot", "scope", "topic", "title", "script")},
                                                   indent=1), encoding="utf-8")
    (folder / "script.txt").write_text(narration + "\n", encoding="utf-8")
    with STATE_LOCK:
        a = anim_data()
        a["projects"].append(p)
        used = a["used"].setdefault(slot, [])
        used.append(f"{p['scope']}: {p['topic'] or title}")
        del used[:-300]
        save_state()
    return p


# ------------------------------------------------ Docker and Kokoro

class UnixHTTPConnection(http.client.HTTPConnection):
    """HTTP over the Docker socket (the Engine API), so pulls report real progress."""

    def __init__(self, path, timeout=30):
        super().__init__("localhost", timeout=timeout)
        self.unix_path = path

    def connect(self):
        sk = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sk.settimeout(self.timeout)
        sk.connect(self.unix_path)
        self.sock = sk


def docker_call(method, path, body=None, timeout=30):
    conn = UnixHTTPConnection(DOCKER_SOCK, timeout)
    try:
        data = json.dumps(body).encode() if body is not None else None
        conn.request(method, path, body=data, headers={"Content-Type": "application/json"} if data is not None else {})
        r = conn.getresponse()
        return r.status, r.read()
    finally:
        conn.close()


def docker_access():
    """'' when the Docker API answers, else why not (in words someone can act on)."""
    if not os.path.exists(DOCKER_SOCK):
        return "Docker is not installed (or not running). Install it: curl -fsSL https://get.docker.com | sh"
    try:
        st, raw = docker_call("GET", "/_ping", timeout=5)
        return "" if st == 200 else f"Docker answered {st}"
    except PermissionError:
        return ("Clipper's user may not use Docker. Run: sudo usermod -aG docker $USER  (then log out and in, "
                "or restart Clipper's service)")
    except OSError as e:
        return f"Docker is not answering ({e}). Is the docker service running? sudo systemctl start docker"


def kokoro_voices(timeout=3):
    """The voices Kokoro offers, or None when the server is not up."""
    try:
        with urllib.request.urlopen(KOKORO_URL + "/v1/audio/voices", timeout=timeout) as r:
            d = json.loads(r.read())
        v = d.get("voices", d) if isinstance(d, dict) else d
        return [x if isinstance(x, str) else x.get("id") or x.get("name") for x in v] if isinstance(v, list) else []
    except (OSError, ValueError, urllib.error.URLError):
        return None


def docker_pull(image):
    """Pull the Kokoro image through the Engine API; DOCKER["progress"] follows the layers' bytes."""
    name, _, tag = image.rpartition(":")
    if "/" in tag or not name:
        name, tag = image, "latest"
    conn = UnixHTTPConnection(DOCKER_SOCK, 3600)
    try:
        conn.request("POST", f"/images/create?fromImage={quote(name, safe='')}&tag={quote(tag, safe='')}")
        r = conn.getresponse()
        if r.status != 200:
            raise ValueError(f"Docker could not pull {image}: {r.read()[:300].decode(errors='replace')}")
        layers, buf = {}, b""   # id -> [size, done 0..1]
        while True:
            check_cancel()
            chunk = r.read1(65536)
            if not chunk:
                break
            buf += chunk
            while b"\n" in buf:
                line, buf = buf.split(b"\n", 1)
                try:
                    ev = json.loads(line.strip() or b"{}")
                except ValueError:
                    continue
                if ev.get("error"):
                    raise ValueError("Docker pull: " + str(ev["error"])[:300])
                lid, status, pd = ev.get("id"), ev.get("status", ""), ev.get("progressDetail") or {}
                if not lid or len(lid) < 8:
                    continue
                layer = layers.setdefault(lid, [0, 0.0])
                if pd.get("total"):
                    layer[0] = max(layer[0], pd["total"])
                if status == "Downloading" and pd.get("total"):
                    layer[1] = 0.75 * pd.get("current", 0) / pd["total"]
                elif status in ("Download complete", "Verifying Checksum"):
                    layer[1] = max(layer[1], 0.75)
                elif status == "Extracting" and pd.get("total"):
                    layer[1] = 0.75 + 0.25 * pd.get("current", 0) / pd["total"]
                elif status in ("Pull complete", "Already exists"):
                    layer[1] = 1.0
                sizes = [l[0] for l in layers.values() if l[0]]
                avg = sum(sizes) / len(sizes) if sizes else 1
                total = sum(l[0] or avg for l in layers.values())
                frac = sum((l[0] or avg) * l[1] for l in layers.values()) / max(total, 1)
                got = sum(l[0] * min(l[1] / 0.75, 1) for l in layers.values() if l[0])
                DOCKER.update(progress=int(10 + 60 * frac),
                              message=f"Pulling {image}: {got / 1048576:.0f} of {sum(sizes) / 1048576:.0f} MB, "
                                      f"{sum(l[1] >= 1 for l in layers.values())} of {len(layers)} layers done")
    finally:
        conn.close()


def docker_container_state():
    st, raw = docker_call("GET", f"/containers/{KOKORO_CONTAINER}/json")
    if st == 404:
        return None
    if st != 200:
        raise ValueError(f"Docker: {raw[:200].decode(errors='replace')}")
    return json.loads(raw).get("State", {})


def docker_logs(lines=15):
    try:
        st, raw = docker_call("GET", f"/containers/{KOKORO_CONTAINER}/logs?stdout=1&stderr=1&tail={lines}")
    except OSError:
        return ""
    out, i = [], 0
    while i + 8 <= len(raw):   # the log stream is framed: 8-byte header (stream, size) then the text
        size = int.from_bytes(raw[i + 4:i + 8], "big")
        out.append(raw[i + 8:i + 8 + size].decode(errors="replace"))
        i += 8 + size
    return ("".join(out) if out else raw.decode(errors="replace"))[-1500:]


def start_kokoro_container():
    """Docker steps: check Docker, pull the image if missing, create the container if missing, start it."""
    DOCKER.update(state="working", step="Docker", progress=2, message="Checking Docker", error="")
    problem = docker_access()
    if problem:
        raise ValueError(problem)
    port = str(urlparse(KOKORO_URL).port or 8880)
    DOCKER.update(step="Image", progress=8, message=f"Looking for {KOKORO_IMAGE}")
    st, _ = docker_call("GET", f"/images/{quote(KOKORO_IMAGE, safe='/:')}/json")
    if st == 404:
        docker_pull(KOKORO_IMAGE)
    DOCKER.update(step="Container", progress=72, message=f"Preparing the {KOKORO_CONTAINER} container")
    state = docker_container_state()
    if state is None:
        st, raw = docker_call("POST", f"/containers/create?name={KOKORO_CONTAINER}", {
            "Image": KOKORO_IMAGE, "ExposedPorts": {"8880/tcp": {}},
            "HostConfig": {"PortBindings": {"8880/tcp": [{"HostIp": "127.0.0.1", "HostPort": port}]},
                           "RestartPolicy": {"Name": "unless-stopped"}}})
        if st not in (200, 201):
            raise ValueError(f"Docker could not create the container: {raw[:300].decode(errors='replace')}")
        state = {}
    if not state.get("Running"):
        DOCKER.update(step="Start", progress=78, message=f"Starting {KOKORO_CONTAINER}")
        st, raw = docker_call("POST", f"/containers/{KOKORO_CONTAINER}/start")
        if st not in (204, 304):
            raise ValueError(f"Docker could not start the container: {raw[:300].decode(errors='replace')}")
    DOCKER.update(state="ready", step="Running", progress=100, message=f"{KOKORO_CONTAINER} is running on port {port}",
                  container=KOKORO_CONTAINER)


def kokoro_tts(text, voice, speed=1.0, timeout=900):
    """(mp3 bytes, [{word, start_time, end_time}]) from Kokoro-FastAPI's captioned speech endpoint."""
    body = json.dumps({"model": "kokoro", "input": text, "voice": voice, "speed": speed,
                       "response_format": "mp3", "stream": False}).encode()
    req = urllib.request.Request(KOKORO_URL + "/dev/captioned_speech", body, {"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            d = json.loads(r.read())
    except urllib.error.HTTPError as e:
        raise ValueError(f"Kokoro answered {e.code}: {e.read()[:200].decode(errors='replace')}"
                         + (" (update the image: it has no /dev/captioned_speech)" if e.code == 404 else ""))
    except (OSError, urllib.error.URLError) as e:
        raise ValueError(f"Kokoro could not be reached at {KOKORO_URL} ({e})")
    audio = base64.b64decode(d.get("audio") or "")
    if not audio:
        raise ValueError("Kokoro returned no audio.")
    return audio, d.get("timestamps") or []


def ensure_kokoro():
    """Kokoro up and its model loaded: starts the Docker container when the server does not answer, waits for it,
    then makes one tiny request so the model is in memory. KOKORO shows every step for the Kokoro node."""
    with KOKORO_LOCK:
        if KOKORO["state"] == "ready" and kokoro_voices(3) is not None:
            return
        KOKORO.update(state="loading", progress=2, message="Looking for the Kokoro server", error="")
        try:
            if kokoro_voices(3) is None:
                start_kokoro_container()
                KOKORO.update(progress=10, message="Waiting for the Kokoro server (it loads the model at start)")
                t0 = time.time()
                while kokoro_voices(3) is None:
                    check_cancel()
                    waited = time.time() - t0
                    KOKORO["progress"] = int(10 + 60 * min(waited / 90, 1))
                    if waited > 600:
                        raise ValueError("Kokoro did not come up in 10 minutes. Its log:\n" + docker_logs())
                    if int(waited) % 10 == 0 and os.path.exists(DOCKER_SOCK):
                        st = docker_container_state() or {}
                        if st and not st.get("Running") and st.get("Status") in ("exited", "dead"):
                            raise ValueError("The Kokoro container stopped. Its log:\n" + docker_logs())
                    time.sleep(1.5)
            voices = kokoro_voices(5) or []
            KOKORO.update(progress=75, message="Loading the voice model (first words)", voices=voices)
            kokoro_tts("Ready.", "af_heart" if "af_heart" in voices or not voices else voices[0], timeout=300)
            KOKORO.update(state="ready", progress=100, message=f"Ready, {len(voices)} voices", error="")
        except Exception as e:
            KOKORO.update(state="failed", error=str(e) or type(e).__name__, message="Could not start Kokoro")
            if DOCKER["state"] == "working":
                DOCKER.update(state="failed", error=str(e)[:400])
            raise


def start_kokoro_async():
    if KOKORO["state"] == "loading":
        return
    gen = CANCEL["gen"]

    def work():
        begin_job(None, gen)
        try:
            ensure_kokoro()
        except Exception as e:
            log("Kokoro:", e)
    threading.Thread(target=work, daemon=True).start()


def stop_kokoro():
    problem = docker_access()
    if problem:
        raise ValueError(problem)
    docker_call("POST", f"/containers/{KOKORO_CONTAINER}/stop", timeout=60)
    KOKORO.update(state="idle", progress=0, message="Stopped")
    DOCKER.update(state="idle", step="Stopped", progress=0, message=f"{KOKORO_CONTAINER} is stopped")
    return {"ok": True}


# ------------------------------------------------ voice + timing

def tts_text(script):
    """The narration as the voice should read it."""
    t = script.replace("&", " and ").replace("%", " percent").replace("#", "")
    t = re.sub(r"[\[\]{}<>*_~^|]", " ", t)
    return re.sub(r"\s+", " ", t).strip()


def words_of(s):
    return re.findall(r"[a-z0-9']+", s.lower().replace("’", "'"))


def build_timing(text, stamps, duration):
    """timing.json: every spoken word with its start and end, and every sentence with its span."""
    words = []
    for t in stamps:
        w = str(t.get("word", "")).strip()
        if not re.search(r"[A-Za-z0-9]", w):
            continue
        a, b = float(t.get("start_time", 0)), float(t.get("end_time", 0))
        words.append({"w": w, "s": round(a, 3), "e": round(max(b, a + 0.05), 3)})
    flat = [i for i, w in enumerate(words) for _ in words_of(w["w"])]
    sentences, cur = [], 0
    for sent in re.split(r"(?<=[.!?])\s+", text.strip()):
        n = len(words_of(sent))
        if not n or not flat:
            continue
        a, b = flat[min(cur, len(flat) - 1)], flat[min(cur + n - 1, len(flat) - 1)]
        sentences.append({"text": sent, "s": words[a]["s"], "e": words[b]["e"]})
        cur += n
    return {"duration": round(duration, 3), "words": words, "sentences": sentences}


def audio_length(path):
    try:
        return float(probe(str(path), "a:0", "format=duration").splitlines()[0])
    except (ValueError, IndexError):
        return 0.0


def run_voice(p, gen):
    key = (p["id"], "voice")
    token = begin_job(key, gen)
    ANIM_JOB["voice"] = p["id"]
    done = threading.Event()
    try:
        p.update(voice_progress=1, voice_error="")
        ensure_kokoro()
        check_cancel()
        slots, _ = load_slots()
        slot = slots.get(p["slot"], {})
        voices = KOKORO.get("voices") or []
        voice = slot.get("voice", "af_heart")
        if voices and voice not in voices and "+" not in voice:
            voice = "af_heart" if "af_heart" in voices else voices[0]
        text = p["script"]   # exactly what Groq wrote, cleaned when it was saved: what is written is what is spoken
        est, t0 = max(6.0, len(text.split()) * 0.18), time.time()

        def tick():   # Kokoro gives no progress, so the bar follows the time a script of this length usually takes
            while not done.wait(0.5):
                p["voice_progress"] = int(min(95, 5 + 90 * (time.time() - t0) / est))
        threading.Thread(target=tick, daemon=True).start()
        audio, stamps = kokoro_tts(text, voice, float(slot.get("speed", 1.0)))
        check_cancel()
        folder = proj_dir(p)
        need_storage()
        (folder / "voice.mp3").write_bytes(audio)
        duration = audio_length(folder / "voice.mp3") or (float(stamps[-1]["end_time"]) + 0.3 if stamps else 0)
        timing = build_timing(text, stamps, duration)
        if not timing["words"]:
            raise ValueError("Kokoro returned no word timings.")
        (folder / "timing.json").write_text(json.dumps(timing, indent=1), encoding="utf-8")
        with STATE_LOCK:
            if stopped(gen):
                return
            p.update(voice_state="done", voice_progress=100, voice_error="", duration=round(duration, 2), voice=voice)
            save_state()
        prompt = scene_prompt(p)
        (folder / "scene_prompt.txt").write_text(prompt, encoding="utf-8")
        inspo = inspo_files(p["slot"])
        notify(f"Voice ready: {p['title']}", f"{duration:.0f}s. Copy the scene prompt and attach your style picture.",
               doc=(f"scene prompt - {safe_name(p['title'], 50)}.txt", prompt),
               tg_text=f"Voice ready: {p['title']} ({duration:.0f}s)\nGive this scene prompt to Claude with your style picture "
                       f"attached, then paste scene.py on the Animator page.",
               photos=inspo)
    except Exception as e:
        with STATE_LOCK:
            if not stopped(gen):
                p.update(voice_state="failed", voice_error=str(e) or type(e).__name__)
                save_state()
    finally:
        done.set()
        ANIM_JOB["voice"] = ""
        end_job(key, token)


# ------------------------------------------------ the scene prompt

ANIM_SCENE_PROMPT = """You are a motion designer who writes Manim Community Edition code (v0.18 or newer). Make the animation for a vertical YouTube Short (1080x1920, 30 fps) that plays over a voice-over that is already recorded.

STYLE
I attached my inspiration pictures (one or more). Match their look: palette, lighting, texture, mood and the way they build shapes. Where they differ, take what they share; take the style, not the subjects. If no picture is attached, use this look: {STYLE}

THE STORY
Title: {TITLE}
Visual notes from the writer: {NOTES}

THE VOICE-OVER ({DUR} seconds), sentence by sentence with exact timings in seconds, then each word's start time:
{TIMING}

YOU GIVE ME TWO FILES (Clipper reads them; follow this exactly)

THIS PROJECT'S ID IS {ID}. Both files must carry it exactly as shown below: Clipper finds them in my Downloads folder by this id and refuses files with another project's id. Sound effects, music and fonts are not your job: Clipper adds the sounds and music afterwards and sets the fonts itself, so use any font you like and never add sounds.

1. images.json: every picture the video needs, and for each one whether its background gets removed. Clipper downloads exactly these, at the best resolution it finds, and removes the background only where you say so:
{{"clipper_project": "{ID}",
 "images": [
  {{"name": "musk", "query": "Elon Musk", "alternatives": ["Elon Musk photo", "Elon Musk portrait", "Elon Musk SpaceX"], "type": "person", "cutout": true, "orient": "portrait", "reason": "floats over the launch art"}},
  {{"name": "launchpad", "query": "Kwajalein atoll", "alternatives": ["Omelek island", "Marshall Islands atoll", "Falcon 1 launch"], "type": "place", "cutout": false, "orient": "landscape", "reason": "the island is the content, used as a background"}},
  {{"name": "nasa", "query": "NASA logo", "alternatives": ["NASA logo png", "NASA insignia", "NASA"], "type": "logo", "cutout": false, "orient": "square", "reason": "a logo used whole"}}
]}}
- name: a short id you use in scene.py. query: what to type into a web image search, kept SHORT and COMMON: the plain name of the person, product, place or thing, the way most people would search it ("Steve Jobs", "iPhone 4", "Eiffel Tower", "Nike logo"). Never pile on details like backgrounds, colours, angles, styles or settings ("Steve Jobs on a white background in black and white" finds nothing good; "Steve Jobs" finds a normal photo). Add at most one plain word when the name alone is ambiguous ("Apple logo", "Jordan river").
- alternatives: exactly 3 other short search terms for the same picture (the name plus one plain word like "photo", "portrait", "logo", a different common name for it), so Clipper can still find it when the first search fails.
- type: person, product, object, animal, vehicle, food, logo, building, place, scene, background, screenshot, document, chart, map, artwork or other.
- cutout: decide it for EVERY picture.
  true: one subject you want floating over your own art or glued to a frame edge: a person, a product, an object, an animal, a vehicle, a dish, a logo sitting on a plain box.
  false: the background is part of the content or the picture is used whole: places and landscapes, buildings in their setting, crowds and scenes, screenshots, documents and headlines, charts, maps, artworks, photos used as a full-frame background, and logos you search as transparent PNGs (already cut).
- orient: portrait, landscape, square or any. reason: a few words on your decision.
- At most {MAXIMG} pictures. Use them where a real image says more than a drawing (real people, real products, real places); draw everything else with shapes.

2. scene.py: the animation.
- The first line is exactly:  # clipper-project: {ID}
- The second line:  from clipkit import *   (it imports manim and numpy as np, and sets the frame: 4.5 wide, 8 tall, so x runs from -2.25 to 2.25 and y from -4 to 4). Refer to pictures by their images.json name; do not list them again in scene.py.
- Exactly one scene class: class Video(Short): with def construct(self):. Short adds the voice-over itself, so never call add_sound.
- Timing: self.at(seconds) waits until that moment of the voice-over. when("phrase") is the second a phrase starts being said (when("phrase", end=True): when it ends; when("phrase", after=12) finds it after 12 s). Put every beat on its word: self.at(when("exploded")) then self.play(...). End the construct with self.finish(), which holds until the voice ends.
- Pictures: m = asset("name", height=4) returns an ImageMobject sized for its real resolution (it will not blow up a small picture beyond what stays sharp) and already placed. A picture you kept whole (cutout false) is a plain rectangle: use it with cover("name") as a background, or place it as a framed card (a thin RoundedRectangle outline behind it, or a shade layer), never half off-screen by accident. Cutouts whose subject is cut off by the photo's border (a portrait cut at the chest) come back GLUED to the matching frame edge: the cut sits exactly on the bottom (or side) of the frame, never floating with a hard edge in mid-air. You may slide such a picture ALONG its edge and scale it with grow(m, 1.15), which scales from the cut edge; never move it away from its edge, never rotate it, never give it a border. A cutout with no cut sides (a whole object) can go anywhere and do anything.
  enter(m) and leave(m) are the right entrance and exit for any picture (a glued one slides in and out through its own edge). cover("name") fills the whole frame with a photo (for backgrounds) and kenburns(m, run_time) slowly pushes in on it. shade(0.5) is a full-frame black layer to darken a background.
  m.cut lists a picture's cut sides, m.home its resting centre.
- Text: txt("words", width=3.6, max_h=1.2, color=..., weight=BOLD) makes Text fitted to a width. Fonts: Clipper sets every font itself (and picks which words get its italic display face), so do not worry about them; just keep each piece of text its own txt(...) call so it can be styled on its own, and size text by width so any font fits.
  Emphasis is a decision: the stressed word appears exactly when it is said, bigger or in the accent colour, maybe with a quick pulse, beside calmer text; everything else stays calm.
- Safe area: keep all text and key subjects between y = -2.4 and y = 3.2 and x between -2.0 and 2.0 (YouTube's buttons and title cover the rest). Background art can fill the whole frame.

LAYOUT (Clipper checks every frame and sends any problem back to you to fix)
- No two pieces of text may overlap, ever, not even for a moment during an animation. Big numbers and headlines are the usual culprits: know their real size (m.width, m.height) and give each its own band of the screen. Plan every beat on bands: a top band (y 2.3 to 3.2) for small labels, a middle band for the subject, a lower band (y -1.2 to -2.4) for the caption words. Position text relative to what is already there (next_to, arrange(DOWN, buff=0.15), place_clear(m, *others)) rather than with guessed coordinates. A small running label (a series title, a counter "03 / 08") also needs its own space: never let a headline grow into it.
- Text never touches or crosses the frame edge. Size text with width= so it fits; fit_safe(m) shrinks and nudges anything back inside the safe area. Badges and shapes that carry information stay fully inside the frame too.
- A label that is the only text in a shape (a circle, a box, a badge, one side of a diagram) is centred in it: always make it with label_in(shape, "TEXT", font=..., color=...), which centres it exactly and fits it inside (for circles, inside the inscribed square). In overlapping shapes (a Venn diagram) centre each label in its own shape and keep the overlap free of text. Never shift a label sideways to dodge something; move or resize the shapes instead.
- Tags and pills: pill("TEXT", bg=..., fg=..., font=..., h=0.3) makes a box sized around centred text.
- Even spacing: elements of a group share one buff; columns line up on a common edge; nothing sits a few hundredths of a unit off a neighbour's edge.
- {LATEX}
- Keep it renderable on a CPU: few hundred mobjects at most, updaters that do little work per frame, no 3D scenes.
- Helpers from clipkit: txt, label_in, pill, fit_safe, place_clear, asset, cover, shade, enter, leave, grow, kenburns, flip_in, rise_in, zoom_in; on the scene: self.at, self.persist, self.transition, self.beat(), self.clear_beat(), self.finish.
- Constants available from clipkit: W, H, LEFT_X, RIGHT_X, TOP_Y, BOTTOM_Y, SAFE_TOP, SAFE_BOTTOM, SAFE_X, DURATION, WORDS (list of {{"w", "s", "e"}}), SENTENCES (list of {{"text", "s", "e"}}), sentence(i) -> (start, end).

DIRECTION
- The hook (the first two or three seconds) is the most important moment: something must hit the screen on the very first word, big and clear.
- Every sentence gets its own visual beat that shows what is being said: an object, a person, a number counting up, a map, a comparison, a timeline. Never just put the sentence on screen as text.
- Key words land on their exact time. Numbers count up with a ValueTracker. Contrasts get split screens or before/after.
- Motion is smooth and purposeful: ease in and out, overlapping entrances (LaggedStart), things settle instead of stopping dead.

TRANSITIONS BETWEEN BEATS
Each new sentence or idea is a new beat, and the move from one beat to the next should feel designed, never like a hard cut or a curtain pulled across the screen. Build transitions out of the content on screen:
- Grow: a shape that is already on screen (the circle behind the subject, a dot, a badge) grows smoothly until it fills the frame and becomes the next beat's background: self.transition("grow", t=..., origin=that_shape, color=next_background_colour).
- Flip: the words and shapes flip shut on their vertical axis, staggered, and the next beat's elements flip open: self.transition("flip", t=...), then flip_in(m) for the new elements.
- Zoom through: the camera seems to dive into a point (a letter, an eye, a window): self.transition("zoom", t=..., origin=point), then zoom_in(m).
- Push: the beat slides up and away while the next one rises in: self.transition("push", t=...), then rise_in(m).
- Blinds: staggered bars close and open (use it at most once): self.transition("blinds", t=..., color=...).
- Morph (by hand): the last word or shape turns into the first element of the next beat with ReplacementTransform or TransformMatchingShapes; a counter rolls on into the next year; a circle becomes the next card.
Rules: never the same transition twice in a row, at most two of any one kind in the whole video, no full-screen flashes, no plain cross-fades. A transition takes 0.4 to 0.8 seconds and ends exactly as the next beat's first word is spoken (pass t=when("that word")). self.persist(*mobs) marks the background things (paper, texture, grid, particles) that stay through every transition; a transition clears everything else, so build each beat fresh after it. Set self.accent to your accent colour at the start of construct.
- Never leave the screen still for more than about 1.5 seconds: a slow drift, a glow pulse or particles keep it alive.
- Layering: background (gradient, texture, particles), middle (pictures, shapes), front (text). Keep it tidy and readable on a phone.

A SKELETON TO START FROM (with "hero" in images.json)
# clipper-project: {ID}
from clipkit import *

class Video(Short):
    def construct(self):
        self.accent = "#E5431A"
        self.persist(Rectangle(width=W + 0.2, height=H + 0.2, fill_color="#0b0b14", fill_opacity=1, stroke_width=0).set_z_index(-10))
        title = txt("THREE ROCKETS", width=3.6, color=WHITE).move_to(UP * 2.6)
        self.at(when("three rockets"))
        self.play(FadeIn(title, scale=0.7), run_time=0.4)
        disc = Circle(radius=1.3, fill_color=self.accent, fill_opacity=1, stroke_width=0).move_to(DOWN * 0.4)
        hero = asset("hero", height=4.5)
        self.at(when("he was almost"))
        self.play(GrowFromCenter(disc), enter(hero))
        self.transition("grow", t=when("then"), origin=disc, color="#F2EEE6")
        badge = Circle(radius=0.8, fill_color=self.accent, fill_opacity=1, stroke_width=0).move_to(UP * 0.5)
        four = label_in(badge, "4", color=WHITE)
        self.play(flip_in(VGroup(badge, four)))
        self.finish()

OUTPUT
Create the two downloadable files, images.json and scene.py, and give me both. Do not paste them into the chat.
"""


ANIM_FIX_PROMPT = """The scene.py you wrote for "{TITLE}" needs fixing.

{PROBLEMS}

Fix every problem and give me the complete corrected scene.py as a downloadable file. Keep the same first line (# clipper-project: {ID}) and the same pictures (images.json) unless a picture is the cause; if you change them, send a new images.json with the same clipper_project id. Same rules as before: from clipkit import *, class Video(Short), self.at(...) and when(...) for timing, label_in for lone labels in shapes, no overlapping text, varied transitions, self.finish() at the end, no add_sound.
"""


FONT_RULES_DEFAULT = {
    "about": "The only fonts Claude may use, and when. Keys are folder names in animator/fonts; other folders are ignored. "
             "Clipper sends this with every scene prompt. Edit freely.",
    "fonts": {
        "coolvetica": {"role": "main", "use": "Bold friendly sans. The hook, headlines, key phrases, labels, badges and every number."},
        "unigeo": {"role": "detail", "use": "Clean geometric sans. Small supporting text: captions, sources, short labels."},
        "relationship_of_melodrame": {"role": "emphasis", "use": "Italic cursive serif. Only to stress one or two words the voice leans on, next to sans text. A few times per video. Never caps, numbers or labels."},
    },
    "default": "coolvetica",
}


def font_rules():
    """The rulebook in animator/fonts/fonts_rules.json (written with defaults the first time)."""
    path = ANIM_DIR / "fonts" / "fonts_rules.json"
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        if (ANIM_DIR / "fonts").is_dir() and not path.exists():
            try:
                path.write_text(json.dumps(FONT_RULES_DEFAULT, indent=2, ensure_ascii=False), encoding="utf-8")
            except OSError:
                pass
        return FONT_RULES_DEFAULT


_FONTSCAN = {}


def font_family(f):
    key = (str(f), f.stat().st_mtime)
    if key not in _FONTSCAN:
        try:
            r = subprocess.run(["fc-scan", "--format", "%{family[0]}|%{style[0]}", str(f)], capture_output=True, timeout=20)
            fam, _, style = r.stdout.decode(errors="replace").strip().partition("|")
        except (OSError, subprocess.TimeoutExpired):
            fam, style = "", ""
        _FONTSCAN[key] = (fam or f.stem, style)
    return _FONTSCAN[key]


FONT_DECOR = re.compile(r"outline|inline|lines?\b|stencil|shadow|hairline|3d|stripe|contour|double|rough|grunge",
                        re.I)
FONT_TEST = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789.,:;!?'\"-()&%$@#/+="
_STAMPED = {}


def font_stamped(path):
    """Characters a trial font draws as its watermark logo (far wider than any letter), e.g. the digits of a Zetafonts trial."""
    try:
        key = (path, Path(path).stat().st_mtime)
    except OSError:
        return ""
    if key not in _STAMPED:
        bad = ""
        try:
            from PIL import ImageFont
            ft = ImageFont.truetype(path, 100)
            wide = {}
            for ch in FONT_TEST:
                x0, y0, x1, y1 = ft.getbbox(ch)
                wide[ch] = x1 - x0
            letters = sorted(wide[ch] for ch in "ABCDEFGHIJKLMNOPQRSTUVWXYZ" if wide[ch] > 0)
            ref = letters[len(letters) // 2] if letters else 60
            bad = "".join(ch for ch, w in wide.items() if w > max(2.4 * ref, 150))
        except Exception:
            bad = ""
        _STAMPED[key] = bad
    return _STAMPED[key]


def blocked_label(s):
    parts = []
    if any(ch.isdigit() for ch in s):
        parts.append("digits 0-9")
    if any(ch.isupper() for ch in s):
        parts.append("capitals" if sum(ch.isupper() for ch in s) > 20 else " ".join(ch for ch in s if ch.isupper()))
    if any(ch.islower() for ch in s):
        parts.append("lowercase" if sum(ch.islower() for ch in s) > 20 else " ".join(ch for ch in s if ch.islower()))
    rest = " ".join(ch for ch in s if not ch.isalnum())
    if rest:
        parts.append(rest)
    return ", ".join(parts)


def font_book():
    """Every font in animator/fonts, by folder: [{folder, family, styles, files, role, use}], default family."""
    folder = ANIM_DIR / "fonts"
    rules = font_rules()
    rmap = {k.lower(): v for k, v in (rules.get("fonts") or {}).items()}
    groups = {}
    if folder.is_dir():
        for f in sorted(folder.rglob("*")):
            if f.suffix.lower() in (".ttf", ".otf") and f.is_file():
                rel = f.relative_to(folder).parts
                key = rel[0] if len(rel) > 1 else f.stem
                if rmap and key.lower() not in rmap:
                    continue                      # only the folders the rulebook names
                fam, style = font_family(f)
                if FONT_DECOR.search(f.stem) or FONT_DECOR.search(style):
                    continue                      # outline / lines / stencil styles: never the plain text face
                g = groups.setdefault(key, {"folder": key, "family": fam, "styles": [], "files": []})
                g["files"].append(str(f))
                if style and style not in g["styles"]:
                    g["styles"].append(style)
    book = []
    order = [k.lower() for k in (rules.get("fonts") or {})]
    for key, g in sorted(groups.items(), key=lambda kv: order.index(kv[0].lower()) if kv[0].lower() in order else 99):
        r = rmap.get(key.lower(), {})
        blocked = "".join(sorted(set("".join(font_stamped(f) for f in g["files"]))))
        book.append({**g, "role": r.get("role", ""), "use": r.get("use", ""), "blocked": blocked})
    default = next((g["family"] for g in book if g["folder"].lower() == str(rules.get("default", "")).lower()),
                   book[0]["family"] if book else "DejaVu Sans")
    return book, default


def anim_fonts():
    """(families for the prompt, font files for clipkit to register): only the fonts in <animator>/fonts."""
    book, _ = font_book()
    return [g["family"] for g in book], [f for g in book for f in g["files"]]


def fonts_for_prompt():
    book, default = font_book()
    if not book:
        return "(no fonts in animator/fonts: use DejaVu Sans)"
    rows = [(f'- FONT["{g["role"]}"] = "{g["family"]}"' if g["role"] else f'- "{g["family"]}"') + (f': {g["use"]}' if g["use"] else "")
            + (f' Weights: {", ".join(g["styles"])}.' if len(g["styles"]) > 1 else "")
            + (f' It CANNOT draw {blocked_label(g["blocked"])} (it is a trial font): never put those in it.' if g["blocked"] else "")
            for g in book]
    return "\n".join(rows) + f'\nThe default for anything else: "{default}".'


def font_sheet_png():
    """A specimen of every font in the folder, so Claude can see them (sent with the prompt)."""
    import io
    from PIL import Image, ImageDraw, ImageFont
    book, _ = font_book()
    W_, rowh = 1400, 170
    img = Image.new("RGB", (W_, 40 + rowh * max(1, len(book))), "white")
    d = ImageDraw.Draw(img)
    try:
        lab = ImageFont.truetype("DejaVuSans.ttf", 22)
    except OSError:
        lab = ImageFont.load_default()
    for i, g in enumerate(book):
        y = 20 + i * rowh
        d.text((30, y), (f'FONT["{g["role"]}"]  ·  ' if g["role"] else "") + g["family"]
               + (f'  ·  cannot draw {blocked_label(g["blocked"])}' if g.get("blocked") else ""), fill="#B8251B", font=lab)
        f = next((x for x in g["files"] if "regular" in x.lower()), g["files"][0])
        sample = ("the billion dollar bet" if g["role"] == "emphasis" else "THE BILLION DOLLAR BET 2001" if g["role"] == "main"
                  else "The billion dollar bet, 2001")
        sample = "".join(ch for ch in sample if ch not in g.get("blocked", "")).strip(" ,")
        size = 90
        while size > 20:
            try:
                ft = ImageFont.truetype(f, size)
            except OSError:
                ft = lab
                break
            if d.textlength(sample, font=ft) <= W_ - 60:
                break
            size -= 4
        d.text((30, y + 36), sample, fill="black", font=ft)
        d.line((30, y + rowh - 8, W_ - 30, y + rowh - 8), fill="#dddddd", width=2)
    buf = io.BytesIO()
    img.save(buf, "PNG")
    return buf.getvalue()


def compact_timing(timing):
    lines = []
    words = timing.get("words", [])
    wi = 0
    for s in timing.get("sentences", []):
        lines.append(f"[{s['s']:.2f}-{s['e']:.2f}] {s['text']}")
        row = []
        while wi < len(words) and words[wi]["s"] <= s["e"] + 1e-3:
            row.append(f"{words[wi]['s']:.2f} {words[wi]['w']}")
            wi += 1
        if row:
            lines.append("   " + " | ".join(row))
    if wi < len(words):
        lines.append("   " + " | ".join(f"{w['s']:.2f} {w['w']}" for w in words[wi:]))
    return "\n".join(lines)


def scene_prompt(p):
    timing = json.loads((proj_dir(p) / "timing.json").read_text(encoding="utf-8"))
    try:
        slot = load_slots()[0].get(p["slot"], {})
    except ValueError:
        slot = {}
    fams, _ = anim_fonts()
    latex = ("LaTeX is installed, but prefer Text; use MathTex only for real formulas." if shutil.which("latex")
             else "LaTeX is NOT installed: never use Tex or MathTex. Use Text.")
    return (ANIM_SCENE_PROMPT.replace("{STYLE}", slot.get("style", "dark, cinematic, one bold accent colour, clean geometric shapes"))
            .replace("{TITLE}", p["title"]).replace("{NOTES}", p.get("visual_notes") or "-")
            .replace("{DUR}", f"{timing.get('duration', 0):.1f}").replace("{TIMING}", compact_timing(timing))
            .replace("{MAXIMG}", str(ANIM_MAX_IMAGES)).replace("{FONTS}", "").replace("{SFX}", "")
            .replace("{LATEX}", latex).replace("{ID}", p["id"]).replace("{{", "{").replace("}}", "}"))


def layout_problems(p):
    try:
        rows = json.loads((proj_dir(p) / "layout.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    out = []
    for r in rows:
        what = f"'{r['a']}'" + (f" and '{r['b']}'" if r.get("b") and r["kind"] == "texts overlap" else "")
        if r["kind"].startswith("trial font"):
            out.append(f"{r['a']}: {r['kind']}")
            continue
        if r["kind"].startswith("font not"):
            out.append(f"font '{r['a']}': {r['kind']}")
            continue
        if r["kind"].startswith("off-centre") and r.get("b"):
            what += f" (in a {r['b']})"
        out.append(f"at {r['t']:.1f}s: {what}: {r['kind']}")
    return out


def fix_prompt(p):
    parts = []
    if p.get("render_state") == "failed":
        g = p.get("gfix") or {}
        try:
            tail = g.get("first_log") or (proj_dir(p) / "render.log").read_text(encoding="utf-8", errors="replace")[-3500:]
        except OSError:
            tail = p.get("render_error", "")
        parts.append("It failed to render with Manim. The end of the error output:\n\n" + (tail.strip() or "(no output)"))
        if g.get("result") == "gave_up" and g.get("last_explanation"):
            parts.append(f"An automatic fix was tried first and did not work ({g['last_explanation']}).")
    lay = layout_problems(p)
    if lay:
        parts.append("Clipper's layout check found these problems in the frames (# stands for any digit):\n"
                     + "\n".join(f"- {x}" for x in lay))
    if not parts:
        parts.append("Watch it again for overlapping text, labels that are not centred in their shapes and abrupt transitions.")
    return (ANIM_FIX_PROMPT.replace("{TITLE}", p["title"]).replace("{PROBLEMS}", "\n\n".join(parts))
            .replace("{ID}", p["id"]))


def inspo_dir(slot):
    """A channel's style pictures: <animator>/inspo/<slot>/01.jpg, 02.jpg ..."""
    return ANIM_DIR / "inspo" / safe_name(slot, 40)


def inspo_files(slot):
    folder = inspo_dir(slot)
    legacy = ANIM_DIR / "inspo" / f"{safe_name(slot, 40)}.jpg"   # the single picture of the first version
    if legacy.is_file():
        try:
            folder.mkdir(parents=True, exist_ok=True)
            legacy.rename(folder / "01.jpg" if not (folder / "01.jpg").exists() else folder / f"{int(time.time())}.jpg")
        except OSError:
            pass
    return sorted(f for f in folder.glob("*.jpg") if f.is_file()) if folder.is_dir() else []


def inspo_file(slot, name):
    name = Path(str(name)).name
    path = inspo_dir(slot) / name
    if not re.fullmatch(r"[\w-]+\.jpg", name) or not path.is_file():
        raise ValueError("Picture not found.")
    return path


def save_inspo(slot, stream, length, mode="add", name=""):
    """Add a style picture to a channel, or replace one (mode 'replace' with its name). Saved as JPEG, max 1600 px."""
    if not 0 < length <= 25 * 1024 * 1024:
        raise ValueError("Drop a picture of up to 25 MB.")
    slots, _ = load_slots()
    if slot not in slots:
        raise ValueError("Unknown slot.")
    from PIL import Image
    data = stream.read(length)
    try:
        im = Image.open(io_bytes(data)).convert("RGB")
    except Exception:
        raise ValueError("That is not a picture Clipper can read.")
    im.thumbnail((1600, 1600))
    need_storage()
    files = inspo_files(slot)
    if mode == "replace" and name:
        path = inspo_file(slot, name)
    else:
        if len(files) >= 12:
            raise ValueError("A channel holds up to 12 style pictures. Replace or remove one.")
        nums = [int(m.group()) for f in files if (m := re.match(r"\d+", f.stem))]
        path = inspo_dir(slot) / f"{(max(nums) + 1) if nums else 1:02d}.jpg"
    path.parent.mkdir(parents=True, exist_ok=True)
    im.save(path, "JPEG", quality=90)
    return {"ok": True, "name": path.name}


def delete_inspo(body):
    inspo_file(str(body.get("slot", "")), body.get("name", "")).unlink()
    return {"ok": True}


def io_bytes(data):
    import io
    return io.BytesIO(data)


# ------------------------------------------------ images.json and scene.py in

IMAGE_TYPES = ("person", "product", "object", "animal", "vehicle", "food", "logo", "building", "place", "scene",
               "background", "screenshot", "document", "chart", "map", "artwork", "other")


def strip_fences(text):
    return re.sub(r"^\s*```[\w-]*\s*\n|\n?```\s*$", "", str(text).strip())


def parse_images(text):
    """images.json from Claude -> the pictures to download, each with its background decision."""
    try:
        data = json.loads(strip_fences(text))
    except ValueError as e:
        raise ValueError(f"images.json is not valid JSON: {e}")
    items = data.get("images") if isinstance(data, dict) else data
    if not isinstance(items, list):
        raise ValueError('Expected {"images": [{"name": ..., "query": ..., "cutout": true}]}')
    out, names = [], set()
    for n, im in enumerate(items, 1):
        if not isinstance(im, dict) or not im.get("name") or not im.get("query"):
            raise ValueError(f"Picture {n} needs a name and a query.")
        name = re.sub(r"[^\w-]", "_", str(im["name"]))[:40]
        if name in names:
            raise ValueError(f"Two pictures are called {name}.")
        names.add(name)
        cut = im.get("cutout", im.get("remove_background", True))
        cut = cut if isinstance(cut, bool) else str(cut).strip().lower() in ("true", "yes", "1")
        typ = str(im.get("type", "other")).lower()
        orient = str(im.get("orient", "any")).lower()
        alts = im.get("alternatives", im.get("alts", im.get("alt_queries", [])))
        alts = [str(a)[:150] for a in (alts if isinstance(alts, list) else [alts]) if str(a).strip()][:5]
        out.append({"name": name, "query": str(im["query"])[:150], "alts": alts, "cutout": cut,
                    "type": typ if typ in IMAGE_TYPES else "other",
                    "orient": orient if orient in ("portrait", "landscape", "square") else "any",
                    "reason": str(im.get("reason", ""))[:160]})
    if len(out) > ANIM_MAX_IMAGES + 4:
        raise ValueError(f"Too many pictures ({len(out)}); keep it to {ANIM_MAX_IMAGES}.")
    return out


def parse_scene(code):
    """(clean code, legacy IMAGES or None). IMAGES (old style) is read with ast.literal_eval, never executed."""
    code = strip_fences(code) + "\n"
    if len(code) > 400_000:
        raise ValueError("That file is too big to be a scene.")
    try:
        tree = ast.parse(code)
    except SyntaxError as e:
        raise ValueError(f"scene.py has a syntax error on line {e.lineno}: {e.msg}")
    if not any(isinstance(n, ast.ClassDef) and n.name == "Video" for n in tree.body):
        raise ValueError("scene.py needs a class named Video (class Video(Short):).")
    if not re.search(r"^\s*from clipkit import \*", code, re.M):
        raise ValueError("scene.py must start with: from clipkit import *")
    legacy = None
    for node in tree.body:
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "IMAGES" for t in node.targets):
            try:
                legacy = ast.literal_eval(node.value)
            except ValueError:
                legacy = None
    if legacy:
        legacy = [{**i, "cutout": i.get("cutout", str(i.get("kind", "cutout")) in ("cutout", "logo"))}
                  for i in legacy if isinstance(i, dict)]
    return code, legacy


def images_ready(p):
    return p["images_state"] == "done" or (not p.get("images") and p["images_state"] in ("", "done"))


def queue_render_if_ready(p):
    """Call with STATE_LOCK held: both scene.py and the pictures are in, so render."""
    if p.get("sfx_state") == "working" or (p.get("music") or {}).get("state") in ("queued", "working"):
        return       # the sounds or the music are still being picked: render once they are
    if ((p.get("director") or {}).get("fonts") or {}).get("state") in ("queued", "working"):
        return       # Groq is choosing the cursive words: render once it has
    if p.get("hold_render") and p["render_state"] == "done":
        return       # you are swapping pictures in the viewer: it renders when you press Re-render
    if p["render_state"] == "done" and (proj_dir(p) / "video.mp4").is_file() and p.get("mix_state") != "working" \
            and (p.get("sfx") or p.get("music")) and p.get("sfx_mixed") != mix_signature(p):
        p.update(mix_state="working", mix_error="")      # new sounds for a video that is already rendered: just re-mix
        threading.Thread(target=run_mix, args=(p,), daemon=True).start()
        return
    if (proj_dir(p) / "scene.py").is_file() and images_ready(p) and p["render_state"] not in ("queued", "working"):
        p.update(render_state="queued", render_progress=0, render_error="")


def set_images(p, images):
    """Call with STATE_LOCK held. Pictures already downloaded with the same query are kept (and re-cut only if the
    background decision changed)."""
    old = {i["name"]: i for i in p.get("images", [])}
    out = []
    for im in images:
        o = old.get(im["name"])
        if o and o.get("query") == im["query"] and o.get("raw") and Path(proj_dir(p) / o["raw"]).is_file():
            keep = dict(o, **{k: im[k] for k in ("type", "orient", "reason", "alts")})
            if o.get("cutout") != im["cutout"] or o.get("state") != "done":
                keep.update(cutout=im["cutout"], state="downloaded", error="", progress=0)
            out.append(keep)
        else:
            out.append({**im, "state": "queued", "error": "", "progress": 0, "message": ""})
    p["images"] = out
    p.update(images_state="queued" if out else "done", images_progress=0, images_error="")
    if p["render_state"] in ("done", "failed", ""):
        p["render_state"] = ""


PROJECT_MARK = re.compile(r"clipper-project:\s*([0-9a-f]{6,32})")


def file_project(text, is_json):
    """The project id Claude wrote into a scene.py (first lines) or an images.json ("clipper_project")."""
    if is_json:
        try:
            d = json.loads(strip_fences(text))
            return str(d.get("clipper_project", "")) if isinstance(d, dict) else ""
        except ValueError:
            return ""
    m = PROJECT_MARK.search(str(text)[:3000])
    return m.group(1) if m else ""


def check_owner(pid, text, is_json):
    owner = file_project(text, is_json)
    if owner and owner != pid:
        with STATE_LOCK:
            other = next((x["title"] for x in anim_data()["projects"] if x["id"] == owner), "another project")
        raise ValueError(f"This file belongs to \"{other}\" (id {owner}), not to this project.")


def parse_font_plan(text):
    """images.json "fonts": {"use": [...], "emphasis": [...]}: the fonts Claude says it uses, checked against the folder."""
    try:
        d = json.loads(strip_fences(text))
    except ValueError:
        return None
    f = d.get("fonts") if isinstance(d, dict) else None
    if not isinstance(f, dict):
        return None
    use = [str(x)[:60] for x in (f.get("use") or []) if str(x).strip()][:8]
    emph = [str(x)[:40] for x in (f.get("emphasis") or []) if str(x).strip()][:30]
    fams = {x.lower(): x for x in anim_fonts()[0]}
    unknown = [x for x in use if x.lower() not in fams]
    if unknown and fams:
        raise ValueError(f"images.json uses fonts that are not in the fonts folder: {', '.join(unknown)}. "
                         f"Allowed: {', '.join(fams.values())}.")
    return {"use": [fams.get(x.lower(), x) for x in use], "emphasis": emph}


def save_images(body):
    check_owner(str(body.get("id", "")), body.get("json", ""), True)
    font_plan = parse_font_plan(body.get("json", ""))
    images = parse_images(body.get("json", ""))
    with STATE_LOCK:
        p = anim_find(str(body.get("id", "")))
        if p["images_state"] == "working":
            raise ValueError("The pictures are being downloaded right now. Stop it first to change the list.")
        if p["render_state"] == "working":
            raise ValueError("It is rendering right now. Stop it first.")
        need_storage()
        saved = {"clipper_project": p["id"], "images": images}
        if font_plan:
            saved["fonts"] = font_plan
            p["fonts"] = font_plan
        (proj_dir(p) / "images.json").write_text(json.dumps(saved, indent=1, ensure_ascii=False), encoding="utf-8")
        set_images(p, images)
        queue_render_if_ready(p)
        save_state()
    anim_wake()
    return {"images": len(images), "cutouts": sum(i["cutout"] for i in images)}


def save_scene(body):
    check_owner(str(body.get("id", "")), body.get("code", ""), False)
    code, legacy = parse_scene(body.get("code", ""))
    with STATE_LOCK:
        p = anim_find(str(body.get("id", "")))
        if p["voice_state"] != "done":
            raise ValueError("Wait for the voice first: the scene is timed to it.")
        if p["render_state"] == "working":
            raise ValueError("It is rendering right now. Stop it first.")
        folder = proj_dir(p)
        need_storage()
        old = folder / "scene.py"
        if old.is_file():
            shutil.copy2(old, folder / "scene.prev.py")
        old.write_text(code, encoding="utf-8")
        for f in folder.glob("scene.before-fix*.py"):
            f.unlink(missing_ok=True)
        (folder / "scene.claude.py").unlink(missing_ok=True)
        (folder / "scene.groq.py").unlink(missing_ok=True)
        p.update(gfix=None, gfix_rounds=0)       # a new scene from Claude: Groq may fix it again from scratch
        start_director_fonts(p)                   # Groq picks the cursive words before it renders
        note = ""
        if legacy and not p.get("images") and not (folder / "images.json").is_file():
            set_images(p, parse_images(json.dumps({"images": legacy})))
            note = f" It had an IMAGES list, used as images.json ({len(legacy)} pictures)."
        p["scene_saved"] = time.time()
        if p["render_state"] in ("done", "failed"):
            p["render_state"] = ""
        queue_render_if_ready(p)
        save_state()
        if "add_sound" in code:
            note += " (scene.py calls add_sound: remove it, the voice is added for you)"
        waiting = "" if images_ready(p) else " It renders when the pictures are ready."
    anim_wake()
    return {"note": note + waiting, "render": p["render_state"] == "queued"}


# ------------------------------------------------ pictures: search, download, cut out
# Two passes over a project's pictures: first every picture is searched and downloaded (the Image search node shows
# each one arriving), then the ones marked cutout go through rem.it (the Cutout node shows the background being cut).

HEADERS_IMG = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 Chrome/124 Safari/537.36"}
IMAGE_MIN_SIDE = {"cutout": 800, "logo": 300, "plain": 1080}


SEARCH_TRIES = 5                     # searches per term before moving to the next term
SEARCH_WAITS = (0, 3, 6, 12, 20)     # seconds before each try: DuckDuckGo rate-limits bursts of searches
SEARCH_GAP = [0.0]                   # time of the last search, so searches are spaced out


def search_once(query, typ, cutout, orient, strict):
    """One DuckDuckGo images search (ddgs). strict: with the size / transparency / shape filters, else without
    (later tries drop them, since a filter is often why a search comes back empty). Largest, best-shaped first."""
    from ddgs import DDGS
    kw = {"max_results": 60}
    if strict:
        if typ == "logo":
            kw["type_image"] = "transparent"
        else:
            kw["size"] = "Large" if cutout else "Wallpaper"
        layout = {"portrait": "Tall", "landscape": "Wide", "square": "Square"}.get(orient)
        if layout:
            kw["layout"] = layout
    wait = 2.0 - (time.time() - SEARCH_GAP[0])
    if wait > 0:
        time.sleep(wait)
    SEARCH_GAP[0] = time.time()
    results = DDGS().images(query, **kw) or []

    def score(r):
        try:
            w, h = int(r.get("width") or 0), int(r.get("height") or 0)
        except ValueError:
            w = h = 0
        shape = 0.6 if (orient == "portrait" and w > h) or (orient == "landscape" and h > w) else 1.0
        return min(w, h) * shape
    return sorted(results, key=score, reverse=True)


def fetch_image(url, on_progress=None):
    req = urllib.request.Request(url, headers=HEADERS_IMG)
    with urllib.request.urlopen(req, timeout=15) as r:
        ctype = r.headers.get("Content-Type", "").split(";")[0].strip()
        if ctype and not ctype.startswith("image/"):
            raise ValueError(f"not an image ({ctype})")
        total = int(r.headers.get("Content-Length") or 0)
        chunks, got = [], 0
        while True:
            check_cancel()
            chunk = r.read(65536)
            if not chunk:
                break
            chunks.append(chunk)
            got += len(chunk)
            if got > 30 * 1024 * 1024:
                raise ValueError("too big")
            if on_progress and total:
                on_progress(got / total)
    return b"".join(chunks)


def remit_cutout(data, name):
    """RGBA PNG bytes of the subject, from the rem.it server (REMIT_URL) or, if it is not running, rembg directly."""
    try:
        with urllib.request.urlopen(REMIT_URL + "/healthz", timeout=4) as r:
            up = r.read().strip() == b"ok"
    except (OSError, urllib.error.URLError):
        up = False
    if up:
        REMIT.update(state="up", message=f"rem.it at {REMIT_URL}")
        boundary = secrets.token_hex(12)
        body = (f'--{boundary}\r\nContent-Disposition: form-data; name="model"\r\n\r\nisnet-general-use\r\n'
                f'--{boundary}\r\nContent-Disposition: form-data; name="file"; filename="{name}.png"\r\n'
                f'Content-Type: application/octet-stream\r\n\r\n').encode() + data + f"\r\n--{boundary}--\r\n".encode()
        req = urllib.request.Request(REMIT_URL + "/api/upload", body,
                                     {"Content-Type": f"multipart/form-data; boundary={boundary}"})
        with urllib.request.urlopen(req, timeout=120) as r:
            jid = json.loads(r.read())["id"]
        t0 = time.time()
        while True:
            check_cancel()
            with urllib.request.urlopen(REMIT_URL + "/api/jobs", timeout=20) as r:
                job = next((j for j in json.loads(r.read()).get("jobs", []) if j["id"] == jid), None)
            if job is None:
                raise ValueError("rem.it lost the job")
            if job["status"] == "done":
                break
            if job["status"] == "error":
                raise ValueError("rem.it: " + (job.get("error") or "failed"))
            if time.time() - t0 > 600:
                raise ValueError("rem.it took more than 10 minutes")
            time.sleep(1)
        with urllib.request.urlopen(f"{REMIT_URL}/api/jobs/{jid}/cutout?dl=1&cut=25&shrink=1&soft=1", timeout=180) as r:
            png = r.read()
        try:
            urllib.request.urlopen(urllib.request.Request(f"{REMIT_URL}/api/jobs/{jid}", method="DELETE"), timeout=10).read()
        except (OSError, urllib.error.URLError):
            pass
        return png
    if importlib.util.find_spec("rembg") is None:
        REMIT.update(state="down", message=f"rem.it is not running at {REMIT_URL} and rembg is not installed")
        raise ValueError(f"Background removal needs rem.it running ({REMIT_URL}: python3 remit.py) or pip install rembg")
    REMIT.update(state="local", message="rem.it is not running, so rembg is used inside Clipper")
    from rembg import new_session, remove
    if "rembg" not in _VISION:
        _VISION["rembg"] = new_session("isnet-general-use", providers=["CPUExecutionProvider"])
    return remove(data, session=_VISION["rembg"])


def cut_sides(alpha, bbox):
    """Which sides of the picture the subject is cut off by: its outline touches that border along a real stretch."""
    W, H = alpha.size
    x0, y0, x1, y1 = bbox
    out = []
    px = alpha.load()

    def coverage(points):
        pts = list(points)
        return sum(1 for x, y in pts if px[x, y] > 128) / max(len(pts), 1)
    if y1 >= H - 2 and coverage((x, H - 1) for x in range(x0, x1)) > 0.12:
        out.append("bottom")
    if y0 <= 1 and coverage((x, 0) for x in range(x0, x1)) > 0.12:
        out.append("top")
    if x0 <= 1 and coverage((0, y) for y in range(y0, y1)) > 0.12:
        out.append("left")
    if x1 >= W - 2 and coverage((W - 1, y) for y in range(y0, y1)) > 0.12:
        out.append("right")
    return out


def save_thumb(img, path, side=260):
    t = img.copy()
    t.thumbnail((side, side))
    if path.suffix == ".jpg":
        t.convert("RGB").save(path, "JPEG", quality=82)
    else:
        t.save(path, "PNG", compress_level=3)


def download_image(p, im, report):
    """Try every search term in turn (the query, then Claude's alternatives), each up to SEARCH_TRIES times with
    growing waits, the first two tries with filters and the rest without. Downloads candidates until one is big
    enough, else keeps the biggest found anywhere. Saves the original and a small preview with its real resolution."""
    from PIL import Image
    folder = proj_dir(p) / "images"
    for sub in ("raw", "cut", "thumb"):
        (folder / sub).mkdir(parents=True, exist_ok=True)
    need = IMAGE_MIN_SIDE["logo" if im["type"] == "logo" else "cutout" if im["cutout"] else "plain"]
    terms = [im["query"]] + [a for a in im.get("alts", []) if a and a != im["query"]]
    best, seen, why = None, set(im.get("rejected") or []), []      # pictures you rejected never come back
    for ti, term in enumerate(terms):
        for attempt in range(1, SEARCH_TRIES + 1):
            check_cancel()
            tag = f"q{ti + 1}/{len(terms)} try {attempt}"
            pause = SEARCH_WAITS[attempt - 1]
            if pause:
                report(int((ti + attempt / SEARCH_TRIES) / len(terms) * 80), f"{tag}: waiting {pause}s")
                for _ in range(pause * 2):
                    check_cancel()
                    time.sleep(0.5)
            report(int((ti + attempt / SEARCH_TRIES) / len(terms) * 80), f"{tag}: searching")
            try:
                results = search_once(term, im["type"], im["cutout"], im["orient"], strict=attempt <= 2)
            except Exception as e:
                why.append(f"{term!r} try {attempt}: {type(e).__name__} {str(e)[:80]}")
                log("image search:", e)
                continue
            fresh = [r for r in results if r.get("image") and r["image"] not in seen][:8]
            if not fresh:
                why.append(f"{term!r} try {attempt}: no {'new ' if results else ''}results")
                continue
            for k, r in enumerate(fresh, 1):
                check_cancel()
                url = r["image"]
                seen.add(url)
                report(int((ti + attempt / SEARCH_TRIES) / len(terms) * 80) + 2, f"{tag}: dl {k}")
                try:
                    data = fetch_image(url)
                    img = Image.open(io_bytes(data))
                    img.load()
                except Exception:
                    continue
                side = min(img.size)
                if best is None or side > best[2]:
                    best = (data, img, side, url)
                if side >= need:
                    break
            if best and best[2] >= need:
                break
            why.append(f"{term!r} try {attempt}: " + ("only small pictures" if best else "none of the results would download"))
        if best and best[2] >= need:
            break
    if best is None:
        im["why"] = why[-6:]
        raise ValueError(f"nothing downloadable after {len(terms)} terms x {SEARCH_TRIES} tries ({why[-1] if why else 'no results'})")
    data, img, side, url = best
    ext = {"JPEG": ".jpg", "PNG": ".png", "WEBP": ".webp", "GIF": ".gif"}.get(img.format, ".img")
    raw = f"images/raw/{im['name']}{ext}"
    (proj_dir(p) / raw).write_bytes(data)
    alpha = img.mode in ("RGBA", "LA") or (img.mode == "P" and "transparency" in img.info)
    thumb = f"images/thumb/{im['name']}.{'png' if alpha else 'jpg'}"
    save_thumb(img.convert("RGBA") if alpha else img, proj_dir(p) / thumb)
    im.update(raw=raw, url=url, src_w=img.width, src_h=img.height, thumb=thumb, low=side < need, why=[])


def finish_plain(p, im):
    """A picture used whole (no background removal). A PNG that is already transparent keeps its transparency."""
    from PIL import Image
    img = Image.open(proj_dir(p) / im["raw"])
    img.load()
    folder = proj_dir(p) / "images"
    has_alpha = img.mode in ("RGBA", "LA") or (img.mode == "P" and "transparency" in img.info)
    if has_alpha and img.convert("RGBA").getchannel("A").getextrema()[0] < 250:
        rgba = img.convert("RGBA")
        bbox = rgba.getchannel("A").point(lambda v: 255 if v > 40 else 0).getbbox() or (0, 0, rgba.width, rgba.height)
        out_img, out = rgba.crop(bbox), folder / "cut" / f"{im['name']}.png"
        out_img.save(out, "PNG", compress_level=3)
    else:
        out_img = img.convert("RGB")
        if max(out_img.size) > 2600:
            out_img.thumbnail((2600, 2600), Image.LANCZOS)
        out = folder / "cut" / f"{im['name']}.jpg"
        out_img.save(out, "JPEG", quality=92)
    im.update(file=str(out), w=out_img.width, h=out_img.height, cut=[], kind="plain", cthumb=im.get("thumb", ""))


def cut_image(p, im):
    """Remove the background (rem.it), crop to the subject and measure which sides the photo cut it off at."""
    from PIL import Image
    data = (proj_dir(p) / im["raw"]).read_bytes()
    img = Image.open(io_bytes(data))
    img.load()
    rgba = img.convert("RGBA")
    if not rgba.getchannel("A").getextrema()[0] < 200:   # an already transparent PNG needs no cutting
        buf = io_bytes(b"")
        img.convert("RGB").save(buf, "PNG", compress_level=1)
        rgba = Image.open(io_bytes(remit_cutout(buf.getvalue(), im["name"]))).convert("RGBA")
    alpha = rgba.getchannel("A")
    bbox = alpha.point(lambda v: 255 if v > 40 else 0).getbbox()
    if not bbox:
        raise ValueError("the background removal left nothing")
    sides = cut_sides(alpha, bbox)
    crop = (max(0, bbox[0] - 2), max(0, bbox[1] - 2), min(rgba.width, bbox[2] + 2), min(rgba.height, bbox[3] + 2))
    sub = rgba.crop(crop)
    folder = proj_dir(p) / "images"
    out = folder / "cut" / f"{im['name']}.png"
    sub.save(out, "PNG", compress_level=3)
    save_thumb(sub, folder / "thumb" / f"{im['name']}-cut.png")
    im.update(file=str(out), w=sub.width, h=sub.height, cut=sides, kind="cutout",
              cthumb=f"images/thumb/{im['name']}-cut.png")


def write_assets(p):
    assets = {i["name"]: {"file": i["file"], "kind": i.get("kind", "plain"), "w": i["w"], "h": i["h"], "cut": i.get("cut", []),
                          "src_w": i.get("src_w", 0), "src_h": i.get("src_h", 0), "query": i["query"], "type": i.get("type", "")}
              for i in p.get("images", []) if i.get("state") == "done" and i.get("file")}
    (proj_dir(p) / "assets.json").write_text(json.dumps(assets, indent=1), encoding="utf-8")


def run_images(p, gen):
    key = (p["id"], "images")
    token = begin_job(key, gen)
    ANIM_JOB["images"] = p["id"]
    imgs = p["images"]
    n = max(len(imgs), 1)

    def saved():
        with STATE_LOCK:
            save_state()
    try:
        need_storage()
        if any(i["state"] == "queued" for i in imgs):
            if importlib.util.find_spec("ddgs") is None:
                raise ValueError("pip install ddgs  (the image search)")
        if importlib.util.find_spec("PIL") is None:
            raise ValueError("pip install pillow")
        for k, im in enumerate(imgs):   # pass 1: search and download
            if im["state"] != "queued":
                continue
            check_cancel()
            im.update(state="downloading", error="", progress=0, message="searching")

            def report(pct, msg, im=im, k=k):
                im.update(progress=pct, message=msg)
                p["images_progress"] = int((k + pct / 100) / n * 50)
            try:
                download_image(p, im, report)
                im.update(state="downloaded", progress=100, message="")
            except Cancelled:
                raise
            except Exception as e:
                im.update(state="failed", error=(str(e) or type(e).__name__)[:200], progress=0, message="")
            saved()
        for k, im in enumerate(imgs):   # pass 2: background removal, or kept whole
            if im["state"] != "downloaded":
                continue
            check_cancel()
            p["images_progress"] = 50 + int(k / n * 50)
            try:
                if im["cutout"]:
                    im.update(state="cutting", message="removing the background")
                    saved()
                    cut_image(p, im)
                else:
                    finish_plain(p, im)
                im.update(state="done", message="", progress=100)
            except Cancelled:
                raise
            except Exception as e:
                im.update(state="failed", error=(str(e) or type(e).__name__)[:200], message="")
            saved()
        write_assets(p)
        failed = [i["name"] for i in imgs if i["state"] == "failed"]
        with STATE_LOCK:
            if stopped(gen):
                return
            p.update(images_state="done", images_progress=100,
                     images_error=("Missing (drawn as grey placeholders): " + ", ".join(failed)) if failed else "")
            queue_render_if_ready(p)
            save_state()
        anim_wake()
    except Exception as e:
        with STATE_LOCK:
            if not stopped(gen):
                for i in imgs:
                    if i["state"] in ("downloading", "cutting"):
                        i["state"] = "queued" if i["state"] == "downloading" else "downloaded"
                p.update(images_state="failed", images_error=str(e) or type(e).__name__)
                save_state()
    finally:
        ANIM_JOB["images"] = ""
        end_job(key, token)


# ------------------------------------------------ clipkit and the render

CLIPKIT = r'''"""clipkit: the helpers Clipper's animated shorts are built on (Manim Community Edition).
Clipper writes this file before every render: change clipper.py, not this copy."""
import json
import os
import re
from pathlib import Path

import numpy as np
from manim import *

try:
    import manimpango
except ImportError:
    manimpango = None

PROJECT = Path(os.environ.get("CLIPKIT_PROJECT", ".")).resolve()
config.frame_height = 8.0
config.frame_width = 4.5
config.pixel_width = 1080
config.pixel_height = 1920
config.frame_rate = int(os.environ.get("CLIPKIT_FPS", "30"))
config.background_color = "#000000"

W, H = 4.5, 8.0                                   # the frame in scene units: x -2.25..2.25, y -4..4
LEFT_X, RIGHT_X, TOP_Y, BOTTOM_Y = -2.25, 2.25, 4.0, -4.0
SAFE_TOP, SAFE_BOTTOM, SAFE_X = 3.2, -2.4, 2.0    # keep text in here: the Shorts buttons and title cover the rest
PX = 1920 / 8.0                                   # output pixels per scene unit


def _load(name, default):
    try:
        return json.loads((PROJECT / name).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return default


TIMING = _load("timing.json", {"duration": 60.0, "words": [], "sentences": []})
ASSETS = _load("assets.json", {})
DURATION = float(TIMING.get("duration") or 60.0)
WORDS = TIMING.get("words") or []
SENTENCES = TIMING.get("sentences") or []

_FONTCFG = _load("fonts.json", {})
if isinstance(_FONTCFG, list):                      # older Clipper: a plain list of files
    _FONTCFG = {"files": _FONTCFG}
for _f in _FONTCFG.get("files", []):
    try:
        if manimpango:
            manimpango.register_font(_f)
    except Exception as _e:
        print(f"[clipkit] could not register {_f}: {_e}")
FONTS_OK = list(_FONTCFG.get("families") or [])
FONT_DEFAULT = _FONTCFG.get("default") or "DejaVu Sans"
FONT_EMPH = _FONTCFG.get("emphasis") or FONT_DEFAULT


class _FontRoles(dict):
    def __missing__(self, key):
        return FONT_DEFAULT


FONT = _FontRoles(_FONTCFG.get("roles") or {})      # FONT["hook"], FONT["headline"], ... from the rulebook
_BAD_FONTS = []

if FONTS_OK:      # only the fonts in Clipper's fonts folder: anything else becomes the default (and is reported)
    _ok = {f.lower(): f for f in FONTS_OK}
    _text_init = Text.__init__

    _blocked = {k: set(v) for k, v in (_FONTCFG.get("blocked") or {}).items()}

    _DIRECT = _FONTCFG.get("direct")     # Clipper's own font plan: Groq's cursive picks + a random font for the rest
    if _DIRECT:
        import zlib
        _CURSIVE = set(_DIRECT.get("cursive") or [])
        _POOL = [f for f in (_DIRECT.get("pool") or []) if f] or FONTS_OK

    def _only_our_fonts(self, text, *a, font="", **kw):
        if _DIRECT:
            key = " ".join(re.findall(r"[a-z0-9']+", str(text).lower().replace("’", "'")))
            if key and key in _CURSIVE:
                f = _DIRECT.get("cursive_font") or FONT_EMPH
            else:
                f = _POOL[zlib.crc32(f"{_DIRECT.get('seed', 0)}|{key}".encode()) % len(_POOL)]
        else:
            f = _ok.get(str(font).lower())
            if not f:
                if font and font not in _BAD_FONTS:
                    _BAD_FONTS.append(font)
                f = FONT_DEFAULT
        bad = _blocked.get(f, set()) & set(str(text))
        if bad:      # a trial font would draw its watermark for these: use a font that has them
            ok = [g for g in [FONT_DEFAULT] + FONTS_OK if not (_blocked.get(g, set()) & set(str(text)))]
            note = f"{f} cannot draw '{''.join(sorted(bad))}' (trial font)"
            if note not in _BAD_FONTS:
                _BAD_FONTS.append(note)
            f = ok[0] if ok else f
        _text_init(self, text, *a, font=f, **kw)
        self._clip_text = str(text)

    Text.__init__ = _only_our_fonts


def _norm(s):
    return re.findall(r"[a-z0-9']+", str(s).lower().replace("’", "'"))


_FLAT = [(t, i) for i, w in enumerate(WORDS) for t in _norm(w["w"])]


def when(phrase, after=0.0, end=False):
    """Seconds where `phrase` starts being said, at or after `after`; end=True: where it ends.
    Not found exactly: its first word, then `after` (a warning is printed, the render goes on)."""
    want = _norm(phrase)
    if not want or not _FLAT:
        return float(after)
    toks = [t for t, _ in _FLAT]
    for k in range(len(_FLAT) - len(want) + 1):
        if WORDS[_FLAT[k][1]]["s"] + 1e-6 >= after and toks[k:k + len(want)] == want:
            return float(WORDS[_FLAT[k + len(want) - 1][1]]["e"] if end else WORDS[_FLAT[k][1]]["s"])
    for t, i in _FLAT:
        if t == want[0] and WORDS[i]["s"] + 1e-6 >= after:
            print(f"[clipkit] '{phrase}' not found exactly; using '{want[0]}' at {WORDS[i]['s']:.2f}s")
            return float(WORDS[i]["e"] if end else WORDS[i]["s"])
    print(f"[clipkit] '{phrase}' is not in the narration; using {float(after):.2f}s")
    return float(after)


def sentence(i):
    """(start, end) seconds of sentence i (0 = the hook)."""
    if not SENTENCES:
        return 0.0, DURATION
    s = SENTENCES[max(0, min(int(i), len(SENTENCES) - 1))]
    return float(s["s"]), float(s["e"])


def emph(s, width=None, max_h=None, color=WHITE, **kw):
    """A stressed word in the emphasis font (the italic one). Use it for one or two words the voice leans on."""
    return txt(s, font=FONT_EMPH, width=width, max_h=max_h, color=color, **kw)


def txt(s, font="", width=3.6, max_h=None, color=WHITE, weight=NORMAL, slant=NORMAL, **kw):
    """Text fitted to `width` scene units, never taller than max_h."""
    m = Text(str(s), font=font, color=color, weight=weight, slant=slant, **kw)
    if width:
        m.scale_to_fit_width(width)
    if max_h and m.height > max_h:
        m.scale_to_fit_height(max_h)
    return m


EDGE = {"left": LEFT, "right": RIGHT, "top": UP, "bottom": DOWN}


def _placeholder(name):
    box = RoundedRectangle(corner_radius=0.15, width=2.4, height=2.4, stroke_color=GREY, stroke_width=2,
                           fill_color="#202020", fill_opacity=1)
    g = Group(box, Text(str(name), font_size=28, color=GREY).move_to(box))
    g.cut, g.asset = [], {}
    g.home = g.get_center().copy()
    return g


def place_cut(m):
    """Glue a picture's cut sides to the frame's edges: the cut line sits exactly on the frame border."""
    cut = getattr(m, "cut", [])
    if "left" in cut and "right" in cut:
        m.scale_to_fit_width(W)
    if "top" in cut and "bottom" in cut:
        m.scale_to_fit_height(H)
    if "bottom" in cut:
        m.shift((BOTTOM_Y - m.get_bottom()[1]) * UP)
    if "top" in cut:
        m.shift((TOP_Y - m.get_top()[1]) * UP)
    if "left" in cut:
        m.shift((LEFT_X - m.get_left()[0]) * RIGHT)
    if "right" in cut:
        m.shift((RIGHT_X - m.get_right()[0]) * RIGHT)
    m.home = m.get_center().copy()
    return m


def asset(name, height=None, width=None, max_upscale=1.6):
    """The picture `name` from IMAGES: sized (never upscaled past what stays sharp) and placed (cut sides glued)."""
    a = ASSETS.get(name)
    if not a or not Path(a.get("file", "")).is_file():
        print(f"[clipkit] picture '{name}' is missing; drawing a placeholder")
        return _placeholder(name)
    m = ImageMobject(a["file"])
    m.cut, m.asset, m.clip_name = list(a.get("cut") or []), a, name
    if height:
        m.scale_to_fit_height(height)
    elif width:
        m.scale_to_fit_width(width)
    else:
        m.scale_to_fit_height(4.2)
    spans = {"left", "right"} <= set(m.cut) or {"top", "bottom"} <= set(m.cut)
    limit = a.get("h", 0) / PX * max_upscale
    if limit and m.height > limit and not spans:
        print(f"[clipkit] '{name}' is {a.get('w')}x{a.get('h')} px; kept at {limit:.2f} units tall so it stays sharp")
        m.scale_to_fit_height(limit)
    return place_cut(m)


def cover(name):
    """A photo filling the whole frame (for backgrounds), centred."""
    a = ASSETS.get(name)
    if not a or not Path(a.get("file", "")).is_file():
        print(f"[clipkit] picture '{name}' is missing; using a dark background")
        r = Rectangle(width=W, height=H, fill_color="#111111", fill_opacity=1, stroke_width=0)
        r.cut, r.asset, r.home = [], {}, ORIGIN.copy()
        return r
    m = ImageMobject(a["file"])
    m.scale(max(W / m.width, H / m.height) * 1.001)
    m.move_to(ORIGIN)
    m.cut, m.asset, m.home = [], a, ORIGIN.copy()
    return m


def shade(opacity=0.5, color=BLACK):
    """A full-frame layer to darken (or tint) what is under it."""
    return Rectangle(width=W + 0.1, height=H + 0.1, fill_color=color, fill_opacity=opacity, stroke_width=0)


def _edge_of(m):
    cut = getattr(m, "cut", [])
    if not cut:
        return None
    return "bottom" if "bottom" in cut else cut[0]


def enter(m, run_time=0.8):
    """The right entrance: a glued picture slides in through its own edge; anything else fades and settles in."""
    side = _edge_of(m)
    home = getattr(m, "home", m.get_center()).copy()
    if side:
        off = (m.height if side in ("top", "bottom") else m.width) + 0.3
        m.move_to(home + EDGE[side] * off)
        return m.animate(run_time=run_time, rate_func=rate_functions.ease_out_cubic).move_to(home)
    return FadeIn(m, scale=0.9, run_time=run_time, rate_func=rate_functions.ease_out_cubic)


def leave(m, run_time=0.6):
    """The matching exit (call self.remove(m) afterwards if you will not need it again)."""
    side = _edge_of(m)
    if side:
        off = (m.height if side in ("top", "bottom") else m.width) + 0.3
        return m.animate(run_time=run_time, rate_func=rate_functions.ease_in_cubic).shift(EDGE[side] * off)
    return FadeOut(m, scale=0.95, run_time=run_time)


def grow(m, factor=1.15, run_time=0.6):
    """Scale a picture about its cut edge (or its centre when it has none)."""
    cut = getattr(m, "cut", [])
    edge = sum((EDGE[c] for c in cut), ORIGIN * 1.0) if cut else ORIGIN
    return m.animate(run_time=run_time, rate_func=rate_functions.ease_in_out_sine).scale(factor, about_edge=edge)


def kenburns(m, run_time=4.0, zoom=1.08):
    """A slow push in (for cover() backgrounds)."""
    return m.animate(run_time=run_time, rate_func=linear).scale(zoom)


# ---------------------------------------------------------------- layout helpers

def label_in(shape, s, font="DejaVu Sans", color=WHITE, weight=BOLD, fill=0.86, pad=0.1, max_h=None, **kw):
    """Text exactly centred in a shape and fitted inside it (a circle or ellipse: inside its inscribed square).
    Use it for every label that is the only text in a shape."""
    w, h = shape.width, shape.height
    if isinstance(shape, Circle):
        w, h = w * 0.707, h * 0.707
    m = Text(str(s), font=font, color=color, weight=weight, **kw)
    m.scale_to_fit_width(max(w * fill - 2 * pad, 0.05))
    limit = h - 2 * pad
    if max_h:
        limit = min(limit, max_h)
    if m.height > limit:
        m.scale_to_fit_height(max(limit, 0.05))
    m.move_to(shape.get_center())
    m.set_z_index(getattr(shape, "z_index", 0) + 1)
    return m


def pill(s, bg=WHITE, fg=BLACK, font="DejaVu Sans", h=0.3, weight=BOLD, pad_x=0.14, pad_y=0.09, corner=0.06):
    """A tag: text `h` tall, centred on a rounded box sized around it. Returns VGroup(box, text)."""
    t = Text(str(s), font=font, color=fg, weight=weight)
    t.scale_to_fit_height(h)
    box = RoundedRectangle(corner_radius=corner, width=t.width + 2 * pad_x, height=t.height + 2 * pad_y,
                           fill_color=bg, fill_opacity=1, stroke_width=0)
    t.move_to(box.get_center())
    return VGroup(box, t)


def fit_safe(m, top=SAFE_TOP, bottom=SAFE_BOTTOM, x=SAFE_X):
    """Shrink (if needed) and shift a mobject so it sits fully inside the safe area."""
    if m.width > 2 * x:
        m.scale_to_fit_width(2 * x)
    if m.height > top - bottom:
        m.scale_to_fit_height(top - bottom)
    dx = max(0, -x - m.get_left()[0]) - max(0, m.get_right()[0] - x)
    dy = max(0, bottom - m.get_bottom()[1]) - max(0, m.get_top()[1] - top)
    m.shift(RIGHT * dx + UP * dy)
    return m


def _box(m):
    return m.get_left()[0], m.get_right()[0], m.get_bottom()[1], m.get_top()[1]


def _hits(a, b, gap=0.0):
    ax0, ax1, ay0, ay1 = _box(a)
    bx0, bx1, by0, by1 = _box(b)
    return ax0 < bx1 + gap and bx0 < ax1 + gap and ay0 < by1 + gap and by0 < ay1 + gap


def place_clear(m, *others, direction=DOWN, buff=0.15, step=0.05, limit=8.0):
    """Move m along `direction` until it no longer touches any of `others` (keeps a gap of buff)."""
    moved = 0.0
    while moved < limit and any(_hits(m, o, buff) for o in others):
        m.shift(direction * step)
        moved += step
    return m


# ---------------------------------------------------------------- transition entrances

def flip_in(m, run_time=0.45):
    """The next beat flips open on its vertical axis (pairs with transition('flip'))."""
    c = m.get_center()
    m.rotate(-PI / 2, axis=UP, about_point=c)
    return Rotate(m, angle=PI / 2, axis=UP, about_point=c, run_time=run_time, rate_func=rate_functions.ease_out_cubic)


def rise_in(m, run_time=0.55):
    """The next beat rises in from below (pairs with transition('push'))."""
    home = m.get_center().copy()
    m.shift(DOWN * (H * 0.6))
    return m.animate(run_time=run_time, rate_func=rate_functions.ease_out_cubic).move_to(home)


def zoom_in(m, run_time=0.5):
    """The next beat arrives from close up (pairs with transition('zoom'))."""
    return FadeIn(m, scale=0.4, run_time=run_time, rate_func=rate_functions.ease_out_cubic)


TRANSITIONS = ("grow", "flip", "zoom", "push", "blinds")


class Short(Scene):
    """Base scene: adds the voice-over, knows the time, moves between beats with transitions, checks the layout
    of every frame it plays (overlapping text, text cut by the frame, labels off-centre in their shape) and reports
    render progress and layout problems to Clipper."""
    accent = "#FFFFFF"   # colour transitions use when none is given: set self.accent in construct

    def setup(self):
        self._last = -1.0
        self._persist = []
        self._trans = []
        self._layout = {}
        self._timeline = []
        voice = PROJECT / "voice.mp3"
        if voice.is_file():
            try:
                self.add_sound(str(voice), time_offset=0)
            except Exception as e:   # Clipper muxes the voice in after the render anyway
                print(f"[clipkit] add_sound failed ({e}); the voice is added after rendering")

    def now(self):
        return float(self.renderer.time)

    def at(self, t):
        """Wait until second t of the voice-over."""
        dt = float(t) - self.now()
        if dt > 1.0 / config.frame_rate:
            self.wait(dt)
        elif dt < -0.25:
            print(f"[clipkit] running {-dt:.2f}s late for {float(t):.2f}s")

    # ---------------------------------------------------- beats and transitions
    def sfx(self, sid, t=None, gain=1.0):
        """Play a sound effect from the library (its id from sfx_catalog.txt) now, or at time t (e.g. t=when("boom"))."""
        at = float(self.renderer.time if t is None else t)
        if not hasattr(self, "_sfx_cues"):
            self._sfx_cues = []
        self._sfx_cues.append({"id": str(sid), "t": round(max(0.0, at), 3), "gain": float(gain)})
        try:
            (PROJECT / "sfx_cues.json").write_text(json.dumps(self._sfx_cues), encoding="utf-8")
        except OSError:
            pass

    def persist(self, *mobs):
        """Add mobjects that survive every transition (paper, texture, grid, particles)."""
        for m in mobs:
            if all(m is not k for k in self._persist):
                self._persist.append(m)
        self.add(*mobs)
        return mobs[0] if len(mobs) == 1 else mobs

    def beat(self):
        """Everything on screen that is not persistent: the current beat."""
        return [m for m in self.mobjects if all(m is not k for k in self._persist)]

    def clear_beat(self):
        self.remove(*self.beat())

    def transition(self, kind="auto", t=None, origin=ORIGIN, color=None, run_time=0.6):
        """Leave the current beat and clear it. kind: grow, flip, zoom, push, blinds, or auto (never repeats the
        last two). t: the second the next beat starts (the transition ends there). origin: a mobject or point it
        comes out of (grow, zoom). color: grow / blinds colour. Returns the new full-frame background for 'grow'."""
        if kind == "auto":
            recent = self._trans[-2:]
            start = len(self._trans) % len(TRANSITIONS)
            kind = next(k for k in TRANSITIONS[start:] + TRANSITIONS if k not in recent)
        if kind not in TRANSITIONS:
            raise ValueError(f"transition kind must be one of {TRANSITIONS} or 'auto'")
        if t is not None:
            self.at(max(0.0, float(t) - run_time))
        try:
            self._log({"t": round(self.renderer.time, 2), "dur": run_time, "what": f"TRANSITION {kind}"})
        except Exception:
            pass
        self._trans.append(kind)
        old = self.beat()
        for m in old:
            m.suspend_updating()
        c = origin.get_center() if hasattr(origin, "get_center") else np.array(origin, dtype=float)
        col = color or self.accent
        if kind == "grow":
            r = max(np.hypot(c[0] - x, c[1] - y) for x in (LEFT_X, RIGHT_X) for y in (BOTTOM_Y, TOP_Y)) + 0.1
            disc = Circle(radius=0.06, fill_color=col, fill_opacity=1, stroke_width=0).move_to(c).set_z_index(60)
            self.add(disc)
            self.play(disc.animate(run_time=run_time, rate_func=rate_functions.ease_in_out_cubic).scale(r / 0.06))
            self.remove(*old, disc)
            bg = Rectangle(width=W + 0.1, height=H + 0.1, fill_color=col, fill_opacity=1, stroke_width=0).set_z_index(-9)
            self.add(bg)
            return bg
        if not old:
            return None
        # a full-screen background (like the one a grow leaves) dissolves under the moving content: moving it would be a wipe
        full = [m for m in old if m.width >= W * 0.9 and m.height >= H * 0.9]
        old = [m for m in old if m not in full]
        if full:
            fade = [FadeOut(m, run_time=run_time, rate_func=rate_functions.ease_in_out_sine) for m in full]
        else:
            fade = []
        if kind != "blinds" and not old:
            self.play(*fade)
            self.remove(*full)
            return None
        if kind == "flip":
            anims = []
            for m in old:
                if any(isinstance(x, ImageMobject) for x in m.get_family()):
                    anims.append(FadeOut(m, scale=0.85))
                else:
                    anims.append(Rotate(m, angle=PI / 2, axis=UP, about_point=m.get_center()))
            self.play(LaggedStart(*anims, lag_ratio=0.06, run_time=run_time, rate_func=rate_functions.ease_in_cubic), *fade)
        elif kind == "zoom":
            self.play(*[FadeOut(m, scale=2.8, shift=(m.get_center() - c) * 1.8, run_time=run_time,
                                rate_func=rate_functions.ease_in_cubic) for m in old], *fade)
        elif kind == "push":
            self.play(*[m.animate(run_time=run_time, rate_func=rate_functions.ease_in_out_cubic).shift(UP * (H + 0.5))
                        for m in old], *fade)
        elif kind == "blinds":
            old += full
            n, h = 6, H / 6
            bars = [Rectangle(width=W + 0.2, height=h + 0.02, fill_color=col, fill_opacity=1, stroke_width=0)
                    .move_to([(-1 if i % 2 else 1) * (W + 0.3), TOP_Y - h * (i + 0.5), 0]).set_z_index(60) for i in range(n)]
            self.add(*bars)
            self.play(LaggedStart(*[b.animate.set_x(0) for b in bars], lag_ratio=0.08, run_time=run_time * 0.55))
            self.remove(*old)
            self.play(LaggedStart(*[b.animate.set_x((1 if i % 2 else -1) * (W + 0.3)) for i, b in enumerate(bars)],
                                  lag_ratio=0.08, run_time=run_time * 0.55))
            self.remove(*bars)
            return None
        self.remove(*old, *full)
        return None

    # ---------------------------------------------------- layout check (reported back to Claude by Clipper)
    def _check_layout(self):
        texts, shapes, pics = [], [], []
        for top in self.mobjects:
            for m in top.get_family():
                if isinstance(m, ImageMobject):
                    pics.append(m.get_center())
                elif isinstance(m, (Text, MarkupText)):
                    try:
                        op = m.get_fill_opacity()
                    except Exception:
                        op = 1
                    x0, x1, y0, y1 = _box(m)
                    if op >= 0.15 and x1 - x0 > 0.03 and y1 - y0 > 0.03:
                        texts.append((m, (x0, x1, y0, y1)))
                elif isinstance(m, (Circle, Rectangle, Polygon)) and not isinstance(m, (Text, MarkupText)):
                    x0, x1, y0, y1 = _box(m)
                    if (x1 - x0) * (y1 - y0) < 0.45 * W * H and x1 - x0 > 0.2 and y1 - y0 > 0.2:
                        try:
                            visible = m.get_fill_opacity() > 0.15 or m.get_stroke_width() > 0
                        except Exception:
                            visible = True
                        if visible:
                            shapes.append((m, (x0, x1, y0, y1)))
        t = round(self.now(), 1)

        def name(m):
            return re.sub(r"\d", "#", getattr(m, "text", "?").replace("\n", " ").strip())[:40]

        def note(kind, a, b=""):
            key = (kind, a, b)
            if key not in self._layout and len(self._layout) < 40:
                self._layout[key] = {"t": t, "kind": kind, "a": a, "b": b}
                try:
                    (PROJECT / "layout.json").write_text(json.dumps(list(self._layout.values()), indent=1))
                except OSError:
                    pass
        for f in _BAD_FONTS:
            if "cannot draw" in f:
                note("trial font: those characters were set in another font", f)
            else:
                note(f"font not in the fonts folder, replaced with {FONT_DEFAULT}", f)
        for i in range(len(texts)):
            ma, (ax0, ax1, ay0, ay1) = texts[i]
            if ax0 < LEFT_X + 0.01 or ax1 > RIGHT_X - 0.01 or ay0 < BOTTOM_Y + 0.01 or ay1 > TOP_Y - 0.01:
                note("cut off by the frame edge", name(ma))
            elif ax0 < -SAFE_X - 0.1 or ax1 > SAFE_X + 0.1 or ay1 > SAFE_TOP + 0.2 or ay0 < SAFE_BOTTOM - 0.2:
                note("outside the safe area", name(ma))
            for j in range(i + 1, len(texts)):
                mb, (bx0, bx1, by0, by1) = texts[j]
                inter = max(0, min(ax1, bx1) - max(ax0, bx0)) * max(0, min(ay1, by1) - max(ay0, by0))
                small = min((ax1 - ax0) * (ay1 - ay0), (bx1 - bx0) * (by1 - by0))
                same = name(ma) == name(mb) and np.linalg.norm(ma.get_center() - mb.get_center()) < 0.12   # a shadow copy
                if inter > 0.08 * small and not same:
                    note("texts overlap", name(ma), name(mb))
        for s, (sx0, sx1, sy0, sy1) in shapes:   # a lone label in a shape must be centred in it
            if any(sx0 <= q[0] <= sx1 and sy0 <= q[1] <= sy1 for q in pics):
                continue   # a frame around a picture: its caption may sit in a corner
            inside = [(m, b) for m, b in texts if b[0] >= sx0 - 0.02 and b[1] <= sx1 + 0.02 and b[2] >= sy0 - 0.02 and b[3] <= sy1 + 0.02]
            if len(inside) != 1:
                continue
            m, (x0, x1, y0, y1) = inside[0]
            dx, dy = abs((x0 + x1) / 2 - (sx0 + sx1) / 2), abs((y0 + y1) / 2 - (sy0 + sy1) / 2)
            if dx > 0.1 * (sx1 - sx0) or dy > 0.1 * (sy1 - sy0):
                note("off-centre in its shape (use label_in)", name(m), type(s).__name__)

    # ---- the timeline: every animation with its time, so Clipper's sound director knows what happens when
    @staticmethod
    def _what(m, depth=0):
        if m is None:
            return ""
        if isinstance(m, Text):
            return f"text '{str(getattr(m, '_clip_text', None) or getattr(m, 'text', ''))[:30]}'"
        if isinstance(m, ImageMobject):
            return f"picture '{getattr(m, 'clip_name', 'image')}'"
        subs = getattr(m, "submobjects", []) or []
        if depth < 2 and isinstance(m, (Group, VGroup)) and subs:
            parts = [Short._what(s, depth + 1) for s in subs[:4]]
            return "group(" + ", ".join(x for x in parts if x) + (", ..." if len(subs) > 4 else "") + ")"
        return type(m).__name__

    def _describe(self, a, depth=0):
        name = type(a).__name__
        if name in ("_AnimationBuilder", "_MethodAnimation"):
            meths = []
            for x in getattr(a, "methods", None) or []:
                fn = x[0] if isinstance(x, tuple) else getattr(x, "method", None) or getattr(x, "__func__", x)
                meths.append(getattr(fn, "__name__", "change"))
            return f"{Short._what(getattr(a, 'mobject', None))} .animate.{'/'.join(meths) or 'change'}"
        inner = getattr(a, "animations", None)
        if inner and depth < 2:
            parts = [self._describe(x, depth + 1) for x in list(inner)[:5]]
            return f"{name}[" + "; ".join(parts) + ("; ..." if len(inner) > 5 else "") + "]"
        return f"{name} {Short._what(getattr(a, 'mobject', None))}".strip()

    def _log(self, ev):
        if len(self._timeline) < 400:
            self._timeline.append(ev)
            try:
                (PROJECT / "timeline.json").write_text(json.dumps(self._timeline))
            except OSError:
                pass

    def add(self, *mobs):
        """A picture added with no animation is a hard cut: logged for the sound director."""
        try:
            if getattr(self, "_timeline", None) is not None and self.renderer.time > 0.05:
                pics = [m for m in mobs if isinstance(m, ImageMobject) or (isinstance(m, Group) and any(isinstance(s, ImageMobject) for s in m.get_family()))]
                if pics and not any(m in self._persist for m in mobs):
                    self._log({"t": round(self.renderer.time, 2), "dur": 0, "what": "hard cut in: " + ", ".join(Short._what(m) for m in pics)})
        except Exception:
            pass
        return super().add(*mobs)

    def play(self, *args, **kwargs):
        t0 = self.renderer.time
        super().play(*args, **kwargs)
        try:
            if all(type(a).__name__ == "Wait" for a in args):
                raise StopIteration      # a pause: nothing for the sound director
            self._log({"t": round(t0, 2), "dur": round(self.renderer.time - t0, 2),
                       "what": "; ".join(self._describe(a) for a in args)[:260]})
        except Exception:
            pass
        try:
            self._check_layout()
        except Exception as e:
            print(f"[clipkit] layout check skipped: {e}")
        t = self.now()
        if t - self._last >= 0.4:
            self._last = t
            try:
                (PROJECT / "progress.json").write_text(json.dumps({"t": round(t, 2), "d": DURATION}))
            except OSError:
                pass

    def finish(self, hold=0.3):
        """Hold until the voice-over has ended."""
        self.at(DURATION + hold)
'''


def manim_status():
    ok = importlib.util.find_spec("manim") is not None
    ver = ""
    if ok:
        try:
            import importlib.metadata as md
            ver = md.version("manim")
        except Exception:
            pass
    return {"ok": ok, "version": ver, "latex": bool(shutil.which("latex")),
            "hint": "" if ok else "sudo apt install libcairo2-dev libpango1.0-dev pkg-config ffmpeg && pip install manim"}


def run_tracked(cmd, cwd, env, log_file, on_tick=None):
    """A subprocess that Stop and Cancel all can kill (like ffmpeg). on_tick() runs every half second."""
    check_cancel()
    with open(log_file, "wb") as out:
        proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)
        with RUNNING_LOCK:
            RUNNING[proc] = getattr(JOB, "token", None)
        try:
            t0 = time.time()
            while proc.poll() is None:
                time.sleep(0.5)
                if on_tick:
                    on_tick()
                if time.time() - t0 > 3 * 3600:
                    proc.kill()
        finally:
            with RUNNING_LOCK:
                RUNNING.pop(proc, None)
            if proc.poll() is None:
                proc.kill()
                proc.wait()
    check_cancel()
    return proc.returncode


def run_render(p, gen):
    key = (p["id"], "render")
    token = begin_job(key, gen)
    ANIM_JOB["render"] = p["id"]
    try:
        st = manim_status()
        if not st["ok"]:
            raise ValueError("Manim is not installed: " + st["hint"])
        folder = proj_dir(p)
        need_storage()
        if not (folder / "scene.py").is_file():
            raise ValueError("Paste scene.py first.")
        ANIM_DIR.mkdir(parents=True, exist_ok=True)
        (ANIM_DIR / "clipkit.py").write_text(CLIPKIT, encoding="utf-8")
        book, default = font_book()
        emph = next((g["family"] for g in book if g["role"] == "emphasis"), default)
        (folder / "fonts.json").write_text(json.dumps({"files": [f for g in book for f in g["files"]],
                                                       "families": [g["family"] for g in book],
                                                       "default": default, "emphasis": emph,
                                                       "roles": {g["role"]: g["family"] for g in book if g["role"]},
                                                       "direct": font_plan(p),
                                                       "blocked": {g["family"]: g["blocked"] for g in book if g["blocked"]}}),
                                           encoding="utf-8")
        if not (folder / "assets.json").is_file():
            write_assets(p)
        prog = folder / "progress.json"
        prog.unlink(missing_ok=True)
        (folder / "layout.json").unlink(missing_ok=True)
        (folder / "sfx_cues.json").unlink(missing_ok=True)
        (folder / "timeline.json").unlink(missing_ok=True)
        media = folder / "media"
        shutil.rmtree(media, ignore_errors=True)
        env = dict(os.environ, CLIPKIT_PROJECT=str(folder), CLIPKIT_FPS=str(ANIM_FPS),
                   PYTHONPATH=str(ANIM_DIR) + (os.pathsep + os.environ["PYTHONPATH"] if os.environ.get("PYTHONPATH") else ""))
        if FFMPEG:   # manim finds ffmpeg on the PATH
            env["PATH"] = str(Path(FFMPEG).parent) + os.pathsep + env.get("PATH", "")
        cmd = [sys.executable, "-m", "manim", "render", "-r", "1080,1920", "--fps", str(ANIM_FPS),
               "--media_dir", str(media), "-o", "short", "--disable_caching", "--progress_bar", "none",
               "scene.py", "Video"]

        def tick():
            try:
                d = json.loads(prog.read_text())
                p["render_progress"] = int(min(94, 2 + 92 * float(d["t"]) / max(float(d["d"]), 1)))
            except (OSError, ValueError, KeyError, TypeError):
                pass
        p["render_progress"] = 1
        code = run_tracked(cmd, folder, env, folder / "render.log", tick)
        videos = sorted(media.rglob("short.mp4"), key=lambda x: x.stat().st_mtime) if media.is_dir() else []
        if code != 0 or not videos:
            tail = clean_log((folder / "render.log").read_text(encoding="utf-8", errors="replace")[-6000:], 900)
            raise ValueError("Manim failed: " + error_first(tail))
        p["render_progress"] = 96
        final = folder / "final.mp4"
        shutil.copyfile(videos[-1], folder / "video.mp4")      # the silent animation, kept for re-mixing the sounds
        mix_project(p)
        with STATE_LOCK:
            if stopped(gen):
                return
            p.update(render_state="done", render_progress=100, render_error="", output="final.mp4",
                     layout=layout_problems(p)[:30])
            if (p.get("gfix") or {}).get("state") == "done" and not p["gfix"].get("result"):
                p["gfix"]["result"] = "worked"
            sig = timeline_sig(p)
            snd = director(p).setdefault("sound", {})
            if sig and snd.get("sig") != sig:         # a new animation: the Groq Director plans its sounds
                snd["pending_sig"] = sig
                start_director_sound(p)
            save_state()
        notify(f"Animation done: {p['title']}", f"{p.get('duration', 0):.0f}s short rendered.",
               tg_text=f"Animation done: {p['title']}", video=final)
    except Exception as e:
        with STATE_LOCK:
            if not stopped(gen):
                p.update(render_state="failed", render_error=str(e) or type(e).__name__)
                maybe_groq_fix(p)          # a crash in scene.py: Groq tries to fix it first
                save_state()
    finally:
        ANIM_JOB["render"] = ""
        end_job(key, token)


# ------------------------------------------------ Groq fixes a crashed render before you ask Claude

GROQ_FIX_ROUNDS = 2
_CLIPKIT_API = {}

GROQ_FIX_SYSTEM = """You fix a Manim Community Edition scene (scene.py) that crashed while rendering. It is a vertical short built on a
helper module, clipkit (from clipkit import * gives manim, numpy as np and the helpers listed below). Find the real cause in the
error and change as little as possible: fix that, and any other line with the same mistake. Keep the first line
(# clipper-project: ...), keep class Video(Short), its timing (self.at, when, self.sfx) and its look; never call add_sound.
Answer with JSON only:
{"explanation": "<one or two plain sentences: what was wrong and what you changed>",
 "edits": [{"find": "<text copied EXACTLY from scene.py, whole lines, long enough to occur only once>", "replace": "<the new text>"}]}"""


def clipkit_api():
    """A short list of what clipkit offers (names, arguments, first docstring line), for the fixer."""
    if "text" not in _CLIPKIT_API:
        import ast
        rows = []
        try:
            tree = ast.parse(CLIPKIT)
        except SyntaxError:
            tree = ast.Module(body=[], type_ignores=[])

        def sig(f):
            a = ast.unparse(f.args) if hasattr(ast, "unparse") else ""
            doc = (ast.get_docstring(f) or "").strip().splitlines()
            return f"{f.name}({a})" + (f"  # {doc[0][:110]}" if doc else "")
        for node in tree.body:
            if isinstance(node, ast.FunctionDef) and not node.name.startswith("_"):
                rows.append(sig(node))
            elif isinstance(node, ast.ClassDef) and node.name == "Short":
                rows.append("class Short(Scene):")
                rows += ["    " + sig(f) for f in node.body if isinstance(f, ast.FunctionDef) and not f.name.startswith("_")]
            elif isinstance(node, ast.Assign) and all(isinstance(t, ast.Name) and t.id.isupper() for t in node.targets):
                rows.append(", ".join(t.id for t in node.targets) + " (constant)")
        _CLIPKIT_API["text"] = "\n".join(rows)
    return _CLIPKIT_API["text"]


def clean_log(text, limit=3000):
    """Manim's crash output without the box drawing and padding (fewer tokens, easier to read)."""
    out = []
    for line in str(text).splitlines():
        line = re.sub(r"[│╭╮╰╯─━┃┏┓┗┛❱▶►]+", " ", line)
        line = re.sub(r"\s{2,}", " ", line).strip()
        if line and (not out or out[-1] != line):
            out.append(line)
    return "\n".join(out)[-limit:]


def error_first(log_text):
    """The exception line first (what went wrong), then the lines around it in scene.py."""
    lines = log_text.splitlines()
    exc = next((x for x in reversed(lines) if re.match(r"^[A-Za-z_.]*(Error|Exception|Exit)\b", x)), "")
    where = next((x for x in reversed(lines) if "scene.py:" in x), "")
    m = re.search(r"scene\.py:(\d+)", where)
    head = exc + (f"  (scene.py line {m.group(1)})" if m else "")
    return (head + "\n\n" if head else "") + log_text


def apply_edits(code, edits):
    """Each edit replaces text that occurs once (exactly, or ignoring trailing spaces and indentation). Returns (code, results)."""
    results = []
    for e in edits[:20]:
        find, repl = str(e.get("find", "")), str(e.get("replace", ""))
        ok, how = False, ""
        if find and code.count(find) == 1:
            code, ok = code.replace(find, repl), True
        elif find:
            lines, want = code.split("\n"), [x.strip() for x in find.strip("\n").split("\n")]
            hits = [i for i in range(len(lines) - len(want) + 1) if [x.strip() for x in lines[i:i + len(want)]] == want]
            if len(hits) == 1:
                i = hits[0]
                indent = re.match(r"\s*", lines[i]).group(0)
                new = repl.strip("\n").split("\n")
                base = re.match(r"\s*", new[0]).group(0) if new else ""
                new = [indent + (x[len(base):] if x.startswith(base) else x.lstrip()) for x in new] if repl.strip() else []
                lines[i:i + len(want)] = new
                code, ok, how = "\n".join(lines), True, "matched ignoring spaces"
            else:
                how = "not found" if not hits else "found more than once"
        results.append({"find": find[:1500], "replace": repl[:1500], "ok": ok, "how": how})
    return code, results


def groq_fix_scene(p):
    """The render crashed: Groq gets the error, scene.py and clipkit's API, answers with edits; Clipper applies them, checks
    the result compiles, and renders again. After GROQ_FIX_ROUNDS failed rounds, Claude's original comes back for the
    fix prompt."""
    folder = proj_dir(p)
    g = p.setdefault("gfix", {})
    try:
        code = (folder / "scene.py").read_text(encoding="utf-8")
        log_tail = clean_log((folder / "render.log").read_text(encoding="utf-8", errors="replace")[-9000:])
    except OSError as e:
        g.update(state="failed", message="", error=f"could not read the files: {e}")
        return
    rnd = int(p.get("gfix_rounds", 0)) + 1
    p["gfix_rounds"] = rnd
    orig = folder / "scene.claude.py"
    if not orig.is_file():
        shutil.copy2(folder / "scene.py", orig)
        g["first_log"] = log_tail
    elif g.get("first_log") and orig.read_text(encoding="utf-8") == code:
        log_tail = g["first_log"]          # scene.py is Claude's original again: its own error, not the last one
    g.pop("result", None)
    g.update(state="working", round=rnd, rounds=GROQ_FIX_ROUNDS, message="Groq is reading the error", error="",
             explanation="", edits=[], at=time.time())
    user = (f"The render crashed. The end of the error output:\n{log_tail.strip()}\n\n"
            + (f"(This is fix round {rnd}: the previous fix ({g.get('last_explanation', '')}) led to the error above.)\n\n" if rnd > 1 else "")
            + f"clipkit offers:\n{clipkit_api()}\n\nscene.py:\n```python\n{code}\n```")
    messages = [{"role": "system", "content": GROQ_FIX_SYSTEM}, {"role": "user", "content": user}]
    new, results, expl = None, [], ""
    try:
        for attempt in range(3):
            g["message"] = "Groq is writing a fix" + (f" (try {attempt + 1})" if attempt else "")
            try:
                d = groq_request(messages, temperature=0.2, max_tokens=6000)
            except GroqError as e:
                if e.code == 429 and attempt < 2:
                    g["message"] = f"Groq rate limit: waiting {int((e.retry or 10) + 1)} s"
                    time.sleep(min(90, (e.retry or 10) + 1))
                    continue
                raise ValueError(f"Groq: {e}")
            text = d["choices"][0]["message"]["content"]
            try:
                x = json.loads(strip_fences(text))
            except ValueError:
                messages += [{"role": "assistant", "content": text[:4000]},
                             {"role": "user", "content": "That was not valid JSON. Answer with the JSON object only."}]
                continue
            expl = str(x.get("explanation", ""))[:500]
            cand, results = apply_edits(code, x.get("edits") or [])
            bad = [r for r in results if not r["ok"]]
            problem = ""
            if not any(r["ok"] for r in results):
                problem = "None of your edits matched scene.py. Copy the find text exactly from scene.py."
            elif not cand.lstrip().startswith("# clipper-project:") and code.lstrip().startswith("# clipper-project:"):
                problem = "Your edit removed the first line (# clipper-project: ...). Keep it."
            else:
                try:
                    compile(cand, "scene.py", "exec")
                except SyntaxError as e:
                    problem = f"After your edits scene.py has a syntax error: {e.msg} on line {e.lineno}."
            if problem:
                messages += [{"role": "assistant", "content": text[:6000]}, {"role": "user", "content": problem
                              + (f" These edits did not match: {[b['find'][:80] for b in bad]}" if bad else "") + " Answer again."}]
                continue
            new = cand
            break
        if new is None:
            raise ValueError("Groq's edits could not be applied" + (f" ({results[-1]['how']})" if results else ""))
        shutil.copy2(folder / "scene.py", folder / f"scene.before-fix{rnd}.py")
        (folder / "scene.py").write_text(new, encoding="utf-8")
        with STATE_LOCK:
            g.update(state="done", message="Re-rendering with Groq's fix", explanation=expl, last_explanation=expl,
                     edits=results, result="")
            p.update(render_state="queued", render_progress=0, render_error="")
            save_state()
        anim_wake()
    except Exception as e:
        with STATE_LOCK:
            g.update(state="failed", message="", error=str(e)[:300], explanation=expl, edits=results)
            groq_fix_give_up(p)
            save_state()


def groq_fix_give_up(p):
    """Call with STATE_LOCK held: Groq could not fix it; Claude's own scene.py comes back so its fix prompt fits."""
    folder = proj_dir(p)
    orig = folder / "scene.claude.py"
    g = p.setdefault("gfix", {})
    if orig.is_file():
        shutil.copy2(folder / "scene.py", folder / "scene.groq.py")
        shutil.copy2(orig, folder / "scene.py")
        if g.get("first_log"):      # show the error of Claude's own file again, the one the fix prompt is about
            p["render_error"] = "Manim failed: " + error_first(clean_log(g["first_log"], 900))
    g["result"] = "gave_up"


def maybe_groq_fix(p):
    """After a crash (call with STATE_LOCK held): start a Groq fix round, or give up after the last one."""
    if not str(p.get("render_error", "")).startswith("Manim failed") or not groq_key():
        return
    g = p.get("gfix") or {}
    if g.get("result") == "gave_up" or g.get("state") == "working":
        return
    if int(p.get("gfix_rounds", 0)) >= GROQ_FIX_ROUNDS:
        groq_fix_give_up(p)
        return
    p["gfix"] = dict(g, state="working", message="Groq is reading the error", error="")
    threading.Thread(target=groq_fix_scene, args=(p,), daemon=True).start()


# ------------------------------------------------ sound effects: clipper-sounds.json, Claude's sfx.json, Groq picks, mixing

SFX_LIBRARY = Path(os.environ.get("CLIPPER_SOUNDS", str(APP_DIR / "clipper-sounds.json")))
SFX_CATS = ["UI", "Typing", "Whoosh", "Impact", "Foley", "Ambience", "Nature", "Voice", "Instruments", "Music",
            "Game", "Sci-fi", "Other"]
_SFXLIB = {"mtime": None, "sounds": [], "by_id": {}, "cats": {}, "error": ""}
SFX_STOP = {"a", "an", "the", "of", "and", "or", "sound", "sounds", "sfx", "effect", "fx", "for", "with", "short", "long",
            "small", "big", "very", "quick"}
SFX_PICK_LOCK = threading.Lock()


def sfx_cat(name):
    n = re.sub(r"[^a-z]", "", str(name).lower())
    return next((c for c in SFX_CATS if re.sub(r"[^a-z]", "", c.lower()) == n), "")


def sfx_words(text):
    out = []
    for w in re.findall(r"[a-z0-9]+", str(text).lower()):
        if w in SFX_STOP:
            continue
        out.append(w[:-2] if w.endswith("es") and len(w) > 4 else w[:-1] if w.endswith("s") and len(w) > 3 else w)
    return out


def sfx_library():
    """clipper-sounds.json (the colors.et list) loaded once, reloaded when the file changes."""
    try:
        mt = SFX_LIBRARY.stat().st_mtime
    except OSError:
        _SFXLIB.update(mtime=None, sounds=[], by_id={}, cats={}, error=f"{SFX_LIBRARY} not found")
        return _SFXLIB
    if _SFXLIB["mtime"] == mt:
        return _SFXLIB
    try:
        raw = json.loads(SFX_LIBRARY.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        _SFXLIB.update(mtime=mt, sounds=[], by_id={}, cats={}, error=f"could not read {SFX_LIBRARY.name}: {e}")
        return _SFXLIB
    sounds = []
    for i, r in enumerate(raw if isinstance(raw, list) else raw.get("sounds", [])):
        if not isinstance(r, dict):
            continue
        sd = r.get("siteData") or {}
        url = r.get("downloadUrl") or r.get("audioUrl") or ""
        if not url:
            continue
        sid = str(sd.get("id") or (r.get("attributes") or {}).get("key") or f"n{i}")
        tags = [str(t).lower() for t in (sd.get("tags") or []) if t]
        name = str(r.get("name") or sd.get("title") or sid)
        s = {"id": sid, "n": i + 1, "name": name, "cat": sfx_cat(r.get("category") or sd.get("category")) or "Other",
             "dur": r.get("durationSeconds") if r.get("durationSeconds") is not None else sd.get("duration"),
             "tags": tags, "author": str(r.get("author") or sd.get("author") or ""), "pack": str(r.get("pack") or ""),
             "license": str(r.get("license") or sd.get("license") or ""), "credit_required": bool(r.get("creditRequired")),
             "credit": str(r.get("creditText") or sd.get("credit") or ""), "url": url, "preview": r.get("audioUrl") or url}
        s["_name"] = set(sfx_words(name))
        s["_tags"] = set(sfx_words(" ".join(tags)))
        s["_pack"] = set(sfx_words(s["pack"]))
        sounds.append(s)
    cats = {c: sum(1 for s in sounds if s["cat"] == c) for c in SFX_CATS}
    _SFXLIB.update(mtime=mt, sounds=sounds, by_id={s["id"]: s for s in sounds}, cats=cats, error="")
    return _SFXLIB


def sfx_find(sid):
    return sfx_library()["by_id"].get(str(sid))


def sfx_public(s):
    out = {k: s.get(k) for k in ("id", "n", "name", "cat", "dur", "tags", "author", "pack", "license", "credit_required",
                                 "credit", "preview")}
    if "_match" in s:
        out["match"] = s["_match"]
    return out


def sfx_window(length):
    """Claude's lengths run short, so a sound counts as fitting up to this long (and is faded at the next line anyway)."""
    return max(length * 1.8, length + 0.5)


def sfx_length_key(dur, length):
    """Fitting sounds (not longer than the window) all rank the same, so the nicest one can win; longer ones come after,
    closest first."""
    if not length:
        return (0, 0.0)
    if dur is None:
        return (2, 0.0)
    dur = float(dur)
    return (0, 0.0) if dur <= sfx_window(length) else (1, dur - length)


def sfx_candidates(req, n=8):
    """Library sounds that fit one request from sfx.json: the right kind first (its words, tags count most, and its
    category), then by length: the closest shorter one first, then the closest longer one."""
    words, cat, length = sfx_words(req.get("search", "")), sfx_cat(req.get("category", "")), req.get("length")
    scored = []
    for s in sfx_library()["sounds"]:
        score = 0.0
        for w in words:
            score += 3 if w in s["_tags"] else 2.5 if w in s["_name"] else 1 if w in s["_pack"] else 0
        if words and score == 0:
            continue
        if cat:
            score += 2.5 if s["cat"] == cat else -1.5
        if s["cat"] == "Voice" and cat != "Voice":
            score -= 4
        scored.append((score, s))
    if not scored:
        return []
    best = max(x[0] for x in scored)
    fits = [x for x in scored if x[0] >= best * 0.6 and x[0] > 0] or scored     # the right kind of sound
    # round the match into steps so that sounds which fit about equally well are ordered by length alone
    if length:
        fits.sort(key=lambda x: (-round(x[0] * 2) / 2, sfx_length_key(x[1].get("dur"), length), x[1]["credit_required"]))
    else:     # no length asked: short, punchy sounds before long recordings (beds like ambience may be long)
        fits.sort(key=lambda x: (-round(x[0] * 2) / 2, 0 if (x[1].get("dur") or 0) <= 3 or x[1]["cat"] in ("Ambience", "Music") else 1,
                                 x[1]["credit_required"]))
    out, seen = [], collections.Counter()
    for score, s in fits:
        key = re.sub(r"[\s_-]*\d+$", "", s["name"].lower()) + "|" + s["pack"]
        if seen[key] >= 3:          # at most 3 numbered variants of one sound, so Groq sees real choices
            continue
        seen[key] += 1
        out.append(dict(s, _match=round(score * 2) / 2))
        if len(out) >= n:
            break
    return out


def sfx_length_rule(cands, k, length):
    """Groq chose candidate k (0-based). Only if it is longer than the window while a sound that matches just as well fits
    inside it, take that one."""
    if not length or cands[k].get("dur") is None or float(cands[k]["dur"]) <= sfx_window(length):
        return k
    m = cands[k].get("match")
    inside = [i for i, c in enumerate(cands) if c.get("match") == m and c.get("dur") is not None
              and float(c["dur"]) <= sfx_window(length)]
    return inside[0] if inside else k


def parse_sfx_json(text):
    """Claude's sfx.json: {"clipper_project": id, "sfx": [{"id", "search", "category", "why"}]} (a "length" is ignored)."""
    try:
        d = json.loads(strip_fences(text))
    except ValueError as e:
        raise ValueError(f"sfx.json is not valid JSON: {e}")
    rows = d.get("sfx") if isinstance(d, dict) else d
    if not isinstance(rows, list):
        raise ValueError('sfx.json needs a "sfx" list.')
    out, seen = [], set()
    for i, r in enumerate(rows[:24]):
        if not isinstance(r, dict):
            continue
        key = re.sub(r"[^A-Za-z0-9_-]", "", str(r.get("id") or f"sfx{i + 1}"))[:24] or f"sfx{i + 1}"
        if key in seen:
            continue
        seen.add(key)
        out.append({"key": key, "search": str(r.get("search") or r.get("query") or key)[:120],
                    "category": sfx_cat(r.get("category", "")), "length": None, "why": str(r.get("why", ""))[:200]})
    return out


def apply_sound_plan(p, reqs, brief, spans, start_threads=True):
    """Call with STATE_LOCK held: the sound requests, the music brief and the dramatic lines of a project (from the Groq
    Director, or from an sfx.json you drop in). Picks already made for an unchanged request are kept."""
    folder = proj_dir(p)
    (folder / "sfx.json").write_text(json.dumps({"clipper_project": p["id"], "sfx": [
        {"id": r["key"], "search": r["search"], "category": r["category"], "why": r["why"]} for r in reqs],
        "music": brief, "lowpass": [x["phrase"] for x in spans]}, indent=1, ensure_ascii=False), encoding="utf-8")
    old = {x["key"]: x for x in p.get("sfx", []) if "key" in x}
    rows = []
    for r in reqs:
        o = old.get(r["key"])
        same = o and all(o.get(k) == r[k] for k in ("search", "category"))
        rows.append(dict(o, why=r["why"]) if same and o.get("pick") else {**r, "state": "queued", "candidates": [],
                                                                           "pick": None, "pick_why": "", "error": ""})
    p["sfx"] = rows
    p.setdefault("sfx_volume", 25)
    p.setdefault("sfx_gain", {})
    p["sfx_state"] = "working" if any(x["state"] != "picked" for x in rows) else "done"
    old_m = p.get("music") or {}
    if brief and old_m.get("brief") == brief and old_m.get("pick"):
        pass                                          # same brief: keep the track already chosen
    elif brief:
        p["music"] = {"brief": brief, "state": "queued", "results": [], "pick": None, "why": "", "error": "", "message": ""}
        if start_threads:
            threading.Thread(target=music_pick_project, args=(p,), daemon=True).start()
    else:
        p["music"] = None
    lp = p.get("lowpass") or {}
    p["lowpass"] = {"on": lp.get("on", True), "cutoff": lp.get("cutoff", 500), "spans": spans}
    p.setdefault("music_volume", 15)
    p.setdefault("music_fade", 6)
    p.setdefault("music_duck", True)
    save_state()
    if start_threads:
        threading.Thread(target=sfx_pick_project, args=(p,), daemon=True).start()


def save_sfx_json(body):
    """An sfx.json you drop in yourself (the Groq Director normally writes the sound plan)."""
    check_owner(str(body.get("id", "")), body.get("json", ""), True)
    reqs = parse_sfx_json(body.get("json", ""))
    with STATE_LOCK:
        p = anim_find(str(body.get("id", "")))
        if p["render_state"] == "working":
            raise ValueError("It is rendering right now. Stop it first.")
        try:
            whole = json.loads(strip_fences(body.get("json", "")))
        except ValueError:
            whole = {}
        try:
            timing = json.loads((proj_dir(p) / "timing.json").read_text(encoding="utf-8"))
        except (OSError, ValueError):
            timing = {}
        brief = parse_music(whole)
        spans = parse_lowpass(whole, timing)
        apply_sound_plan(p, reqs, brief, spans)
    return {"sfx": len(reqs), "music": bool(brief), "lowpass": len(spans)}


# ------------------------------------------------ the Groq Director: fonts before the render, sounds after it

TEXT_CALLS = {"txt": 0, "Text": 0, "MarkupText": 0, "emph": 0, "pill": 0, "Paragraph": 0, "label_in": 1}

DIRECTOR_FONTS_SYSTEM = """You art-direct the words on screen in a short vertical video. A few texts are set in an elegant italic
cursive serif for emphasis; everything else is set in clean sans fonts. From the numbered list of texts that appear in the
video, choose the ones that should be cursive: the few that carry feeling or the key idea (a dramatic word, a short emotional
phrase, the word the narrator leans on). Usually about 1 in 6 texts, never more than 1 in 3, and none at all is fine. Never
numbers, years, money, percentages, labels on charts or badges, brand or company names, or sentences longer than 6 words.
Answer with JSON only: {"cursive": [<text numbers>], "why": "<one short sentence>"}"""

DIRECTOR_SOUND_SYSTEM = """You are the sound designer of a vertical short video with a narrator. You get the narration with its timings
and a timeline of every animation in the video (start time, length, what happens). Plan three things.
1. "sfx": sound effects on the animations that earn them. A whoosh when a shape scales up, grows, zooms in or moves fast, and on
grow, zoom and push transitions; a camera shutter click when a picture hard-cuts in; a pop or click when a label, badge, icon or
number lands; soft ticks while a counter rolls; a swipe or flip sound on flip transitions; typing under text that types on; a
riser before a payoff and one impact on the single biggest reveal; a ding when a list item or check mark appears. Usually 10 to
25 cues a minute, about a second apart at least, never two at the same moment unless two things really happen at once. Each
cue: "t" (seconds: the moment it should be heard, from the timeline), "search" (2 to 5 plain words a sound library tags it with:
whoosh, swoosh, click, pop, shutter, typing, impact, riser, tick, ding, swipe...), "category" (one of: CATEGORIES) and "why"
(a few words). Use the same search words for the same kind of moment so the video sounds consistent.
2. "music": {"genre": ..., "mood": ..., "search": [2 or 3 SoundCloud search phrases for an instrumental track, no vocals, that fits
the story and sits under a voice], "titles": [exact real track names only if you know a fitting one, else empty]}.
3. "lowpass": 1 to 4 lines of the narration that are dramatic or the most important, copied word for word; the music and sounds
go muffled under them so the words hit harder.
Answer with JSON only: {"sfx": [...], "music": {...}, "lowpass": [...], "explanation": "<one sentence>"}"""


def scene_texts(code):
    """The strings shown as text in scene.py: the text argument of txt(), Text(), label_in(), pill() ..."""
    import ast
    try:
        tree = ast.parse(code)
    except SyntaxError:
        return []
    out, seen = [], set()
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        fn = node.func.id if isinstance(node.func, ast.Name) else node.func.attr if isinstance(node.func, ast.Attribute) else ""
        if fn not in TEXT_CALLS:
            continue
        i = TEXT_CALLS[fn]
        arg = node.args[i] if len(node.args) > i else next((k.value for k in node.keywords if k.arg in ("text", "s")), None)
        vals = []
        if isinstance(arg, ast.Constant) and isinstance(arg.value, str):
            vals = [arg.value]
        elif isinstance(arg, ast.JoinedStr):
            vals = ["".join(v.value for v in arg.values if isinstance(v, ast.Constant) and isinstance(v.value, str))]
        for v in vals:
            key = " ".join(norm_words(v))
            if key and key not in seen and re.search(r"[A-Za-z]", v):
                seen.add(key)
                out.append(v.strip()[:80])
    return out[:120]


def director(p):
    return p.setdefault("director", {"fonts": {}, "sound": {}})


def director_fonts(p):
    """Before the render: Groq picks which texts in scene.py are cursive. Every other text gets a random font."""
    d = director(p)
    f = d.setdefault("fonts", {})
    try:
        code = (proj_dir(p) / "scene.py").read_text(encoding="utf-8")
    except OSError:
        code = ""
    texts = scene_texts(code)
    f.update(state="working", texts=texts, error="", message="Groq is choosing the cursive words")
    f.setdefault("seed", random.randint(1, 10 ** 6))
    cursive, why = [], ""
    try:
        if texts and groq_key():
            lines = [f'Narration: {p.get("script", "")[:1500]}', "", "Texts on screen:"]
            lines += [f"{i}. {t}" for i, t in enumerate(texts, 1)]
            for attempt in range(3):
                try:
                    r = groq_request([{"role": "system", "content": DIRECTOR_FONTS_SYSTEM}, {"role": "user", "content": "\n".join(lines)}],
                                     temperature=0.3, max_tokens=2000)
                    x = json.loads(strip_fences(r["choices"][0]["message"]["content"]))
                    nums = [int(n) for n in x.get("cursive", []) if str(n).strip().isdigit()]
                    cursive = [texts[n - 1] for n in nums if 1 <= n <= len(texts)][: max(1, len(texts) // 3)]
                    why = str(x.get("why", ""))[:200]
                    break
                except GroqError as e:
                    if e.code == 429 and attempt < 2:
                        f["message"] = f"Groq rate limit: waiting {int((e.retry or 10) + 1)} s"
                        time.sleep(min(90, (e.retry or 10) + 1))
                        continue
                    raise
                except (KeyError, ValueError, TypeError):
                    continue
        elif texts:
            why = "no Groq key: no cursive words"
        f.update(state="done", cursive=cursive, why=why, message="")
    except Exception as e:
        f.update(state="failed", cursive=[], message="", error=str(e)[:300])
    with STATE_LOCK:
        queue_render_if_ready(p)
        save_state()
    anim_wake()


def start_director_fonts(p):
    """Call with STATE_LOCK held."""
    director(p).setdefault("fonts", {})["state"] = "queued"
    threading.Thread(target=director_fonts, args=(p,), daemon=True).start()


def font_plan(p):
    """What clipkit gets: Groq's cursive texts, the cursive font, and the pool the randomizer picks from."""
    book, default = font_book()
    cursive_font = next((g["family"] for g in book if g["role"] == "emphasis"), "")
    pool = [g["family"] for g in book if g["role"] != "emphasis"] or [default]
    f = director(p).get("fonts") or {}
    return {"cursive": [" ".join(norm_words(t)) for t in f.get("cursive") or []], "cursive_font": cursive_font or default,
            "pool": pool, "seed": f.get("seed", 1)}


def timeline_lines(folder, limit=170):
    try:
        events = json.loads((folder / "timeline.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return []
    keep = [e for e in events if float(e.get("dur", 0)) > 0.04 or "hard cut" in str(e.get("what", "")) or "TRANSITION" in str(e.get("what", ""))]
    if len(keep) > limit:      # keep every transition and hard cut, thin out the rest evenly
        must = [e for e in keep if "hard cut" in e["what"] or "TRANSITION" in e["what"]]
        rest = [e for e in keep if e not in must]
        step = max(1, len(rest) // max(1, limit - len(must)))
        keep = sorted(must + rest[::step], key=lambda e: e["t"])[:limit]
    return [f'{float(e["t"]):.2f} +{float(e.get("dur", 0)):.2f}s  {str(e["what"])[:200]}' for e in keep]


def director_sound(p):
    """After the render: Groq plans the sound effects (on the animation timeline), the music and the dramatic lines;
    then the library search + Groq pick the sounds, SoundCloud the track, and the video is re-mixed."""
    d = director(p)
    s = d.setdefault("sound", {})
    folder = proj_dir(p)
    try:
        timing = json.loads((folder / "timing.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        timing = {}
    tl = timeline_lines(folder)
    s.update(state="working", message="Groq is planning the sounds and music", error="", explanation="")
    try:
        if not groq_key():
            raise ValueError("No GROQ_API_KEY in grok_key.txt.")
        lib = sfx_library()
        cats = ", ".join(c for c, n in lib["cats"].items() if n) or ", ".join(SFX_CATS)
        dur = float(timing.get("duration") or p.get("duration") or 60)
        user = [f'Video: "{p["title"]}", {dur:.1f} s.', "", "Narration:"]
        user += [f'[{float(x["s"]):.2f}-{float(x["e"]):.2f}] {x["text"]}' for x in timing.get("sentences") or []]
        user += ["", "Animation timeline (start, length, what happens):"] + (tl or ["(no timeline: place sounds on the sentence starts)"])
        system = DIRECTOR_SOUND_SYSTEM.replace("CATEGORIES", cats)
        plan = None
        for attempt in range(3):
            try:
                r = groq_request([{"role": "system", "content": system}, {"role": "user", "content": "\n".join(user)}],
                                 temperature=0.5, max_tokens=6000)
                plan = json.loads(strip_fences(r["choices"][0]["message"]["content"]))
                break
            except GroqError as e:
                if e.code == 429 and attempt < 2:
                    s["message"] = f"Groq rate limit: waiting {int((e.retry or 10) + 1)} s"
                    time.sleep(min(90, (e.retry or 10) + 1))
                    continue
                raise ValueError(f"Groq: {e}")
            except (KeyError, ValueError, TypeError):
                continue
        if not isinstance(plan, dict):
            raise ValueError("Groq's plan could not be read.")
        reqs, cues, keys = [], [], {}
        for x in (plan.get("sfx") or [])[:80]:
            if not isinstance(x, dict):
                continue
            try:
                t = float(x.get("t"))
            except (TypeError, ValueError):
                continue
            if not 0 <= t <= dur + 1:
                continue
            search = str(x.get("search") or "").strip()[:80]
            if not search:
                continue
            cat = sfx_cat(x.get("category", ""))
            k = (search.lower(), cat)
            if k not in keys:
                if len(keys) >= 20:
                    continue
                slug = re.sub(r"[^a-z0-9]+", "-", search.lower()).strip("-")[:14] or "sfx"
                keys[k] = f"{slug}{len(keys) + 1}"
                reqs.append({"key": keys[k], "search": search, "category": cat, "length": None, "why": str(x.get("why", ""))[:120]})
            cues.append({"id": keys[k], "t": round(t, 3), "gain": 1, "why": str(x.get("why", ""))[:80]})
        brief = parse_music(plan)
        spans = parse_lowpass(plan, timing)
        (folder / "director_cues.json").write_text(json.dumps(cues), encoding="utf-8")
        with STATE_LOCK:
            apply_sound_plan(p, reqs, brief, spans, start_threads=False)
            s.update(state="done", message="", explanation=str(plan.get("explanation", ""))[:300], cues=len(cues),
                     sounds=len(reqs), sig=s.get("pending_sig", ""), plan=[{"t": c["t"], "id": c["id"], "why": c["why"]} for c in cues])
            save_state()
        sfx_pick_project(p)               # library search + Groq picks each sound
        if p.get("music"):
            music_pick_project(p)         # SoundCloud + Groq picks the track; then the video re-mixes itself
    except Exception as e:
        with STATE_LOCK:
            s.update(state="failed", message="", error=str(e)[:300])
            save_state()


def start_director_sound(p):
    """Call with STATE_LOCK held. Runs once per new animation (the timeline's fingerprint), or when asked."""
    s = director(p).setdefault("sound", {})
    if s.get("state") in ("queued", "working"):
        return
    s.update(state="queued", message="Waiting to plan the sounds")
    threading.Thread(target=director_sound, args=(p,), daemon=True).start()


def timeline_sig(p):
    try:
        return hashlib.sha1((proj_dir(p) / "timeline.json").read_bytes()).hexdigest()[:12]
    except OSError:
        return ""


# ------------------------------------------------ music (SoundCloud via yt-dlp) and the low-pass on dramatic lines

MUSIC_PICK_SYSTEM = """You choose background music for a short vertical video with a narrator. You get the music brief and
SoundCloud tracks found for it. Pick the one that fits the brief best and works quietly under a voice: instrumental, steady,
no vocals, no sudden drops, long enough for the video (a shorter one is looped). Avoid remixes of pop songs, mixes and
podcasts. Answer with JSON only: {"pick": <track number>, "why": "<a few words>"}"""


def parse_music(d):
    m = d.get("music") if isinstance(d, dict) else None
    if not isinstance(m, dict):
        return None
    search = m.get("search") or m.get("queries") or []
    search = [search] if isinstance(search, str) else search
    titles = m.get("titles") or []
    titles = [titles] if isinstance(titles, str) else titles
    out = {"genre": str(m.get("genre", ""))[:80], "mood": str(m.get("mood", ""))[:120],
           "search": [str(x)[:80] for x in search if str(x).strip()][:4], "titles": [str(x)[:100] for x in titles if str(x).strip()][:4]}
    if not out["search"]:
        out["search"] = [" ".join(x for x in (out["genre"], out["mood"].split(",")[0], "instrumental") if x).strip()] if out["genre"] else []
    return out if out["search"] or out["titles"] else None


def norm_words(text):
    return re.findall(r"[a-z0-9']+", str(text).lower().replace("’", "'"))


def phrase_span(timing, phrase):
    """Where an exact phrase of the script is spoken: (start, end) from timing.json's words, or None."""
    words = timing.get("words") or []
    toks = [norm_words(w.get("w", "")) for w in words]
    flat, owner = [], []
    for i, t in enumerate(toks):
        for x in t:
            flat.append(x)
            owner.append(i)
    want = norm_words(phrase)
    if not want or not flat:
        return None
    n = len(want)
    for i in range(len(flat) - n + 1):
        if flat[i:i + n] == want:
            return float(words[owner[i]]["s"]), float(words[owner[i + n - 1]]["e"])
    best, at = 0, None                                   # not exact: the sentence that shares the most words
    for s in timing.get("sentences") or []:
        common = len(set(norm_words(s.get("text", ""))) & set(want))
        if common > best:
            best, at = common, (float(s["s"]), float(s["e"]))
    return at if best >= max(2, len(want) // 2) else None


def parse_lowpass(d, timing):
    raw = d.get("lowpass") or d.get("dramatic") or [] if isinstance(d, dict) else []
    out = []
    for x in raw[:12] if isinstance(raw, list) else []:
        phrase = str(x.get("phrase", "") if isinstance(x, dict) else x).strip()[:200]
        span = phrase_span(timing, phrase) if phrase else None
        out.append({"phrase": phrase, "s": span[0] if span else None, "e": span[1] if span else None, "on": bool(span)})
    return out


def ytdlp_needed():
    if importlib.util.find_spec("yt_dlp") is None:
        raise ValueError('yt-dlp is not installed. Run: /usr/bin/python3 -m pip install --user --break-system-packages -U "yt-dlp[default]"')
    import yt_dlp
    return yt_dlp


def music_search(query, n=6):
    yt_dlp = ytdlp_needed()
    with yt_dlp.YoutubeDL(ydl_options(skip_download=True, ignoreerrors=True)) as ydl:
        info = ydl.extract_info(f"scsearch{n}:{query}", download=False) or {}
    out = []
    for e in info.get("entries") or []:
        if not e or not e.get("webpage_url") and not e.get("url"):
            continue
        out.append({"url": e.get("webpage_url") or e.get("url"), "title": str(e.get("title") or "")[:120],
                    "uploader": str(e.get("uploader") or "")[:60], "duration": e.get("duration"),
                    "genre": str(e.get("genre") or "")[:40], "plays": e.get("view_count") or e.get("play_count"),
                    "query": query})
    return out


def music_pick_project(p):
    """Search SoundCloud for the brief in sfx.json, then Groq picks one track (first long-enough one without Groq)."""
    m = p.get("music")
    if not m:
        return
    try:
        m.update(state="working", message="Searching SoundCloud", error="")
        found, seen = [], set()
        for q in (m["brief"].get("titles") or []) + m["brief"]["search"]:
            m["message"] = f"Searching SoundCloud: {q}"
            try:
                for r in music_search(q):
                    if r["url"] not in seen and (r["duration"] or 0) >= 25:
                        seen.add(r["url"])
                        found.append(r)
            except Exception as e:
                log("music search:", q, e)
        if not found:
            raise ValueError("SoundCloud found nothing usable for this brief.")
        need = float(p.get("duration") or 60)
        found.sort(key=lambda r: (0 if (r["duration"] or 0) >= need else 1))
        found = found[:12]
        m["results"] = found
        k, why, note = 0, "first track long enough", ""
        try:
            m["message"] = "Groq is choosing the track"
            b = m["brief"]
            lines = [f'Video: "{p["title"]}", {need:.0f} s long. Brief: genre {b["genre"] or "-"}; mood {b["mood"] or "-"}'
                     + (f'; titles asked for: {", ".join(b["titles"])}' if b["titles"] else "")]
            for i, r in enumerate(found, 1):
                lines.append(f'{i}. {r["title"]} | by {r["uploader"]} | {int(r["duration"] or 0)} s' + (f' | {r["genre"]}' if r["genre"] else ""))
            for attempt in range(3):
                try:
                    d = groq_request([{"role": "system", "content": MUSIC_PICK_SYSTEM}, {"role": "user", "content": "\n".join(lines)}])
                    x = json.loads(strip_fences(d["choices"][0]["message"]["content"]))
                    k = max(1, min(len(found), int(x.get("pick", 1)))) - 1
                    why = str(x.get("why", ""))[:120] or "chosen by Groq"
                    note = ""
                    break
                except GroqError as e:
                    note = f"Groq: {e}"
                    if e.code == 429 and attempt < 2:
                        time.sleep(min(90, (e.retry or 10) + 1))
                        continue
                    break
                except (KeyError, ValueError, TypeError) as e:
                    note = f"Groq answered oddly ({e})"
                    break
        finally:
            pass
        m.update(pick=found[k], why=why + (f" ({note})" if note else ""), state="done", message="")
    except Exception as e:
        m.update(state="failed", error=str(e)[:300], message="")
    with STATE_LOCK:
        queue_render_if_ready(p)
        save_state()


def music_download(url, folder, limit_s=None):
    """One track into folder (yt-dlp best audio). Returns the file."""
    yt_dlp = ytdlp_needed()
    folder.mkdir(parents=True, exist_ok=True)
    opts = ydl_options(format="bestaudio/best", noplaylist=True, outtmpl=str(folder / "music.%(ext)s"))
    with yt_dlp.YoutubeDL(opts) as ydl:
        ydl.download([url])
    files = [f for f in folder.glob("music.*") if not f.name.endswith((".part", ".ytdl"))]
    if not files:
        raise ValueError("The music download finished but no file was written.")
    return files[0]


def to_mp3_bytes(src, seconds=None):
    """Any audio file -> mp3 bytes the browser can always play."""
    cmd = [FFMPEG or "ffmpeg", "-hide_banner", "-loglevel", "error", "-i", str(src)]
    if seconds:
        cmd += ["-t", str(seconds)]
    r = subprocess.run(cmd + ["-vn", "-ac", "2", "-b:a", "160k", "-f", "mp3", "pipe:1"], capture_output=True, timeout=120)
    if r.returncode or not r.stdout:
        raise ValueError(r.stderr.decode(errors="replace")[-200:] or "could not convert")
    return r.stdout


def sfx_play_bytes(sid):
    """Play button: the sound fetched by the server (sent as colors.et would be) and turned into mp3. Not kept."""
    s = sfx_find(sid)
    if not s:
        raise ValueError("Unknown sound.")
    with tempfile.TemporaryDirectory() as td:
        last = None
        for url in dict.fromkeys([s.get("preview"), s["url"]]):
            if not url:
                continue
            try:
                req = urllib.request.Request(url, headers={**HEADERS_IMG, "Referer": "https://colors.et/sounds"})
                with urllib.request.urlopen(req, timeout=30) as r:
                    data = r.read(40 * 1024 * 1024)
                path = Path(td) / ("in." + (url.split("?")[0].rsplit(".", 1)[-1] or "bin"))
                path.write_bytes(data)
                return to_mp3_bytes(path)
            except Exception as e:
                last = e
        raise ValueError(f"Could not fetch the sound: {last}")


def music_play_bytes(p, k):
    m = p.get("music") or {}
    res = m.get("results") or []
    if not 0 <= k < len(res):
        raise ValueError("Unknown track.")
    with tempfile.TemporaryDirectory() as td:
        return to_mp3_bytes(music_download(res[k]["url"], Path(td)), seconds=75)


def mix_signature(p):
    return [r.get("pick") and r["pick"]["id"] for r in p.get("sfx", []) if "key" in r] + \
           [((p.get("music") or {}).get("pick") or {}).get("url")]


SFX_PICK_SYSTEM = """You choose sound effects for a short vertical video. For each request you get the candidates that the
library search found, with their lengths. Pick the NICEST candidate that is the right kind of sound for the moment described:
clean, crisp, punchy, satisfying, the kind used in good YouTube edits. Prefer sounds that are short and to the point for quick
moments (a pop, a click, a shutter, a hit); a longer sound is fine for a riser, a swell or a long move (Clipper ducks it under
the voice if it runs into the next line). Never a voice, music or a long busy recording unless asked. Answer with JSON
only: {"picks": [{"id": "<request id>", "pick": <candidate number>, "why": "<a few words>"}]}"""


def sfx_pick_project(p, only=None):
    """Search the library for every request, then one Groq call picks among the candidates (best match without Groq)."""
    with SFX_PICK_LOCK:
        p["sfx"] = [r for r in p.get("sfx", []) if "key" in r]
        rows = [r for r in p.get("sfx", []) if (only is None and r["state"] != "picked") or (only and r["key"] in only)]
        if not rows:
            p["sfx_state"] = "done"
            return
        p.update(sfx_state="working", sfx_message="Searching the library")
        lib = sfx_library()
        for r in rows:
            r["candidates"] = [sfx_public(s) for s in sfx_candidates(r)] if lib["sounds"] else []
            if not r["candidates"]:
                r.update(state="none", pick=None, error=lib["error"] or "nothing in the library fits this")
            else:
                r.update(state="picking", error="")
        ask = [r for r in rows if r["state"] == "picking" and len(r["candidates"]) > 1]
        for r in rows:
            if r["state"] == "picking" and len(r["candidates"]) == 1:
                r.update(state="picked", pick=r["candidates"][0], pick_why="the only match")
        picks, note = {}, ""
        if ask:
            p["sfx_message"] = f"Groq is choosing {len(ask)} sound{'s' if len(ask) > 1 else ''}"
            lines = []
            for r in ask:
                lines.append(f'Request "{r["key"]}": {r["search"]}' + (f' ({r["category"]})' if r["category"] else "")
                             + (f'. Used for: {r["why"]}' if r["why"] else ""))
                for i, c in enumerate(r["candidates"], 1):
                    lines.append(f'  {i}. {c["name"]} | {c["cat"]} | {c["dur"] if c["dur"] is not None else "?"} s'
                                 + (" (fits)" if r["length"] and c["dur"] is not None and c["dur"] <= sfx_window(r["length"]) else
                                    " (long)" if r["length"] and c["dur"] is not None else "") + ' | '
                                 f'tags: {", ".join(c["tags"][:8])} | pack: {c["pack"]}')
            for attempt in range(3):
                try:
                    d = groq_request([{"role": "system", "content": SFX_PICK_SYSTEM}, {"role": "user", "content": "\n".join(lines)}])
                    text = d["choices"][0]["message"]["content"]
                    for x in json.loads(strip_fences(text)).get("picks", []):
                        picks[str(x.get("id"))] = (int(x.get("pick", 1)), str(x.get("why", ""))[:120])
                    note = ""
                    break
                except GroqError as e:
                    note = f"Groq: {e}"
                    if e.code == 429 and attempt < 2:
                        p["sfx_message"] = f"Groq rate limit: waiting {int((e.retry or 10) + 1)} s"
                        time.sleep(min(90, (e.retry or 10) + 1))
                        continue
                    break
                except (KeyError, ValueError, TypeError) as e:
                    note = f"Groq answered oddly ({e})"
        for r in ask:
            k, why = picks.get(r["key"], (1, ""))
            k = k if 1 <= k <= len(r["candidates"]) else 1
            k2 = sfx_length_rule(r["candidates"], k - 1, r.get("length")) + 1
            if k2 != k:
                why = (why + "; " if why else "") + "one that fits the length better"
                k = k2
            r.update(state="picked", pick=r["candidates"][k - 1],
                     pick_why=why or ("best search match" + (f" ({note})" if note else "")))
        with STATE_LOCK:
            p.update(sfx_state="done", sfx_message=note)
            queue_render_if_ready(p)
            save_state()


def sfx_choose(p, key, sid):
    r = next((x for x in p.get("sfx", []) if x["key"] == key), None)
    s = sfx_find(sid)
    if not r or not s:
        raise ValueError("Unknown sound.")
    r.update(pick=sfx_public(s), pick_why="chosen by you", state="picked", error="")


def sfx_download_all(p, folder, on_row=None):
    """The picked sounds into <project>/sfx_files (deleted again after the mix). Returns {key: path}."""
    folder.mkdir(parents=True, exist_ok=True)
    out = {}
    for r in p.get("sfx", []):
        s = r.get("pick") and sfx_find(r["pick"]["id"])
        if not s:
            continue
        ext = "." + (s["url"].split("?")[0].rsplit(".", 1)[-1].lower() or "mp3")
        path = folder / f"{r['key']}{ext}"
        r.update(dl=0, dl_state="working")
        try:
            req = urllib.request.Request(s["url"], headers={**HEADERS_IMG, "Referer": "https://colors.et/sounds"})
            with urllib.request.urlopen(req, timeout=30) as resp:
                total, got, chunks = int(resp.headers.get("Content-Length") or 0), 0, []
                while chunk := resp.read(65536):
                    chunks.append(chunk)
                    got += len(chunk)
                    if total:
                        r["dl"] = int(got / total * 100)
                    if got > 60 * 1024 * 1024:
                        raise ValueError("too big")
            path.write_bytes(b"".join(chunks))
            out[r["key"]] = path
            r.update(dl=100, dl_state="done", error="")
        except Exception as e:
            if s.get("preview") and s["preview"] != s["url"]:     # the original failed: the preview mp3 is fine for a mix
                try:
                    with urllib.request.urlopen(urllib.request.Request(s["preview"], headers=HEADERS_IMG), timeout=30) as resp:
                        path = folder / f"{r['key']}.mp3"
                        path.write_bytes(resp.read(60 * 1024 * 1024))
                    out[r["key"]] = path
                    r.update(dl=100, dl_state="done", error="")
                    continue
                except Exception:
                    pass
            r.update(dl_state="failed", error=f"download failed: {e}"[:160])
    return out


def sfx_peak(path):
    """Peak level of a sound in dB (so quiet and loud files land at the same level before your sliders)."""
    try:
        r = subprocess.run([FFMPEG or "ffmpeg", "-hide_banner", "-nostats", "-i", str(path), "-af", "volumedetect", "-f", "null", "-"],
                           capture_output=True, timeout=60)
        m = re.search(r"max_volume:\s*(-?[\d.]+) dB", r.stderr.decode(errors="replace"))
        return float(m.group(1)) if m else 0.0
    except (OSError, subprocess.TimeoutExpired):
        return 0.0


def media_seconds(path):
    try:
        r = subprocess.run([FFPROBE or "ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "csv=p=0", str(path)],
                           capture_output=True, timeout=60)
        return float(r.stdout.decode().strip() or 0)
    except (OSError, ValueError, subprocess.TimeoutExpired):
        return 0.0


SPILL_MAX = 3.0      # a sound may run this long past the start of the next line (ducked under the voice) before it fades out


def line_end_after(timing, t):
    """When the transcript line that is playing at t is over: the start of the next sentence."""
    for s in timing.get("sentences") or []:
        if float(s["s"]) > t + 0.05:
            return float(s["s"])
    return float(timing.get("duration") or 0) or None


def lowpass_env(spans, ramp=0.35):
    """A volume expression that is 1 inside the dramatic spans and 0 outside, with smooth ramps in and out."""
    parts = [f"clip((t-{s - ramp:.3f})/{ramp},0,1)*clip(({e + ramp:.3f}-t)/{ramp},0,1)" for s, e in spans]
    return "min(1," + "+".join(parts) + ")" if parts else "0"


def mix_project(p):
    """final.mp4 = the silent animation + the voice + the sound effects (faded where they run into the next line) + the
    music (looped if short, ducked under the voice, slow fade-out) with a low-pass on the dramatic lines.
    The sounds and the music are downloaded into the project for this mix only, and deleted afterwards."""
    folder = proj_dir(p)
    video, voice, final = folder / "video.mp4", folder / "voice.mp3", folder / "final.mp4"
    cues = []
    for name in ("sfx_cues.json", "director_cues.json"):     # self.sfx calls in scene.py, and the Groq Director's plan
        try:
            cues += json.loads((folder / name).read_text(encoding="utf-8"))
        except (OSError, ValueError):
            pass
    cues.sort(key=lambda x: float(x.get("t", 0)))
    try:
        timing = json.loads((folder / "timing.json").read_text(encoding="utf-8"))
    except (OSError, ValueError):
        timing = {}
    vlen = media_seconds(video) or float(timing.get("duration") or 60)
    tmp = folder / "sfx_files"
    shutil.rmtree(tmp, ignore_errors=True)
    files, music_file, faded, ducked, spill = {}, None, 0, 0, []
    try:
        files = sfx_download_all(p, tmp) if cues else {}
        m = p.get("music") or {}
        if m.get("pick") and p.get("music_volume", 15) > 0:
            try:
                m["message"] = "Downloading the track"
                music_file = music_download(m["pick"]["url"], tmp / "music")
                m["message"] = ""
            except Exception as e:
                m.update(message="", error=f"music download failed: {e}"[:300])
        master = max(0, min(100, float(p.get("sfx_volume", 25)))) / 100
        gains = p.get("sfx_gain") or {}
        args = ["-i", str(video), "-i", str(voice)]
        graph, bed, used, missing, k = ["[1:a]aresample=48000,aformat=channel_layouts=stereo[vo]"], [], 0, set(), 2
        for cue in cues[:80]:
            key = str(cue.get("id", ""))
            path = files.get(key)
            if not path:
                missing.add(key)
                continue
            g = master * max(0, min(200, float(gains.get(key, 100)))) / 100 * float(cue.get("gain", 1) or 1)
            if g <= 0.001:
                continue
            g *= min(4.0, 10 ** ((-6 - sfx_peak(path)) / 20))     # every sound peaks at -6 dB before the sliders
            t = max(0.0, float(cue.get("t", 0)))
            chain = f"aresample=48000,aformat=channel_layouts=stereo,volume={g:.4f}"
            end = line_end_after(timing, t)
            dur = media_seconds(path)
            spills = bool(end and dur and t + dur > end + 0.25)
            if spills:      # it runs into the next line: it goes on a bus that ducks under the voice (see below)
                ducked += 1
                if t + dur > end + SPILL_MAX:                   # and if it would go on for long, it fades out smoothly
                    keep = end + SPILL_MAX - t
                    chain += f",afade=t=out:st={keep - 1.0:.3f}:d=1.0:curve=qsin,atrim=0:{keep:.3f}"
                    faded += 1
            ms = int(t * 1000)
            args += ["-i", str(path)]
            if spills:      # its own line plays as is; from the next line on, a short crossfade hands it to the ducked bus
                cut = max(0.05, end - t)
                ramp = f"clip((t-{cut:.3f})/0.15,0,1)"
                graph.append(f"[{k}:a]{chain},asplit=2[h{used}][s{used}]")
                graph.append(f"[h{used}]volume='1-{ramp}':eval=frame,adelay={ms}|{ms}[c{used}]")
                graph.append(f"[s{used}]volume='{ramp}':eval=frame,adelay={ms}|{ms}[t{used}]")
                bed.append(f"[c{used}]")
                spill.append(f"[t{used}]")
            else:
                graph.append(f"[{k}:a]{chain},adelay={ms}|{ms}[c{used}]")
                bed.append(f"[c{used}]")
            used += 1
            k += 1
        voice_label = "[vo]"
        sc_need = (1 if spill else 0) + (1 if music_file and p.get("music_duck", True) else 0)
        if sc_need:       # copies of the voice that drive the ducking ("voice curve": sounds dip while words are spoken)
            graph.append(f"[vo]asplit={sc_need + 1}[vo2]" + "".join(f"[vsc{i}]" for i in range(sc_need)))
            voice_label = "[vo2]"
        sc_i = 0
        if spill:
            graph.append((f"{''.join(spill)}amix=inputs={len(spill)}:duration=longest:normalize=0" if len(spill) > 1 else f"{spill[0]}anull")
                         + "[spraw]")
            graph.append(f"[spraw][vsc{sc_i}]sidechaincompress=threshold=0.02:ratio=8:attack=30:release=450:knee=4[spd]")
            sc_i += 1
            bed.append("[spd]")
        if music_file:
            mv = max(0, min(100, float(p.get("music_volume", 15)))) / 100
            fade_out = max(1.0, min(20.0, float(p.get("music_fade", 6))))
            g = mv * min(4.0, 10 ** ((-3 - sfx_peak(music_file)) / 20))
            args += ["-stream_loop", "-1", "-i", str(music_file)]
            mchain = (f"[{k}:a]aresample=48000,aformat=channel_layouts=stereo,atrim=0:{vlen:.3f},asetpts=N/SR/TB,volume={g:.4f},"
                      f"afade=t=in:d=1.5,afade=t=out:st={max(0.0, vlen - fade_out):.3f}:d={fade_out:.3f}:curve=qsin")
            k += 1
            if p.get("music_duck", True) and sc_i < sc_need:   # the music dips a little whenever the voice speaks
                graph.append(mchain + "[mraw]")
                graph.append(f"[mraw][vsc{sc_i}]sidechaincompress=threshold=0.04:ratio=3:attack=80:release=600:makeup=1[mus]")
                sc_i += 1
            else:
                graph.append(mchain + "[mus]")
            bed.insert(0, "[mus]")
        if bed:
            graph.append(f"{''.join(bed)}amix=inputs={len(bed)}:duration=longest:normalize=0[bed]" if len(bed) > 1 else f"{bed[0]}anull[bed]")
            lp = p.get("lowpass") or {}
            spans = [(float(x["s"]), float(x["e"])) for x in lp.get("spans", []) if x.get("on") and x.get("s") is not None]
            if lp.get("on", True) and spans:                    # dramatic lines: music and sounds go muffled, the voice stays clear
                cut = max(150, min(4000, int(lp.get("cutoff", 500))))
                env = lowpass_env(spans)
                graph.append("[bed]asplit=2[bd][bw]")
                graph.append(f"[bw]lowpass=f={cut},lowpass=f={cut},volume='{env}':eval=frame[bw2]")
                graph.append(f"[bd]volume='1-{env}':eval=frame[bd2]")
                graph.append("[bd2][bw2]amix=inputs=2:normalize=0[bed]".replace("[bed]", "[bedlp]"))
                bedl = "[bedlp]"
            else:
                bedl = "[bed]"
            graph.append(f"{voice_label}{bedl}amix=inputs=2:duration=longest:normalize=0,alimiter=limit=0.95[mix]")
            out = str(final) + ".part.mp4"
            run_ffmpeg(args + ["-filter_complex", ";".join(graph), "-map", "0:v:0", "-map", "[mix]", "-c:v", "copy",
                               "-c:a", "aac", "-b:a", "192k", "-t", f"{max(vlen, float(timing.get('duration') or 0)):.3f}",
                               "-movflags", "+faststart", out])
        else:
            out = str(final) + ".part.mp4"
            run_ffmpeg(["-i", str(video), "-i", str(voice), "-map", "0:v:0", "-map", "1:a:0", "-c:v", "copy",
                        "-c:a", "aac", "-b:a", "192k", "-movflags", "+faststart", out])
        Path(out).replace(final)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)       # sounds and music are kept only for the length of a mix
    ready = ANIM_DIR / "ready" / safe_name(p["slot"], 40)
    ready.mkdir(parents=True, exist_ok=True)
    dest = ready / f"{safe_name(p['title'], 70)} {p['id']}.mp4"
    dest.unlink(missing_ok=True)
    link_or_copy(final, dest)
    credits = sorted({r["pick"]["credit"] for r in p.get("sfx", []) if r.get("pick") and r.get("key") in files
                      and r["pick"].get("credit_required") and r["pick"].get("credit")})
    m = p.get("music") or {}
    if music_file and m.get("pick"):
        credits.append(f'Music: "{m["pick"]["title"]}" by {m["pick"]["uploader"]} ({m["pick"]["url"]})')
    cred = dest.with_suffix(".credits.txt")
    if credits:
        cred.write_text("Credits:\n" + "\n".join(credits) + "\n", encoding="utf-8")
    else:
        cred.unlink(missing_ok=True)
    p["sfx_mixed"] = mix_signature(p)
    p.update(sfx_cues=len(cues), sfx_used=used, sfx_faded=faded, sfx_ducked=ducked, sfx_credits=credits, sfx_missing=sorted(missing),
             music_used=bool(music_file), sfx_counts=dict(collections.Counter(str(x.get("id", "")) for x in cues)),
             mix_v=int(p.get("mix_v", 0)) + 1)


def sfx_lib_summary():
    lib = sfx_library()
    return {"count": len(lib["sounds"]), "cats": lib["cats"], "error": lib["error"], "file": str(SFX_LIBRARY)}


def sfx_search(q, cat="", limit=40):
    words = sfx_words(q)
    out = []
    for s in sfx_library()["sounds"]:
        if cat and s["cat"] != cat:
            continue
        hay = s["_name"] | s["_tags"] | s["_pack"]
        if all(any(h.startswith(w) for h in hay) for w in words):
            out.append(sfx_public(s))
            if len(out) >= limit:
                break
    return out


def sfx_prompt():
    lib = sfx_library()
    if not lib["sounds"]:
        cats = ""
    else:
        cats = ", ".join(f"{c} ({n})" for c, n in lib["cats"].items() if n)
    head = f"""3. sfx.json: the sound effects, the background music and the dramatic lines, described, not chosen: Clipper searches
its sound library{f" of {len(lib['sounds'])} sounds (categories with counts: {cats})" if cats else ""} and SoundCloud, and picks.
{{"clipper_project": "{{ID}}",
 "sfx": [
  {{"id": "whoosh1", "search": "soft whoosh swoosh air", "category": "Whoosh", "why": "the circle grows to fill the screen"}},
  {{"id": "shutter1", "search": "camera shutter click", "category": "Foley", "why": "the founder's photo cuts in"}},
  {{"id": "pop1", "search": "ui pop click bubble", "category": "UI", "why": "each badge landing"}},
  {{"id": "tick1", "search": "tick click counter", "category": "UI", "why": "the year counter rolling"}}
 ],
 "music": {{"genre": "lofi hip hop", "mood": "curious, warm, slowly building", "search": ["lofi chill instrumental beat", "calm curious piano instrumental"],
           "titles": []}},
 "lowpass": ["the exact words of a dramatic line from the script", "another key line, word for word"]
}}"""
    rules = """- sfx search: 2 to 5 plain words a library would tag the sound with (whoosh, swoosh, click, pop, shutter, typing, keyboard,
  impact, punch, cash register, coin, riser, swell, glass, paper, tick, ding, slide...). No length: describe the sound and the
  moment, Clipper picks it and handles a sound that runs on (it ducks it under the voice).
- In scene.py play a request with self.sfx("whoosh1") at the moment it should be heard (the current animation time, or
  t=when("word")). The same id can play several times. Layer two ids at the same moment only when two things really happen at once.
- Give the animation its sounds: go through scene.py and give a sound to every animation that moves something noticeable. A
  whoosh whenever a shape scales up or zooms in (a circle growing to fill the screen, a zoom-through, a grow transition) and on fast
  moves, pushes and slides. A camera shutter click whenever a layer hard-cuts in with no animation (a photo of a person, a
  screenshot, a picture that just appears). A pop or click when a label, badge, icon or number lands; soft ticks while a counter
  rolls; a swipe or flip sound on flip transitions; typing under text that types on; a riser before a payoff and one impact on
  the single biggest reveal; a ding or chime when a list item or a check mark appears.
- Usually 6 to 14 different requests, played 10 to 25 times in a minute. Still not under every word, and never two at once unless
  two things really happen at once. No voices and no music in sfx (the narration carries the video).
- music: the background track. genre and mood in plain words, and 2 or 3 SoundCloud search phrases that would find an instrumental
  track (no vocals) that fits the story and sits under a voice; titles: exact track names only if you know a fitting one. Clipper
  plays it quietly, dips it under the voice and fades it out slowly at the end.
- lowpass: 1 to 4 lines of the script that are dramatic or the most important, copied word for word from the timing data. While
  they are spoken the music and sounds go muffled (a low-pass filter) so the words hit harder. Keep them rare."""
    if not lib["sounds"]:
        rules = rules.replace("- sfx search:", "- (No sound library here: leave sfx empty.) sfx search:")
    return head + "\n" + rules


def run_mix(p):
    try:
        mix_project(p)
        with STATE_LOCK:
            p.update(mix_state="done", mix_error="")
            save_state()
    except Exception as e:
        with STATE_LOCK:
            p.update(mix_state="failed", mix_error=str(e)[:300])
            save_state()


# ------------------------------------------------ workers, controls, overview

def anim_worker(stage):
    runner, field = {"voice": (run_voice, "voice_state"), "images": (run_images, "images_state"),
                     "render": (run_render, "render_state")}[stage]
    while True:
        ANIM_WAKES[stage].clear()
        with STATE_LOCK:
            p = next((x for x in anim_data()["projects"] if x.get(field) == "queued"), None)
            if p:
                p[field] = "working"
                gen = CANCEL["gen"]
        if p:
            try:
                runner(p, gen)
            except Exception as e:
                log(f"animator {stage}:", e)
        else:
            ANIM_WAKES[stage].wait(5)


def anim_action(body):
    """Buttons on the Animator page: redo a step, stop a project, remove it."""
    act, pid = str(body.get("action", "")), str(body.get("id", ""))
    with STATE_LOCK:
        p = anim_find(pid)
        if act == "voice":
            if p["voice_state"] == "working":
                raise ValueError("The voice is being made right now.")
            p.update(voice_state="queued", voice_progress=0, voice_error="")
        elif act == "images":
            if not p["images"]:
                raise ValueError("Paste images.json first.")
            if p["images_state"] == "working" or p["render_state"] == "working":
                raise ValueError("The pictures are being fetched, or it is rendering, right now.")
            for im in p["images"]:
                if body.get("all"):
                    im.update(state="queued", error="", progress=0, raw="")
                elif im.get("state") == "failed":
                    im.update(state="downloaded" if im.get("raw") else "queued", error="", progress=0, why=[])
            p.update(images_state="queued", images_progress=0, images_error="", render_state="")
        elif act == "director_fonts":   # Groq chooses the cursive words again, then it renders
            if p["render_state"] == "working":
                raise ValueError("It is rendering right now.")
            director(p).setdefault("fonts", {}).pop("cursive", None)
            if p["render_state"] in ("done", "failed"):
                p["render_state"] = ""
            start_director_fonts(p)
        elif act == "fonts_shuffle":    # the randomizer deals the fonts again, then it renders
            if p["render_state"] == "working":
                raise ValueError("It is rendering right now.")
            director(p).setdefault("fonts", {})["seed"] = random.randint(1, 10 ** 6)
            p.update(render_state="queued", render_progress=0, render_error="", hold_render=False)
        elif act == "director_sound":   # Groq plans the sounds, music and dips again
            if p["render_state"] != "done":
                raise ValueError("Render the video first: the plan follows its animation.")
            start_director_sound(p)
        elif act == "groq_fix":   # ask Groq (again) to fix the crash
            if p["render_state"] != "failed":
                raise ValueError("The render has not crashed.")
            if not groq_key():
                raise ValueError("No GROQ_API_KEY in grok_key.txt.")
            if (p.get("gfix") or {}).get("state") == "working":
                raise ValueError("Groq is fixing it right now.")
            p["gfix_rounds"] = 0
            p["gfix"] = {k: v for k, v in (p.get("gfix") or {}).items() if k == "first_log"}
            p["gfix"].update(state="working", message="Groq is reading the error")
            threading.Thread(target=groq_fix_scene, args=(p,), daemon=True).start()
        elif act == "scene_original":   # undo Groq's fixes: Claude's scene.py back, and render it
            orig = proj_dir(p) / "scene.claude.py"
            if not orig.is_file():
                raise ValueError("There is no Claude original to go back to.")
            if p["render_state"] == "working":
                raise ValueError("It is rendering right now.")
            shutil.copy2(orig, proj_dir(p) / "scene.py")
            p.update(gfix_rounds=GROQ_FIX_ROUNDS, render_state="queued", render_progress=0, render_error="")
            p["gfix"] = dict(p.get("gfix") or {}, result="gave_up", state="reverted")
        elif act == "research":   # the picture viewer: reject this picture and fetch a different one (cut out if needed)
            if p["images_state"] == "working" or p["render_state"] == "working":
                raise ValueError("The pictures are being fetched, or it is rendering, right now.")
            im = next((i for i in p["images"] if i["name"] == body.get("name")), None)
            if not im:
                raise ValueError("Picture not found.")
            if im.get("url"):
                im["rejected"] = ((im.get("rejected") or []) + [im["url"]])[-60:]
            im.update(state="queued", raw="", error="", progress=0, why=[], message="")
            p.update(images_state="queued", images_progress=0, images_error="", hold_render=True)
        elif act == "cut":   # flip one picture's background decision, then cut it (or keep it whole) again
            if p["images_state"] == "working" or p["render_state"] == "working":
                raise ValueError("The pictures are being fetched, or it is rendering, right now.")
            im = next((i for i in p["images"] if i["name"] == body.get("name")), None)
            if not im:
                raise ValueError("Picture not found.")
            im.update(cutout=not im.get("cutout"), state="downloaded" if im.get("raw") else "queued", error="", progress=0)
            if body.get("hold"):      # from the viewer: wait for Re-render
                p.update(images_state="queued", images_progress=0, images_error="", hold_render=True)
            else:
                p.update(images_state="queued", images_progress=0, images_error="", render_state="")
        elif act == "mix":   # the sound levels changed: remix the sounds under the voice, no new render
            if p["render_state"] == "working" or p.get("mix_state") == "working":
                raise ValueError("It is rendering or mixing right now.")
            if not (proj_dir(p) / "video.mp4").is_file():
                raise ValueError("Render the video first (videos rendered before this update need one new render).")
            if "volume" in body:
                p["sfx_volume"] = max(0, min(100, int(float(body["volume"]))))
            g = body.get("gains")
            if isinstance(g, dict):
                p["sfx_gain"] = {str(k): max(0, min(200, int(float(v)))) for k, v in g.items()}
            if "music_volume" in body:
                p["music_volume"] = max(0, min(100, int(float(body["music_volume"]))))
            if "music_fade" in body:
                p["music_fade"] = max(1, min(20, float(body["music_fade"])))
            if "music_duck" in body:
                p["music_duck"] = bool(body["music_duck"])
            lpb = body.get("lowpass")
            if isinstance(lpb, dict) and p.get("lowpass"):
                p["lowpass"]["on"] = bool(lpb.get("on", True))
                p["lowpass"]["cutoff"] = max(150, min(4000, int(float(lpb.get("cutoff", 500)))))
                flags = lpb.get("spans") or []
                for i, x in enumerate(p["lowpass"]["spans"]):
                    if i < len(flags) and x.get("s") is not None:
                        x["on"] = bool(flags[i])
            p.update(mix_state="working", mix_error="")
            threading.Thread(target=run_mix, args=(p,), daemon=True).start()
        elif act == "sfx_pick":   # search and let Groq choose again (all requests, or one: key)
            if p.get("sfx_state") == "working":
                raise ValueError("Sounds are being picked right now.")
            keys = [str(body["key"])] if body.get("key") else [r["key"] for r in p.get("sfx", [])]
            for r in p.get("sfx", []):
                if r["key"] in keys:
                    r.update(state="queued", pick=None)
            p["sfx_state"] = "working"
            threading.Thread(target=sfx_pick_project, args=(p, keys), daemon=True).start()
        elif act == "music_pick":   # search SoundCloud and let Groq choose again
            if not (p.get("music") or {}).get("brief"):
                raise ValueError("No music brief: Claude adds one in sfx.json.")
            p["music"].update(state="queued", pick=None)
            threading.Thread(target=music_pick_project, args=(p,), daemon=True).start()
        elif act == "music_choose":
            res = (p.get("music") or {}).get("results") or []
            k = int(body.get("k", -1))
            if not 0 <= k < len(res):
                raise ValueError("Unknown track.")
            p["music"].update(pick=res[k], why="chosen by you")
        elif act == "sfx_choose":  # you chose another candidate yourself
            sfx_choose(p, str(body.get("key", "")), str(body.get("sid", "")))
        elif act == "render":
            if not (proj_dir(p) / "scene.py").is_file():
                raise ValueError("Paste scene.py first.")
            if not images_ready(p):
                raise ValueError("The pictures are not ready yet.")
            p.update(render_state="queued", render_progress=0, render_error="", hold_render=False)
        elif act == "stop":
            tokens = {ACTIVE.get((pid, s)) for s in ("voice", "images", "render")} - {None}
            for f in ("voice", "images", "render"):
                if p[f + "_state"] in ("queued", "working"):
                    p.update({f + "_state": "", f + "_progress": 0, f + "_error": "Stopped."})
            reset_images(p)
            STOPPED.update(tokens)
            kill_jobs(tokens)
        elif act == "remove":
            if any(p[f + "_state"] == "working" for f in ("voice", "images", "render")):
                raise ValueError("Stop it first.")
            anim_data()["projects"].remove(p)
            folder = proj_dir(p)
            if ANIM_DIR.resolve() in folder.resolve().parents:
                shutil.rmtree(folder, ignore_errors=True)
        else:
            raise ValueError("Unknown action.")
        save_state()
    anim_wake()
    return {"ok": True}


# ------------------------------------------------ Downloads watcher (runs on the computer Claude's files land on)

WATCH = {"host": "", "folder": "", "last": 0.0, "scanned": 0, "checked": 0, "grabs": collections.deque(maxlen=40)}


def watch_beat(body):
    WATCH.update(host=str(body.get("host", ""))[:60], folder=str(body.get("folder", ""))[:200], last=time.time(),
                 scanned=int(body.get("scanned", 0) or 0), checked=int(body.get("checked", 0) or 0))
    with STATE_LOCK:
        waiting = [{"id": p["id"], "title": p["title"]} for p in anim_data()["projects"]
                   if p["voice_state"] == "done" and p["render_state"] != "done"
                   and not ((proj_dir(p) / "scene.py").is_file() and (proj_dir(p) / "images.json").is_file())]
    return {"ok": True, "waiting": waiting[:30]}


def drop_file(body):
    """A file the watcher found: routed to its project by the id Claude wrote into it. 409 = busy, try again."""
    name, content = str(body.get("name", ""))[:120], str(body.get("content", ""))
    is_json = name.lower().endswith(".json") or content.lstrip().startswith("{")
    pid = file_project(content, is_json)
    grab = {"at": time.time(), "file": name, "id": pid, "title": "", "ok": False, "message": ""}
    try:
        if not pid:
            raise ValueError("no clipper-project id in it")
        with STATE_LOCK:
            p = anim_find(pid)
            grab["title"] = p["title"]
            busy = p["render_state"] == "working" or (is_json and p["images_state"] == "working")
        if busy:
            grab["message"] = "busy"
            return 409, {"retry": True, "error": "busy"}
        if is_json and '"sfx"' in content and '"images"' not in content:
            r = save_sfx_json({"id": pid, "json": content})
            grab["message"] = f"sfx.json: {r['sfx']} sounds to pick"
        elif is_json:
            r = save_images({"id": pid, "json": content})
            grab["message"] = f"images.json: {r['images']} pictures, {r['cutouts']} cut out"
        else:
            r = save_scene({"id": pid, "code": content})
            grab["message"] = "scene.py saved" + (r.get("note") or "")
        grab["ok"] = True
        notify(f"Grabbed {name}", f"{grab['title']}: {grab['message']}", tg=False)
        return 200, {"ok": True, "title": grab["title"], "message": grab["message"]}
    except ValueError as e:
        grab["message"] = str(e)[:300]
        return 400, {"error": grab["message"]}
    finally:
        if grab["message"] != "busy":
            WATCH["grabs"].appendleft(grab)


WATCHER_PY = r'''#!/usr/bin/env python3
"""Clipper Downloads watcher. Run it on the computer where Claude's files download (your Mac):

    python3 clipper_watch.py http://SERVER:8899            (watches ~/Downloads)
    python3 clipper_watch.py http://SERVER:8899 ~/Desktop  (another folder)

Every 2 seconds it looks for .py and .json files that carry a Clipper project id (Claude writes
"# clipper-project: <id>" in scene.py and "clipper_project" in images.json), sends them to Clipper,
and moves each one it sent into Downloads/clipper-grabbed so the folder stays tidy. Stop it with Ctrl+C.
"""
import functools, json, os, re, shutil, socket, sys, time, urllib.error, urllib.request
from pathlib import Path

SERVER = (sys.argv[1] if len(sys.argv) > 1 else os.environ.get("CLIPPER_URL", "http://127.0.0.1:8899")).rstrip("/")
FOLDER = Path(sys.argv[2]).expanduser() if len(sys.argv) > 2 else Path.home() / "Downloads"
DONE = FOLDER / "clipper-grabbed"
print = functools.partial(print, flush=True)
MARK = re.compile(r"clipper-project:\s*([0-9a-f]{6,32})")


def post(path, body):
    req = urllib.request.Request(SERVER + path, json.dumps(body).encode(), {"Content-Type": "application/json", "X-Clipper": "1"})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.status, json.loads(r.read() or b"{}")
    except urllib.error.HTTPError as e:
        try:
            return e.code, json.loads(e.read() or b"{}")
        except ValueError:
            return e.code, {}


def project_of(path, text):
    if path.suffix.lower() == ".json":
        try:
            d = json.loads(text)
            return str(d.get("clipper_project", "")) if isinstance(d, dict) else ""
        except ValueError:
            return ""
    m = MARK.search(text[:3000])
    return m.group(1) if m else ""


def main():
    if not FOLDER.is_dir():
        sys.exit(f"No folder {FOLDER}")
    print(f"Watching {FOLDER} for Clipper files, sending to {SERVER}  (Ctrl+C to stop)")
    seen, checked, beat = {}, 0, 0.0
    while True:
        try:
            files = [f for f in FOLDER.iterdir() if f.is_file() and f.suffix.lower() in (".py", ".json")]
        except PermissionError:
            sys.exit("macOS blocked access to the folder: System Settings > Privacy & Security > Files and Folders "
                     "(or Full Disk Access) > allow Terminal, then run this again.")
        for f in files:
            try:
                st = f.stat()
            except OSError:
                continue
            key = (st.st_mtime, st.st_size)
            if seen.get(f) == key or time.time() - st.st_mtime < 1.0 or st.st_size > 2_000_000:
                continue
            seen[f] = key
            checked += 1
            try:
                text = f.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
            pid = project_of(f, text)
            if not pid:
                continue
            code, d = post("/api/anim/drop", {"name": f.name, "content": text})
            if code == 200:
                DONE.mkdir(exist_ok=True)
                dest = DONE / f.name
                n = 1
                while dest.exists():
                    dest = DONE / f"{f.stem} ({n}){f.suffix}"
                    n += 1
                shutil.move(str(f), str(dest))
                print(f"sent {f.name} -> {d.get('title', pid)}: {d.get('message', '')}")
            elif code == 409:
                seen.pop(f, None)   # the project is busy: try again on the next scan
            else:
                print(f"refused {f.name}: {d.get('error', code)}")
        if time.time() - beat > 4:
            beat = time.time()
            code, d = post("/api/anim/watch", {"host": socket.gethostname(), "folder": str(FOLDER),
                                                "scanned": len(files), "checked": checked})
            if code != 200:
                print(f"Clipper did not answer ({code}); is {SERVER} right?")
        time.sleep(2)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
'''


def reset_images(p):
    """Pictures caught mid-step go back a step (call with STATE_LOCK held)."""
    for i in p.get("images", []):
        if i.get("state") == "downloading":
            i.update(state="queued", progress=0, message="")
        elif i.get("state") == "cutting":
            i.update(state="downloaded", message="")


def anim_file(q):
    """A file of a project (voice, video, a picture), only from inside that project's folder."""
    with STATE_LOCK:
        p = dict(anim_find(str(q.get("id", ""))))
    folder = proj_dir(p).resolve()
    path = (folder / str(q.get("name", ""))).resolve()
    if folder not in path.parents or not path.is_file():
        raise ValueError("File not found.")
    return path


ANIM_PROBE = {"at": 0.0, "docker": "", "kokoro_up": False}


def anim_overview():
    """Everything the Animator page shows. Docker and Kokoro are asked at most every 5 seconds."""
    now = time.time()
    if now - ANIM_PROBE["at"] > 5 and DOCKER["state"] != "working" and KOKORO["state"] != "loading":
        ANIM_PROBE["at"] = now
        ANIM_PROBE["docker"] = docker_access()
        voices = kokoro_voices(1.5)
        ANIM_PROBE["kokoro_up"] = voices is not None
        if voices is not None:
            KOKORO["voices"] = voices or KOKORO["voices"]
            if DOCKER["state"] in ("idle", "failed"):
                DOCKER.update(state="ready", step="Running", progress=100, message="Kokoro is answering", error="")
        elif KOKORO["state"] == "ready":
            KOKORO.update(state="idle", progress=0, message="Kokoro stopped answering")
        if not ANIM_PROBE["docker"] and DOCKER["state"] in ("idle", "missing") and voices is None:
            try:
                st = docker_container_state()
                DOCKER["message"] = ("Container exists, stopped" if st and not st.get("Running") else
                                     "Container running, server loading" if st else "No container yet: Start creates it")
            except (OSError, ValueError):
                pass
    try:
        slots, formats = load_slots()
        slot_list = [{"slot": k, "name": v.get("name", k), "scopes": [{"id": s["id"], "name": s["name"]} for s in v["scopes"]],
                      "voice": v.get("voice", ""), "inspo": [f.name for f in inspo_files(k)],
                      "used": 0} for k, v in slots.items()]
        slot_err = ""
    except ValueError as e:
        slot_list, slot_err = [], str(e)
    with STATE_LOCK:
        a = anim_data()
        for s in slot_list:
            s["used"] = len(a["used"].get(s["slot"], []))
        projects = json.loads(json.dumps(sorted(a["projects"], key=lambda x: -x["created"])[:200]))
    for p in projects:
        p["has_scene"] = (Path(p["folder"]) / "scene.py").is_file()
        p["has_images_json"] = (Path(p["folder"]) / "images.json").is_file()
        p["has_sfx_json"] = (Path(p["folder"]) / "sfx.json").is_file()
        p["has_claude_scene"] = (Path(p["folder"]) / "scene.claude.py").is_file()
    return {"slots": slot_list, "slot_error": slot_err, "projects": projects, "docker": dict(DOCKER),
            "docker_access": ANIM_PROBE["docker"], "kokoro": {**KOKORO, "up": ANIM_PROBE["kokoro_up"]},
            "remit": {**REMIT, "url": REMIT_URL, "rembg": importlib.util.find_spec("rembg") is not None},
            "manim": manim_status(), "ddgs": importlib.util.find_spec("ddgs") is not None,
            "pil": importlib.util.find_spec("PIL") is not None, "jobs": dict(ANIM_JOB), "folder": str(ANIM_DIR),
            "fonts": [{k: g[k] for k in ("folder", "family", "role")} for g in font_book()[0]],
            "sfxlib": sfx_lib_summary(),
            "watch": {"host": WATCH["host"], "folder": WATCH["folder"], "ago": round(time.time() - WATCH["last"], 1) if WATCH["last"] else None,
                      "scanned": WATCH["scanned"], "checked": WATCH["checked"], "grabs": [dict(g, ago=round(time.time() - g["at"])) for g in list(WATCH["grabs"])[:15]]},
            "groq": {**{k: v for k, v in GROQ.items() if k != "stop"}, "key": bool(groq_key()),
                     "wait_left": max(0.0, round(GROQ["wait_until"] - time.time(), 1))},
            "image": KOKORO_IMAGE}


# ---------------------------------------------------------------- pipeline snapshot (the node view polls this)

def pipeline_status(q):
    since = int(q.get("log", 0) or 0)
    with STATE_LOCK:
        counts = collections.Counter(c["state"] for c in STATE["clips"])
        working = {
            "cut": sum(c["state"] == "working" for c in STATE["clips"]),
            "queued": counts.get("queued", 0),
            "analysis": sum(c.get("analysis_state") == "working" for c in STATE["clips"]),
            "reframe": sum(c.get("reframe_state") == "working" for c in STATE["clips"]),
            "download": sum(c["state"] == "working" and str(c.get("status", "")).startswith("Downloading")
                            for c in STATE["clips"]),
            "posted": sum(c.get("verdict") == "post" for c in STATE["clips"]),
        }
    return {"storage": storage_status(), "models": dict(MODELS), "vision": vision_status(),
            "net": {k: v for k, v in NET.items()}, "zip": dict(ZIPJOB), "asr": asr_status(),
            "subfind": dict(SUBFIND), "podpick": dict(PODPICK), "working": working,
            "showpick": {k: v for k, v in SHOWPICK.items() if k != "result"},
            "notes": [n for n in NOTES if n["seq"] > int(q.get("note", 0) or 0)], "note_seq": NOTE_SEQ[0],
            "telegram": {"on": bool(TG["token"]), "owner": bool(tg_owner())},
            "log": [list(x) for x in LOGS if x[0] > since][-120:]}


def migrate_storage():
    """Move what was saved in the old places (next to the script) into the drive folders, once, and point the saved
    podcast paths at their new home. Runs before the server starts."""
    if not ON_DRIVE:
        return
    with STATE_LOCK:
        old = dict(STATE.get("storage") or {})
    old.setdefault("renders", str(APP_DIR / "clips"))
    old.setdefault("zips", str(APP_DIR / "clips" / "zips"))
    old.setdefault("youtube", str(APP_DIR / "podcasts"))
    new = {"renders": str(CLIPS_DIR), "zips": str(ZIPS_DIR), "youtube": str(PODCAST_DIR)}
    for kind in ("zips", "youtube", "renders"):   # zips first: they sat inside the old renders folder
        src, dst = Path(old[kind]), Path(new[kind])
        if src == dst or not src.is_dir():
            continue
        dst.mkdir(parents=True, exist_ok=True)
        moved = 0
        for p in list(src.iterdir()):
            if kind == "renders" and p.is_dir():
                continue
            target = dst / p.name
            if target.exists():
                continue
            try:
                shutil.move(str(p), str(target))
                moved += 1
            except OSError as e:
                log(f"could not move {p}: {e}")
        if moved:
            log(f"Moved {moved} {kind} item{'s' if moved != 1 else ''} to {dst}")
    a, b = old["youtube"].rstrip(os.sep) + os.sep, new["youtube"].rstrip(os.sep) + os.sep

    def swap(p):
        return b + p[len(a):] if isinstance(p, str) and p.startswith(a) else p
    with STATE_LOCK:
        if a != b:
            for c in STATE["clips"]:
                c["file"] = swap(c["file"])
                if str(c.get("track", "")).startswith("srt:"):
                    c["track"] = "srt:" + swap(c["track"][4:])
            STATE["podcast_items"] = {swap(k): {**v, "path": swap(v.get("path")), "srt": swap(v.get("srt"))}
                                      for k, v in STATE.get("podcast_items", {}).items()}
            for ep in (STATE.get("podcasts") or {}).get("episodes", []):
                ep["path"], ep["srt"] = swap(ep.get("path")), swap(ep.get("srt"))
            STATE["episodes"] = {swap(k): v for k, v in STATE["episodes"].items()}
            for w in STATE.get("pod_pending", []):
                w["text"] = w["text"].replace(a, b)
        STATE["storage"] = new
        save_state()


# ---------------------------------------------------------------- site icon (also the intro animation)

ICON_JPG = base64.b64decode(
    "/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAUEBAQEAwUEBAQGBQUGCA0ICAcHCBALDAkNExAUExIQEhIUFx0ZFBYcFhISGiMaHB4fISEhFBkkJyQgJh0g"
    "ISD/2wBDAQUGBggHCA8ICA8gFRIVICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICAgICD/wAARCAFAAUADASIAAhEB"
    "AxEB/8QAHwAAAQUBAQEBAQEAAAAAAAAAAAECAwQFBgcICQoL/8QAtRAAAgEDAwIEAwUFBAQAAAF9AQIDAAQRBRIhMUEGE1FhByJxFDKBkaEII0KxwRVS"
    "0fAkM2JyggkKFhcYGRolJicoKSo0NTY3ODk6Q0RFRkdISUpTVFVWV1hZWmNkZWZnaGlqc3R1dnd4eXqDhIWGh4iJipKTlJWWl5iZmqKjpKWmp6ipqrKz"
    "tLW2t7i5usLDxMXGx8jJytLT1NXW19jZ2uHi4+Tl5ufo6erx8vP09fb3+Pn6/8QAHwEAAwEBAQEBAQEBAQAAAAAAAAECAwQFBgcICQoL/8QAtREAAgEC"
    "BAQDBAcFBAQAAQJ3AAECAxEEBSExBhJBUQdhcRMiMoEIFEKRobHBCSMzUvAVYnLRChYkNOEl8RcYGRomJygpKjU2Nzg5OkNERUZHSElKU1RVVldYWVpj"
    "ZGVmZ2hpanN0dXZ3eHl6goOEhYaHiImKkpOUlZaXmJmaoqOkpaanqKmqsrO0tba3uLm6wsPExcbHyMnK0tPU1dbX2Nna4uPk5ebn6Onq8vP09fb3+Pn6"
    "/9oADAMBAAIRAxEAPwD6go74ooxzXQQJijFKaQUAGPWgUtFIYnWlxRSmgQmKTFLg0mPemAtFFFABRxQOaKBhjNGKXtSd6ADAowKKKBhgUYpO9LQAuKMU"
    "h4GScCkO4L8vJ9zikhDscUm2g9OD+NHNJgLgelBAoo20XAMD0o70CiqAKTHvSg5HTFLU7MBMUnSjtiimAvWjFA6UUXATFHFFFMQUtGKB0pMAxRikzS5o"
    "2BiDNBODRSHk0XAXOaKMUcmmMKKBRj8aAAUuKM+1GalgGfWj6UntS9KYCd6KOd3tSZJJ+UjnA96YMXnGTRkUDpikACgAHjp60ALRkUhYKCxIAAyaUDqP"
    "f9KBCgUUmTvAPQjsKaXySFIJHJHfFKw7j+1JikyiqZCOoyfWlJwQAcfWmAdaKaAJIvmwwZRnbkDpS7wHAJAJOB70CF5z04pTzSDOMHrSbyVUqpGeu7jF"
    "RYY760hySBgbe5zRmjIztzzjOKq4CqpCgElvc0UmcGk3Ak8j5evtRuA7ApabuwQvJJGc44paQBzmjilpp457VQC0ZpKKQBSjFJRTEOpvalHNIRUjAUUU"
    "VQgoo4ooGFBNGRijFAB1FFFFJgFFL1pDSsAue1NDhkDDOCM88UEE4w2PpQQcAcn15600AHJYHORigE7jnG31zyDSA/Nt6HsD7elBBYnOQOmOnfrTJv1A"
    "KSd2evHJ4ozjarfe6Hb6496UAgDcdx9cYzTY8PBGw2njPHI/Ann8aYxcEsf3mzsNvU8e9AwwZexOOuf/ANVMkz1VFygJy/Azj17e9SEkKSrAc8E0vMBS"
    "A2M9iD+NIxOQuSgzgEd/amnYCPM55BBYcA545+tBkLBMblLY4I5xQFhVwGC7juHcnr/9enYI6VGzjbJghgMg4bG3joaAzK5yAcnIwD04pXHYkKAsr7eV"
    "zg0jEgEqgZvTOO/NNd87Qh9cH0pGBKsWcDnhumORSAfkHODzQelNJHmbSMN16djSMhBChtyNwytzgYP/ANbrTTHYeQ2OFDHtzilBDDKtkZx1pvCnAIB7"
    "An6UqsHXruwSCcbehpXFYEYFihI3rgkA5xnp/KlOSMYz2pEPHbPfHSg5IIfgex60+og3BZFXHUH9Mf404HPI45xzRjrjvQG9BntxSAPajgDAGKU0nWmA"
    "CjFLSUagJS4oozQwCgijFGaTASilxSU0MSjmlpc0wQ2lApSKQH0pIAo4xRRjik2ADpRRjNFPcBD94YIB6EkdqbuwGf5iPT/AUPIqttz83BwBkkH/APVT"
    "Tvber4weM5wenPFDAXaxZWI77h2KjHT370H5m8tlOPvYIwOD9c1AXVRJ5Z+6SGGcbiQOOMnOO9S71Rm/dgDOFJPJOefw/n+WRhYUFjcdTjgE7cDqfX3p"
    "OXkUkH5cfKcAA4PIOOTUcYQggLvGfm4wMZPduvTpQSTgF3Bz3BGTtOMEj25pgOkw7J80iHlSQCO2eD0zz156YpxKByFVtwJGSMc8dz6/0NRA5jjJXcgT"
    "JklY4Ax1Oep68/nSfLtkEf7t5CzHeueRj6Ajv1oE9yRiA67dynIBYr1+b7vI9c/hTCylF+VpASpBbuRkgZJ9RTDkssg+6GHy7yxz5nv7f4UxQiwxjjdx"
    "xksSNrYBPehFbllmfYoZMl852HcB8vUZxxkfjUpDbweO/JUnuPeqSzAWpYeUY9oDbOS42dgfpjnsKkQRyENvDkHnLZAPB6DocHP6d6Vg3JN/mblRiGUk"
    "cDJBxx174OaVwykuh3Hdwx6AZHAqF2WJVwJY22hFU9uOCVHH8sUPOn+tQSuuOgUDuAffIoHYsKxBIQgr16+5pCzMAoIB5Hp2OMe/SoFG8qfLQYcYLEk5"
    "DHj/AAz0J6UpkyJEKjlRyTgElTkZ49P/ANVIRJhgGbBZs5CuMA8L3xnHBqbcQ38R56n61UZ/LcfMi4DdQQB8q/n9aljyztt3ZLnqM9Gwfp7U9x27k2SM"
    "8jjoAMc0iHfGDwpK84OQD3qJCZAGGSMBtwPB6+v+eaB8mWZ9qrycjhflHc4+tLYVrk4LF87SACR9enNAJIyRjtUYzuIXIBJyVA68dz3/AApUbc3zYHGO"
    "ASOuOv8AShMCXr2pQc5zge3pUe9SAASc+/WlViT907T0Pr9R2o3EONGKDS9qaEJRRRQwFpvenUnepuMOKQ0uKQ00AdhSikpelDAKSlwKKYBSGnUh6VLA"
    "OtGPSgUUAQvnzj+8KqQPl3cE5PGPeoFaIQJv/doBhSucH5D364x+P41NIzediMDd8uSwJGMnP40wvGqOgBbaMFQDt+7nHHb61YEc3yxmQHaUBAwfmOcc"
    "g/eGPbrkU6R0U8RncJP9X9WA3nPbofT0pkpXEh2xoOcsqnkYX6e3r+lQ+Y7SO7KScspK5ICh+nHVuP8AHg0+gywHjCRpKAVwuBI27uR6cn+dRpnaFJQN"
    "8v3Djb8rfwtyR7H8+Kp+ZHBcxI80gKBdxQkDPIJ4HzZLfTI7HNPaWAbSrlCPLBb7uBtbBIHJyM8cinbUXQV5J/MdWlRLgje2wHaT5fAPc9OnXAqV5lUT"
    "7F8wjJKkYUfdyCDwTyDmqTzMiqBFGdi7SWBwx8oqc45xkY7/AJ8UktxseRUd2kjLDbtGxQQuM9voPf2qnG41qXRcCOQIyMzM+Mjr/rOMk9fy/HNRebM0"
    "ccysoZnGXCnDDD4GOpI46VUBWeeRPMU7Zcr8hTP70dT356njr0p6zQhiYWz919g4KnMg54GRnPHP0qXGxaaepYLQvLKCqoUAZsghnzGMc9vfnpnPerMU"
    "irICiEIJCvyYG3p0GPu9vwrOmnV4gkfmO5jJQAE7swjCnpkkevfPSpFuC86giPI8wEE5bGV4JI46rn9M1LiOzLEqxhAjKUj+bgKdrfIc5z1/x4pbiV3E"
    "i/NyxUkcKDuT8uOlU5JFNs0Y4UoygRhjtAh5xn734/XqKsXBjOWZ0yhKhg20Bd6YGee+Px9KLBbqKkkZ3OJQV4U7Wx/G/GDwPTn0x2oiZXiUnYdwBAky"
    "VA2MeB/TPTrUckjLexhnMe5kwr/9dHHIPPUj88D1qJrqZLdCFRmEYLAZxgxNwO7HIPpilYrS5oEjDsigAbhnIA+6n8OPmqRdqOG3FPm8sY4x+84GTz+H"
    "Q1mTyoiyojY6l9h2knbHxnGB+R68GpvPliuCZUKAP82Oymfr6/8A6+lJCcS+kpAiLtncACyn6+uD2oR9zhY183IyHY5wNmQcn/PP1qhDdpNsIPAZNgLb"
    "juIkBUj14Pb86sLKEADZUFNzgkgf6sHOMH8vb8y1ibFwn5yxyuzK5K+49aTcN2/Y2ehzn+9jqeKja4dWYyMCm5lBwB/EoA69eT9af5ilupB3ANjg/ex+"
    "XFJLqTqT7lJOTwOTSAYQBOgHGTUO9cgM6oSQflbrnP8AhT1A2ckthcMvHPHTFO9hOxL/AEpcUnbgY9vSlFO4hKKDS0mITtR160UtK4wppp1IaaASg0UZ"
    "FNgKM0UZpKVgHUnWijvSAO1HvS0nagCrcOizxghcll6kZ79j/SqQadoh8wK4XHGCw8s5x05z9KuzRhpwxPC7Tgcn+Lp3qg5xE67ZArDrzk/uj1OOfz4r"
    "RD0FvEKyOhI2sWb5lz12gjofrn68VA91FFK8eTIWLJtXJ2fvOQSSRz16Z4/Cq99IY2uJN6puRxgkMSAkeOCexJPbiqc5aW8/du8k28lUYLgBZACM4yPX"
    "jrz6VrCGgmya5vI3SKJg8jOsRjVEzIuX+ZvTjbjPPPNQPNFOpha884PgKqxA7jgjPy9MYIzjv71mX6ibypWn8xYiCUkfP3m5xnDEdPXjHTFNgurdGijW"
    "P96iowAdQyEAjGevT25/DNdkaXu3Rjz62Lkt6V3meQ7trFto+6QnRiMgjA6fLjA71e+2QyLKZWUEs4xj7g2r7HJ4H59K5y4uJleBARFEYmDkSsWIwcZJ"
    "B+mKg+1eYUaSVbaKSSQElv3ZwgCkDg5GAee3Sq9ipK5bdjpftEJmASQtJvyecf8ALcELweOvf+tRw3SeWEE2zDK+0jcQQ74G3sTjI+mOea5k6gN8hDxy"
    "qDiTYu0AecuCeOh5wePrSpq8UV5booWZpJ1G7nIKvKeT0PPOM++Kr6s7WQ/apM6S41C2LBZn2gqcBPlGwwZJx36kdasy3McBLTMqNvZVTPU71wB2H/16"
    "4me+RU8x5ApmX5gDhVPkfxHGT09qnbUsMjRnzGUs2V5jOXUsee4B6n+lDwmisEaujuzrRcCRGDEqyRkjDcoWiwOeewznNWGvSzyGGVgm+UqyHB4ZOv8A"
    "Xp1+tcrbatOZEmMn2kRR7VQsQgBTjnAJ75/rSyXN0pkZpHDRs24xBWYPlWGWPJ+vpWH1Z3sa+00udCLlYrlIg/AdS3l53j98zAYzycHoeuabLdoke2Cd"
    "NwTDAZGB5TY54HTHUCuVj1cb4VjZ8NsC+auSw3yZG1uh68+1XZbySCKJQ4ZUjjYnGF3+UwIGOPfJ9wKbw7uCqd0b0l4zrKoG6QxyKqksD/yz6A4Xv2z7"
    "HmrKS+bc4aMhRMGY4CnaLjsB1zjJz7/jzV3cq1tL5kwZCxHyDcjf6vB7DvyOxqxa3Trdboj5sImAJwdq/v8AOSeNg57E5461EqGg1UT1NuCaVRHskJiw"
    "isOzApJwuDwOuc+3TGDYWZo9PeTI3JEWZdx/hhXjsF6e/r3rDtbmVlkVGEgyD+9OWCBJRyD7g9umc1bgvIls1QurO0TAAEE58gNjg5zjuF9PrXPOm0Up"
    "Jm4HlG+QtuKu5+Y8A709MD8/WpxIS4VG8tQ4AZjkk+aR0OP8+uKzluH82VWDlg0xU5Lcboz35HfA9jUqTAThWZj8ytkZAyZyBjOT/TB96zsKSRoW0j3E"
    "MbSYwwBJbPzZJ45x2xUkfmMgyu18DPudv0qrbSFUjw4TlBhvk43Me+Sfpx7VPbyLhXPCqq4IXAxhuhbk9v8A69QybF0dBS0gxilpGYdqKKTNAC0UgpKd"
    "gHUhozSU7DD6UAc80dKM0rhcKKKWn1AWiiipYBRRRgGgCjezJC8ckkwjTI6uF3HnjntWU8mbfzmMqKqqd0eBv/dN0Yn5h2PFaGqFRGxXIkAXBUZJ+9wP"
    "1rlZLiPYCbiJd0DM3PmE/uOwA7Z/CuiEbq5LI9XuVdriZJpXSIOdsKnBbYnBbHTn8sfSqN3eFIZdzyRyFZHxDkIpLjovOC2cnJ7GqWrTjZLLOsaJulQK"
    "wBdwPKwwBOAM/l+VZdzqCSrN92XzUKDaThPmzjn73TqRXr0aF7HO52Vya51G2FzC7EMuQqlGChxxj5h0Pqe31qIa0Su2TcEKpl1OSMAjqc7h7d/wrn7u"
    "981IFMjwKqrwD8ucjJ9B1qleX7w3AjEZXKKW8t2PQEggnvjrx06V6kcOnoY+1srm1d6m6XC7ri4kYxlSoXgsARnjnnaOcA1Vl1OIxSb32xuz8FsAN5Yb"
    "Ocde2MVz0uoNPdQBYzG0h2tmUjzDg4JJPJGeen4VWF8HgjM8rHLkNljk/u+OOh5/lWvsktA522dD/aMiyf6Th93zRsBswd68gZBGOo69avLrIkTKeZl3"
    "TaZCH6yNyM9Tx1HXOOa41pJQwjKRH5ghcccl8Bc9MewJHP5WI7uO0nkiB3EOqFGz2Y8jacg56D1wauUIvXqKLOhmvFkeOG4uREWAbO1QNuw9v4vx59e1"
    "WBqgk06UzlYdnzJ8uFfJHBGD+HT+Vcz5ss4kaYPJE5Lsxc5YYJ6n3B4659Kkt9Wt4LaNnKNJuWNm3Z4yfmJ4xyBzyTj04qJcrSRUU07nU2+opLPJ5sUT"
    "eZCVLK5LDKYGMEbfwPtkU261eV0ZFkIdQ0atMp2BflwDn9Bk9MVyNvqnlh5IwJo1jUs33QcRtgZwOM5yMZ4pkl5F5LSghQHBAJwZVJXHB57HoO2a5pU4"
    "812jeLfLudnHeQNfBnmHlBgE83KmV9547hfvZzxTnuCkDsZJJiqlXjjUMq4Q9c46Z4/TmuJfWkUSFZCnl8xl2YuzFzyPXjj0xVX/AISO4f8A0eWJZBJh"
    "pGk+Rs4x17AjrRyNvTYm8V8R6NFdrHAJ1uQFgXeAIyynhQ56cn7vcfnxTotTjLtFkKgmJ2kFiMSZAPOQOc9fauHg8QbrZQ6OQQN5AO0jaRwc4GSDyO9P"
    "/tR9waMmMKG2sTyMAfLj+p6ZqHSUm0yoysrrY9JjvlSW1jQhA20bFXcP+WucHPXpnj2rQS4Y2o82J442ib94AMMPs2O/PYdO/tXnENyY3iiaMvIz7vlP"
    "YPgcjnoxzn261qWepXH2SVlcORjcFiwhUQMAvynvjOOD09TXHVoaXiaQqJPU9IjulEcyS7NyGfIcFGYAwt0AJx68jqBjvWpHPEtwyNvyZFC5JQ5+0EZw"
    "CT365wfTmvP5NRjaS5cyLFD++PygcELARjnn8+vPNbVvrER1AJAzBpJgBJvU7j9sC9u2c5wf1rglRd7mqmrHZWciKIyihfMaPLDCBsu/YZPvz1qzZlhF"
    "EHUoSFzgBccNxz81Yum3iyzRKGCuzwlvlCqf3rjgLznjBzx0962rE/uYdqYO1ScHHZvXmuWUWgbNTjtS01RhQOfxp1YiENApaKWwBSUtJTATFGcUuaSq"
    "AO1JTu9IalAFLTcUo6VQhaWk70tSxhRRRSA5/X5vImhkD4IKcHoRiQ/nx3rzW+v0+wtNHkFYZPm+7hvs6knHTuOTXReINcnfxJLpF9afZZVCyW+H3CWM"
    "eeN3sTxx25rhNRvbeHTpzJMiExSKAxGcm2QD+dexh6LstDlnPVjNavG/tnUAqjBklU7eCQHi6+/061nXF6EhlAwSGbG5eRg9QTz0/WsrXdfs31S7ktpD"
    "MrSykMvAYExkf+gmudutYmllcKxQMcbQ3T5q+ko0PdVzilUbOhu9Q+dAZ93PVuT99euf6+/rWD9pzPAFO5NwPI4zg+vtjrWXJdOxyzFmYgls56//AKqr"
    "NcsVT02rgAn+6a30jsTe9rmlNcNIyOI2CgHOzgZ2nsOP/wBdRi45+dlWNXO4L8ufk6cc4rOe6AXZjd8pI2jGPkHam7/lkLKYzyVx68DB/DtXLKppqbJK"
    "+hqxXKi4UzFgoYE7VCgcgDA6ckVJ9vCxs4mdGGFRlB2jDHrjp34xWH9otlYGWVmw+7avy4+bn8eOlLNerGHjhXy8fe3g5J5wTnOfpWDrJPctR0Nea4eR"
    "QAJHXBwC/wAq5C5weOST2povDG+MoGVgArrx98jJzwSO3FYX2qWR5Gckb93IOf7vLZzx0pxmkjdSHBAYFju3YG9uc+v+NYyr3NVE3obpJHdHuGdNoRS2"
    "7nKnjGPrg/8A1qhbUpjH5YmBcyCRdigNnsoOcg8D6VhrdhtjKV2fLu+fBOQcA8f59acXkOEypb5FICAKTg8Hj09OtR7S47l0ahMFGMK2P4hkY2nnJ69S"
    "aQXJZ0YNli4bPVs5H8Xf1rMdjJh3MjOVJPfAx1/PJwKfJOZJPMyxAOQQeuX9CBxz2FL22hDjrobK3spuUuC0zu67mAkxwQT+PQ5qyNTkt/NEZkikKMhX"
    "cNwBUEgjt6H1rmg2MYGzG0FmPQkN/T2qy06ojQKpaM5LK/XdtAHPbFVGo76j6HWW93lxB5iLGGEuAQOS44Hrj0Pv0rRtNRIUSIRbxlVO5X6fumyc9Q2D"
    "weK5KK6VbhSjbz5ikqecnfzz69Ks29w54RY1bychiRvPyMMZ7/T61qrSQOVjvGu3dL2LzQsTGVshQc4SHHPUcenX34rd0u9zq0O4gn7SEJx0Avl6D8BX"
    "CC6w90WO5h5i5HTGyIc/lXSWF0ItcXzFIH2vOM8gfbgcfyrKcVayNE09z0/R7x4b63DAF3+yxuSR8+ZZe+fb07V1WkyiawtpkXIeOIn5j02v3PWvL9Eu"
    "hImn7HVsm0IOOxlnNd54YuB9gs0dmVDBblSfmzmNvyOK8jEUrK5tGSa0O0H3QfalrL0LWodd043sEEsEe8qqyjDMuAQ2PQg8Vp15sk07MpO6uhaKSlpA"
    "FJS0lUgEopSaTNMAyKKMClxUoNxppwxSY4oxzzTuAtLTcAGlqQFo6UA0tAHzT8UB4htPH11dXM0jIhRbe5WMxgxGNztBHHB4JB5/GvL7rVrmKRluIH3k"
    "AbijNj5QOtfT3xjhEvw81JSjHeIUBXqP3hPJ7DivlK8kubZwVdypIG2TqPkHGfwFfRYbETdJNaW0OKcEpWI/7bWfLRgvyoPyHqRkd/aom1pCGkAyoXfn"
    "Z1Gc8c896dNKkkrrc2aErgl06gnp+maqvb2dw0aC6ZVVdqK5wRk8c9e9autWtpO5ChHsB16MEgjG3r+79Dj19/1pDrcZKp8pJwBhOOmOv41Bc2E5guD5"
    "asgPmKIvwH5df0qs0aKlq0xRfKdhscfeycgY/CuKdfEp6s1UIM1I9TSfKKyCQKeCMA9O469OxqCV28x4ZN4ds7SvAPA6gZJ5rIiI2Fdo2jBUDqPlOP8A"
    "PtVm3vmRjFJ+/t3B6jk9D/Woji3NWm9SvZ8uxYWXE4DP8gcDrgn5vTuPzHvTnm2sdoQKQDgDpwe3+RSNFHIBNZvkgjeDwQQST05J7VAyybinEYKhsZwM"
    "kHg9P5/gaTk4giy85DHYuATgjPDD5TjH1GadHcMj4UgIzAdORhyRnPHWqRffENhBOSOmP7v+e/0FDO0cwbJ3Bgc+nzHvSlUGl3LcNx+8ibKBwFwMbc8H"
    "nIx+dOa4bYH87JReOc7MD6VSDHymbEb5Cgr0boTwPSgyYjxjIAwAFGSAMHPT196n2hVi+1yZUHmTb8KQTydvRRz9AKJfMklBUDrxx1+buf8AE/jVct5o"
    "ZxsG/IOw4x8w+8O3tSGUFzgkDPO08de3/wBenz2CxbKrszsjDDAzv9m5HTNWVl2jajqBzhXBB7DjuDx7dO9ZiTAIhVVJwDjqO5xx0P8AnBqZZCsg+Uoy"
    "huwx06YPB/I1tTqIhm3DOBOXfY6q468jG89QDz16k5+tODhrcBcYABKluB8re/J/X61Qt52glYrtjU8fMoAxuweD+PSla5VsFpjK2FGBxx8wwPp6V1Rm"
    "ktWSb6zFftAbI4YYGf7ifn0rbt7onXUi7G6IOev/AB9qciuOW+uLtpHt4EjQhRwQMblA+YseOg5OcfSnyPcNexCa73mYsdyvvI+cZzg4znn34I61pGrB"
    "Bys9GsNXFmlq4uwGT7OcA5I/13YcnGR+db1h4/urXRBZR2ysWt1jLFtpUCHbx3zljXlFuoHzKrMC6jdu+UHnK8de35V7H8IIbe41aRrmCJ5URPLby+B8"
    "gB7dSMZpVZw5OZq5cYOx7D4Ntrq08E6Tb3jq0y268qu3C4+QEeoUgVvYpBwoA4AFOr5qUuaTl3OhKysJRRiipASjFLRQAmKQ9falo7Zp7AJ3p1IaQUAL"
    "3oxRQKQC0CigdaAFoopfakM4n4lW99eeEJrGw0+S7a4ZN7RkExhTuzt6nOMcdK+aLqxaR2UQmRM7QUXIPA7f/Wr7DvV3Qe45HOOxr5OsoceJIGRmZPMX"
    "kjGfmA6D8a9zAV+Sk1bYwnS55nL3+mrHd3KrmFwSpAXaQM9CO1Yt3pUhOxRGBgryDwCcZz/WvYvihotjpGrR3VpbHfcb96scj7o5HpyxP1rlbLQJNR0S"
    "5ubTJmgCtsJGAMAnqOTz616D9lVSutzHkkr2POpbeSA74pZAu4H5RwB0P9cUs08nyiWBJkZdwBABGBjP155NdE9jc7dpiV+MZRhxgkfzNUrnSyl0YJLZ"
    "1nX+HHIAGT07cH8q55ULN8jDmaSujn3j02RWARrdydxwOPT/AB4pEsZI/mgZZkAYAA44OBz+A/WtN9O2l/LfcuD1/p+dZ4sJofNEUZVlUlPLbpyf8K4p"
    "0pRd5R+40TT2ZSSKa2feVeAxKeRgFznjPbGP5VahvYrpN1xGobj95tBB46HPt2oN3cLKBhZEIGUYYOeaZutnIDwtE5wfk6A+uKwjaLtF6eZT13Q97crE"
    "ZDKhxg7v73I/zyce4qqcNLuJAXgh+g+8euO/OOfzqXZKrO1tMskZblG4GTzgVIkMLSjMX2csRuBGRxx8p/H6e1Eo8ztEE7blAiQRjJGCvYd9p/8Ard/w"
    "qaUSblDJt3jcOOSDjB7+vc/lSTXC7pLcoIdrkeXjPAXCjv0z+vaoJLhCWKIynOBnoffue38+a4ZSUXubJX6FtS2CkRYOThgO539MD/63400Fd6jIRyBw"
    "BuyeegAP+e1UWnLDaDtyScLwDk57e9KrcrtUD3yal4nSw1TNFJMgKEdj5fBYhcDGO/JGew/Cpy04yCqRrIhKk8g5OMgnnqD64xVGOGaSJWOAka5G7C5+"
    "bBC/3iM/hVlYpQF3dCDhvXtkfjVxrSZXs0i3FMA2WGRhgzIu1/mIG0sQc+v0JxViG52R/uFjiJQqxIySDlSM+p5I4GCaZDCzpKArFEJdz8xXqoGcdOeh"
    "PrWktpJCUnVwcHAK4VwAeTt6gc8euDW8Z6bj9m+hSRJbqNQY93lqCxWMAIvl4ycD6df61o2UKx3MQCKwDKMgYJwyev8AnpWlpugzzxTPMrRRLHtUqwG8"
    "gLw3PTDg56dK2NJ0yzu/E1nYeRtQ3SxEhyflM6Dv7Hr7CulVEpWH7FuN2VLOykBQrCmXKurj72CX4545wSfoK9i+EIni1Bi1nMY5EQeaq/Ivy8ZJ9cGu"
    "ZvbGGO006BTtjFtCo3AsVHmXH4n8K9W+F6BfCEAAzgjJ9PlPSpqV7waNZU+SHqd/S9aTk8Utebc5xD1ooNL2piEooPSimIKKKKAEFIaUAjrS0wE6CgdK"
    "WkouAUtAFKaQAKWkp3apKSILpc20p44U/wAjXy9plqW16A443qcf8CFfUdzj7HP/ANc2/ka8B0rTz/a0JC9CCfzFehhpWoz+RpSjzVUi18ZYQLzTCoB+"
    "Vj19Ao6VB8P7CO40LVHUBSkcecDHPljn9Pxrb+LsHm3WlAqTmNunJ6ipvhxZtHo2rKynmOM8j/Zrd1eWnBlxp35meCC3jGv75P3haQ5VSOm7Ppwa7Hx/"
    "pVpYaZpl2luqTTeZ5jIoy/LYB55/nWH9h364rRYK7ixI42nI4579a7f4tW5XQ9EHQlpD+p/xrb2n7xxT3J9nalzWPNvD2hDXbe4gjCxzLHvVyTgYBJH6"
    "fSsS4tmtr2W2lniLxsVYMcHIPT3r0j4X2jNf3IZAM2/8wa4bXEdfF2oNGTu86Tp2GeazjiZKLQVMPG0W1qzIu7B4HVLqHG8BgeCDzVB7JXAaM/Njj371"
    "6V4mtlt/BlldrGvmhlXcVGcc/wCFcholkuoRThxh+dpC9PfrS+s0pR5pIzqYOcKnJF7q5yl3ZTF2cKCCc8cHOB+HaqiyXkGF3MAFBIcZFdNfxrbXBgaT"
    "5lI+UjtgGmtA6grsVldAd2Px6ms6lGDl7ktTnXPFe8jj55Xku5XbGS3akCErwD9TVmZUN7OoyG3/ACgLweefpxWhJYLGfJiZJpd237x2scHJHA46YzXz"
    "9TSbTZ3QTktChBC4jON3zEqdpxnIxirPlyC5ZDEPMDfMFAPQ89OO3atvT9PFgBPd2cF2xUMI5gSByQc4IpLK3WS8OYlyEOARnGB71mqiR1rDS0T6lc6f"
    "OI/OeZGztOCTuJbOeoxkdz/OtOw01OZJ4nz8pTa4+UZwc4HJ6c1PNbSRrbBIwkjHer78k84HHbBH15+lb9taH7PAzgHeAWIbG794c/Sj27sdVPCpy22M"
    "i0tYZr5V8rb5mNwUnDZC5z+Iz9TV26jkW1jt97eUMSBMcbsYJ/ICtHS7TztZgVUCK+AoJ6DjHOOcetX9QtS0jP5aAEKAAvCnHbnPb3p+31SOyGEvB6F/"
    "SLPHh11YkkLIM54PyQYxSaLbqvjnTgFXi8jyVzz/AKQnXPf/AArodOs1i0FlAyQJucYzhYcdhRpNux8YWT7sgXkQZdmOk4xz07Z9810Rr2qEvD/uWi1e"
    "25MNodjZWKJfp+8uK9J+Gq/8UuDj7sgXv/cB71xdzCStt8pOI4//AEOau8+HyhPD8i9hMP8A0Wla+0vc48RTtQTOw6GnGkpO9M8YWiik/GqEKaSlpKZI"
    "UUU3oaAFpaQZ70tABRRRQMUYooFFIBRS0UVLKGzgfZJ/9xv5GvLNPsNt+DjH1+or1SYZtpB6qf5VyNtZhbkHH0reE7UpI6sP8aZh/Eq2M0+nnbysZAPp"
    "zVjwLaiLS78Ebd0Scn6GtLxjbmee04yBH+uaseHLcRaddKBjMYB9+DRUneFOJ0UkvZTPCINOV9YVgH4bkgZAGetdZ8W7YDSdDGzPzOcH0yKbbaew1HHI"
    "GT0+tbnxRtTLp+jAKW2hzx6cVv7X/aX6DnSth426nIfCuzIubnKdIev515prVvu8V6hztHnydO/Jr3D4bWYjlucKQPJA9e5rzDVbdl8V3hRVG6aQH5QR"
    "znPWuenUvGoa1qfv04/1sXfGlrs+HthnHLp/6Cxrj/BNv5t5cIOvlsa9G8e25/4QKxUdNyHH/ATXK+AbTGoynAOImxx7j/69cTqcuD5/NnYqXPj1Hskc"
    "N4ijEXiSdWQNj5fm+gGfrV/UbdovDy3K/IRDGQR15NS+K7Z5PFd5EkQIjkLMyryFwAcn0GP1rY1+22eAYZQnWKHHrjNdFapapS87fkcNKleNd9r/AJnn"
    "Ph1Dd6xdGX94wgd/mGckYqbVraOG4kgkjZJBKd55G3j7u0/z9/arvge2Z/Ek/wAvymzn57E4FT6/bltRkDEZD7flGM/X1PvXkVJ/v2mdNOjfCRml1NN7"
    "LGkWsiocG2iPI9c1W0ixkfU5VMZciNmLDkABef5iuukt2l8N2EjHJ+yQjnnPBqn4fs3bU7glUULCxHADNnA+pHH4V58a/uSPeng71KdupmXVptnVGjJG"
    "RuxwTXQ2VputrdVXOQuB6/MabqNmVuSBnBwCPUZrctLYfYIMrj5V/D5jWft/dR0wwlqj0KGlWmNSgYE4CAjP+7/jV25tDLIc5+6CCB/s/wCeauaTbL9v"
    "jbdj5RnjOfl//VV2S3zJkKPu88f7IodfW5vDDpXRpWFvjRiODnzu2O0Q6Uml2wXxJZu2ci6QgY/6bD/Ctazib+ytu0A/vRgADulJp1uW1q2fHzLOp6f9"
    "NOeldUajconC4LkmizLFnyBnjYnT/el/xrr/AAWnl6TOuOPNH/oC1gSwgmAey5x9XNdN4VTZp0o9ZAf/ABwV6VKV5M8bFpfVkjoscUmKORRXYfONWCik"
    "NHaqRmITg0Cg9aBVALScUtIaZIUv1pBS0AFFHaigYtFJThUsYvtRR3pakpCMNyMPY1lQ222UH3xWx/CaqhfnzjvReyaN6TszN1mDzpoTtzhak0+IpBcD"
    "jJXHFXLxCxQCi2iCxSL6iplLSJvF/u2jz+OwAus45zVzx1a+da6dgHIVuhx2FaxtcTZNO8S2/nW9pxnap/pS5v3rZ2OSahE53wRbCBrn+HdGBj8TXnF9"
    "p+/X5Twd0jNx25PWvYPD9sYZpiBjMea4y509RqsrlTjcx4rnp1LQmdskpYiPlb8jL8a2Zl8J2cSqThlOMeimuc8E2nlXcw2A/u2O7vXf+K7YvodumzBU"
    "gn8qwvDdr5EzEIPutkkVx1Z/7El5v8ztoQ5sVKfkeV+KLFpvGN2oUsXlO0Lg85/wBra8RWv/ABba2IHJSIZ/E1Z1+w3+I7lkQ4Mh3E85G4YrT8TW3/Fv"
    "reLHTy85PpmuyrUvXop+X5HHSpWoV5d7/meYfD6At4vCnAX7PNwTj+EdBV7xDaH+15gRz5mM+2KueArRF8VxMRgiKULz1+X09MVra9ZK+ouwAyZTxnPp"
    "Xk4mVsU/Q9DBUubApeZopbBvDOnYU4+zx8d+hqr4fty2sTOyqoFuUwBjPIGfrXQ20B/4R6wU5ysSgZ7cVFpFqF1OaQkDKtwO3Irx3P4j6P2d1CXYqX9s"
    "fPJ/2h/OtWCDFrACMfKv8zTrqHdMPbH5VdjQCCEFeAB069TWfNdWOhxSfMivYQ7blNwP3eP++aumMDOACSv3iOQdop1rGfPU9cD/ANlqy6DJxnof5CtF"
    "LRHNN+87mnboPshVueX/APQlqTTYwNRgYYwJk/8ARhpsPFuw/wB/+a1YsFP22H/rop/8frvhLVHjTXuzLzR5aPGOi/8As1dDoC7LJxjHzD/0EVikBmTg"
    "Dgf+zVv6VhbYj1I/9BFexQV22eDi3+5sanWigYo6GvQR4EgPXNJTs4pveqRkw780gpTRViCiikpkhxS0mKWgApQOeaSj0oGOxigdOlJmj0qWNDwDilA9"
    "6QMRSgj6VDLVheO1M2ingAngjPpRg+lTctEUi7h+FJGNgIPcVKcU0+1Jq5on0ZmvCBJz2NGpJ5qQjqMVedAetRvHuUAdqm2tzojNaGdYReXLIQMAoa5+"
    "6sx5xYDk5z711gjaNiVBxiqE9uM521ioWUvM7YVVzpnO6xbebp6pt7DArG0+0MLtjg7cEYrtLiASwFSOQBWUtqqSZUEHFcVWD+rpHp0Ktps871WwP9sS"
    "Mi8M2SQfvDNO8QWgbwmIscgKR+RrqNQ08tcllBI9u3T/AOtVXU7USaUY1HGO9aSv9YpP+tjVSTw04nmfheylj8TxSTbt2xh82dw+TA69sY/DFa+q2Ze6"
    "8zbgb+MDBP1q9pWnmDVBKVOVDc1evLUNKVxuJb0rysY2q7Z62XxSoqIxISmlW0TrtKqAec1DZRql47BcAg8dfSr7Ji1jXpgVHBGFlZuOn5815bWrPWi1"
    "yWIpUBkyasKB5cYx2H9ajdSHOR3qYDIT8KhFya0HQ8YYfTr7VY4GRjqD+HAqKNRkfT+lTqoPbsev0FbI5Jve5eiPyEf738xVyzUi5jJ7OP8A0I1VjBAP"
    "49OO4q5bE+YrdDkfzrspXbR5dRaM1kVcA59OPwNadpJ5a4yBxz+QrITfxjPQfyNWo5UQfM2eMgDmvoaDSPBrwclY6GOUMBzzUwOe9Ycd4AQEXp3NW1vS"
    "3HAruSb2PGqU7Gl7UYqqk+4A5qTzM96rlZxyViXjNITg9aaCDQeadmZscDmlpg607NMkWikopoAzzil4pPpQDSaGOPHcfgaBg000oJxilYY4UuaaCaXN"
    "KwC9BxShmHemnpS9qVhj9wPUUDZj/GmA0VNi1IXFIRSUu49+aVilJDCtRtGCOanyvcYpCoPQ0Gikii8CEHiqctnuyR1962ChJxjiomjwCMdRUOEWuVnR"
    "CrKLvc525smwFwemOBWbPaBo3Rl6DofWuueLcc9OaryW6kFStJ0U5xl2OmGLai4vqefrpxiuPujv39ary2vznHAz3rsbiyQMSo59KzZrTk/LXn4rCc0u"
    "ZHuYPHLlSObkh/dgY6VAIirMf5/hW+9mxXG3j6VD9gY5HavFnhpI9yGKi1uYZQ5PFPVTx7AVptaKOTk+2KT7OAFIX65+tYLDy6I2+swZUijZhjBOKnWF"
    "ueRgA9/apwjgAdB7U8RjI49ua6Y4WT6HNOuh6bACuSTz/MVPG5UjAH+TUKo23BBwKlRG6Dp/9evSo4VrVnn1K0e5bVzn2GKnRuCSM1DGoIAKkZ7irCIA"
    "OucV6tKlbY8mtVROh96sIxqBFII7CrCjnpivQjBHk1alywjtVlJMAHvVNQc9KsKtW0cE5FtXzTwx9agQcVKKhoxZKrdzTt1RD60oOKzsIkzkZoFJ1o70"
    "0AtAwKDSUMB9ApuaAakB2T60UmaKBjgT+FLk02j8aAFBoPSkzRn2pWHcXPFKabS9BzSsFw60UnfijpRYdwyRx2pd2RyM0mM0Uco+ZibVYgZ5prQls4IP"
    "HrTjRijlKVRlR7RWbkgD1qF7KLcOCw79q0CPWmEUON9zSNeUdjKksUx8ijmqj6eQT1reK57Uxk5peyj2OiOMmupzT6aMHioWsMfw8V1BjQggrzURgUnG"
    "KPYQ7G/1+fc5lrHLdDikFp6DpXQm2APAqM2w/u1aw8OgPHyZifZTt6EU5bY5PGK2hAMnjg0v2celbKnFGEsW2ZiWxzkj8asLbgdKvCEA+tPERHVeKtRS"
    "OeVdsprEQR7VOIgcZFTqg9KkC0GDm2QrHipVVc9KkUdsU7FS2TcaAAMYp1KBzS49qlsQoHFHejGKWpAWlpKXigQZzRRSUDHCikFGaAFBxS5plOFKwC5p"
    "O9FJ16UJAOo6ikpRSsAUuc00k9qQGmkMfmgmmZ4ozQkA7JopoJzTjjFKwgNJSDNOzgU2hiYpCKMmimIKaRzzTqQ80DGbfakIHpUmBSFRTuBEVzSeWO9S"
    "YpcU0wIfLHXtRsBNTYoHSncCLZS4p+KMUXAZj1pcDPSnbaUCi4hoFOAHpRilqbiEwKWjjtS4pAJilwKKKAFopKM0AFFJmlzQAoPajjpTc0ZNAIdRTc0Z"
    "oAdQDim5ozQMdn2ozg0UhNAC5pDRiigAFFH40ZoAUcGjrSUUAFFFBoAKKTNLmgBc8UnaijrQAUUUUAJiilxQRQAmKXFAooATFGKUUUBcTFFGaWgQCjFH"
    "ajNAABRRR3oAKKKM8UAJRRRQAUUUUAFHaiigAooooAOKXikooAWgCkpelAB3xQaTjOaDQAZ4pKWkoGFLRQOTigAooooAKKKKACiiigAzS55pKKAF+lJQ"
    "KXIoAKKQUpNAgzRmkoHWgAxRzS5ooABQaDQKAEzRjng0tAoATBpe1B6UlABRRTaBjqKbS0CsLRTaKBjqKbmigBQaWm0uaAFopM5o6UALRSd6WgAooooA"
    "KKKKACiiigAooooAKKKKACiiigAooooAKKKKACiiigAooox70CCiijrQMKKTHvS0ABoooHSgD//Z")


# ---------------------------------------------------------------- web page

PAGE = r"""<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Clipper</title>
<link rel="icon" href="/icon.jpg">
<style>
:root{--bg0:#14151a;--bg1:#1c1d22;--bg2:#24252b;--bg3:#2d2f36;--well:#17181c;--line:#33353d;--text:#dcdde2;--dim:#8b8d96;
  --acc:#4d84f5;--org:#e9a23b;--grn:#38c172;--red:#e5534b;--ylw:#ffd23f;--mono:ui-monospace,SFMono-Regular,Menlo,Consolas,monospace}
*{box-sizing:border-box}
[hidden]{display:none!important}
html,body{height:100%}
body{margin:0;background:var(--bg0);color:var(--text);font:13px/1.45 system-ui,-apple-system,"Segoe UI",sans-serif;overflow:hidden}
button,input,select,textarea{font:inherit;color:var(--text)}
button{background:var(--bg3);border:1px solid var(--line);border-radius:6px;padding:5px 10px;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:6px;white-space:nowrap}
button:hover:not(:disabled){border-color:#4a4d57;background:#343640}
button:disabled{opacity:.45;cursor:default}
button.main{background:var(--acc);border-color:var(--acc);color:#fff;font-weight:600}
button.main:hover:not(:disabled){background:#5d91fa;border-color:#5d91fa}
button.go{background:rgba(56,193,114,.12);border-color:rgba(56,193,114,.45);color:#6fe0a0}
button.go.on,button.go.on:hover{background:var(--grn);border-color:var(--grn);color:#08170d;font-weight:600}
button.danger{border-color:rgba(229,83,75,.5);color:#ff8f88;background:transparent}
button.danger:hover:not(:disabled){background:rgba(229,83,75,.12)}
button.danger.on{background:var(--red);color:#fff;border-color:var(--red)}
button.ghost{background:transparent;border-color:transparent;color:var(--dim)}
button.ghost:hover:not(:disabled){color:var(--text);background:var(--bg3)}
button.on{border-color:var(--acc);color:#fff;background:rgba(77,132,245,.2)}
button.busy::before{content:"";width:9px;height:9px;border:2px solid currentColor;border-right-color:transparent;border-radius:50%;animation:spin .7s linear infinite}
input,select,textarea{background:var(--well);border:1px solid var(--line);border-radius:6px;padding:5px 8px;max-width:100%}
input[type=checkbox]{padding:0;vertical-align:-2px;accent-color:var(--acc)}
input[type=range]{padding:0;accent-color:var(--acc);border:0;background:none}
textarea{width:100%;min-height:76px;resize:vertical;font:12px/1.4 var(--mono)}
input:focus,select:focus,textarea:focus{outline:none;border-color:var(--acc)}
a{color:#7fa6ff;text-decoration:none}a:hover{text-decoration:underline}
pre{white-space:pre-wrap;word-wrap:break-word;background:var(--well);border:1px solid var(--line);border-radius:6px;padding:8px;margin:6px 0;font:12px/1.4 var(--mono);max-height:60vh;overflow:auto}
h2{font-size:17px;margin:0 0 6px}h3{font-size:14px;margin:14px 0 6px}
.dim{color:var(--dim)}.warn{color:var(--ylw)}.bad{color:#ff8f88}.ok{color:#6fe0a0}
.small{font-size:12px}.mn{font-family:var(--mono);font-variant-numeric:tabular-nums}
.path{overflow-wrap:anywhere;font-size:11.5px}
.bar{display:flex;gap:6px;flex-wrap:wrap;align-items:center;margin:8px 0}
.sep{height:1px;background:var(--line);margin:8px 0}
.empty{color:var(--dim);padding:16px}
.empty.big{max-width:520px;margin:12vh auto;text-align:center}
.loader{display:flex;align-items:center;gap:10px;color:var(--dim);padding:10px 0}
.spin{flex:none;width:16px;height:16px;border:2px solid var(--line);border-top-color:var(--acc);border-radius:50%;animation:spin .8s linear infinite}
@keyframes spin{to{transform:rotate(360deg)}}
@keyframes flow{to{stroke-dashoffset:-20}}
.pbar{height:5px;background:#33353c;border-radius:3px;overflow:hidden;margin:6px 0}
.pbar i{display:block;height:100%;width:0;background:var(--acc);transition:width .35s}
.pbar.org i{background:var(--org)}.pbar.grn i{background:var(--grn)}
.pbar.thin{height:3px;margin:4px 0 0}
.kv{display:flex;justify-content:space-between;gap:10px;padding:2px 0;color:var(--dim);font-size:12px}
.kv b{color:var(--text);font-weight:500;text-align:right;overflow-wrap:anywhere;min-width:0}
.kv b.ok{color:#6fe0a0}.kv b.bad{color:#ff8f88}.kv b.warn{color:var(--ylw)}
.mini{display:flex;flex-direction:column;gap:3px;margin:6px 0;font-size:12px}
.mrow{display:flex;justify-content:space-between;gap:8px;padding:4px 7px;background:var(--well);border-radius:5px}
.mrow span:first-child{min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.boxed{border:1px solid var(--line);border-radius:6px;padding:8px;margin-top:8px;background:var(--well)}
.toast{position:fixed;left:50%;bottom:40px;transform:translateX(-50%);z-index:50;background:var(--bg2);border:1px solid var(--line);border-radius:8px;padding:9px 14px;max-width:90vw;box-shadow:0 8px 28px rgba(0,0,0,.5)}
.tag{margin-left:auto;font-size:11px;font-weight:500;padding:1px 7px;border-radius:4px;background:#33353c;color:var(--dim);white-space:nowrap}
.tag.work{background:var(--org);color:#1d1305}.tag.ok{background:rgba(56,193,114,.16);color:#6fe0a0}
.tag.bad{background:rgba(229,83,75,.18);color:#ff8f88}.tag.mid{background:rgba(255,210,63,.14);color:var(--ylw)}

/* frame */
#app{display:grid;grid-template-rows:42px minmax(0,1fr) auto;height:100vh}
.top{display:flex;align-items:center;gap:12px;padding:0 12px;background:var(--bg1);border-bottom:1px solid var(--line);min-width:0}
.dots{display:flex;gap:7px}.dots i{width:11px;height:11px;border-radius:50%;background:#ff5f57}.dots i:nth-child(2){background:#febc2e}.dots i:nth-child(3){background:#28c840}
.brand{font-weight:700}
.crumb{flex:1;text-align:center;color:var(--dim);font-size:12px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.chip{display:flex;align-items:center;gap:6px;font-size:12px;color:var(--dim);padding:3px 9px;border:1px solid var(--line);border-radius:6px;white-space:nowrap}
.chip i{width:7px;height:7px;border-radius:50%;background:var(--dim)}
.chip.ok i{background:var(--grn)}.chip.bad i{background:var(--red)}.chip.mid i{background:var(--ylw)}
.body{display:grid;grid-template-columns:var(--rail-w,62px) var(--side-w,270px) minmax(0,1fr) var(--insp-w,312px);min-height:0;transition:grid-template-columns .22s ease}
.rail{grid-column:1}.side{grid-column:2}.center{grid-column:3}.insp{grid-column:4}
.body.hideside{--side-w:0px}.body.hideside .side{display:none}
.body.noinsp,.body.hideinsp{--insp-w:0px}.body.noinsp .insp,.body.hideinsp .insp{display:none}
#sideBtn.off,#inspBtn.off{color:var(--dim);opacity:.6}
.rail{background:var(--bg1);border-right:1px solid var(--line);display:flex;flex-direction:column;align-items:center;padding:10px 0;gap:4px}
.rail button{flex-direction:column;gap:3px;width:52px;padding:7px 0;border:0;background:transparent;color:var(--dim);font-size:10.5px;border-radius:8px}
.rail button.on{background:var(--bg3);color:var(--text)}.rail button:hover:not(.on){color:var(--text);background:transparent}
.side{background:var(--bg1);border-right:1px solid var(--line);display:flex;flex-direction:column;min-height:0;min-width:0}
.side>div{display:flex;flex-direction:column;min-height:0;flex:1}
.sh{padding:10px 12px;border-bottom:1px solid var(--line);display:flex;align-items:center;gap:8px}
.sh b{flex:1}
.sfil{display:flex;align-items:center;gap:8px;padding:8px 10px;border-bottom:1px solid var(--line);flex-wrap:wrap}
.seg{display:flex;background:var(--well);border:1px solid var(--line);border-radius:6px;padding:2px}
.seg button{border:0;background:transparent;padding:3px 8px;font-size:12px;color:var(--dim)}
.seg button.on{background:var(--bg3);color:var(--text)}
.sbody{flex:1;overflow:auto;padding:6px}
.row{display:flex;gap:9px;align-items:flex-start;padding:7px 9px;border-radius:6px;cursor:pointer;border:1px solid transparent}
.row:hover{background:var(--bg2)}.row.sel{background:#2a2f3c;border-color:#3b4560}
.sd{flex:none;width:8px;height:8px;border-radius:50%;background:#5c5f68;margin-top:5px}
.sd.work{background:var(--org)}.sd.ok{background:var(--grn)}.sd.bad{background:var(--red)}.sd.mid{background:var(--ylw)}.sd.dimk{background:#3d3f46}
.rc{min-width:0;flex:1}
.rt{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.rm{font-size:11.5px;color:var(--dim);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.group-h{font-size:11px;color:var(--dim);text-transform:uppercase;letter-spacing:.5px;padding:10px 9px 4px;display:flex;gap:6px}
.center{position:relative;min-width:0;min-height:0;overflow:auto;background:#17181c}
.center.grid{background-image:radial-gradient(#2b2d34 1px,transparent 1px);background-size:18px 18px}
.insp{background:var(--bg1);border-left:1px solid var(--line);overflow:auto;min-height:0}
@media(max-width:1200px){.body{--side-w:240px;--insp-w:0px}
  .insp{position:fixed;right:0;top:42px;bottom:30px;width:320px;z-index:6;display:none;box-shadow:-10px 0 28px rgba(0,0,0,.45)}
  .insp.show{display:block}}
@media(max-width:760px){.body{--rail-w:52px;--side-w:0px}.side{display:none}#sideBtn{display:none}.rail button{width:44px}.crumb,.chip,.dots{display:none}.top{gap:6px}.top .brand{flex:1}}

/* inspector */
.ih{padding:12px;border-bottom:1px solid var(--line)}
.ih .t{font-weight:600;font-size:14px;overflow-wrap:anywhere}
.sec{border-bottom:1px solid var(--line);padding:10px 12px}
.sec>.st{display:flex;align-items:center;justify-content:space-between;font-weight:600;margin-bottom:6px}
.field{background:var(--well);border-radius:5px;padding:6px 8px;font:12px/1.35 var(--mono);overflow-wrap:anywhere;margin:2px 0 8px}
.flabel{font-size:11px;color:var(--dim)}
.styles{gap:6px}.styles select{max-width:150px}.styles input[type=range]{width:110px}

/* board */
.zwrap{position:relative}
.board{position:absolute;left:0;top:0;transform-origin:0 0}
.btools .zl{min-width:46px;text-align:center;color:var(--dim);font-size:12px;align-self:center}
.wires{position:absolute;left:0;top:0;width:100%;height:100%;pointer-events:none;overflow:visible}
.w{fill:none;stroke:#5a5d66;stroke-width:1.6}
.w.on{stroke:var(--org);stroke-width:2;stroke-dasharray:7 5;animation:flow .7s linear infinite}
.node{position:absolute;background:var(--bg2);border:1px solid var(--line);border-radius:8px;box-shadow:0 10px 28px rgba(0,0,0,.35);transition:top .22s cubic-bezier(.2,.8,.2,1)}
.node.drag{box-shadow:0 16px 40px rgba(0,0,0,.55);border-color:#4a4d57;z-index:4}
.node.hot{border-color:rgba(233,162,59,.6)}
.nh{display:flex;align-items:center;gap:8px;padding:8px 10px;border-bottom:1px solid var(--line);cursor:grab;font-weight:600;user-select:none;touch-action:none}
.node.drag .nh{cursor:grabbing}
.dia{flex:none;width:8px;height:8px;transform:rotate(45deg);background:#cfd1d6;border-radius:1px}
.node.hot .dia{background:var(--org)}
.nb{padding:9px 10px}
.port{position:absolute;top:17px;width:10px;height:10px;border-radius:50%;background:#cfd1d6;border:2px solid var(--bg2)}
.port.in{left:-6px}.port.out{right:-6px}.node.hot .port{background:var(--org)}
.btools{position:sticky;left:0;top:0;z-index:5;height:40px;display:flex;align-items:center;background:rgba(23,24,28,.88);backdrop-filter:blur(4px);border-bottom:1px solid var(--line)}
.btools div{display:inline-flex;gap:4px;margin:0 10px}
.scopes{max-height:170px;overflow:auto}

/* live analysis view */
.livebox{position:relative;border-radius:7px;overflow:hidden;background:#000;aspect-ratio:16/9;border:1px solid #23262c}
.livebox.on{border-color:#14833a}
.livebox canvas{position:absolute;inset:0;width:100%;height:100%}
.liveidle{position:absolute;inset:0;display:flex;align-items:center;justify-content:center;text-align:center;padding:16px;color:var(--dim);font-size:12px}
.livelabel{position:absolute;left:0;right:0;bottom:0;display:flex;flex-direction:column;align-items:center;gap:1px;padding:18px 8px 6px;pointer-events:none;font:700 13px var(--mono);color:#2bff7a;background:linear-gradient(transparent,rgba(0,0,0,.8))}
.livelabel:empty,.livelabel b:empty+small:empty{display:none}
.livelabel small{font-size:10.5px;font-weight:400;opacity:.85}
.livebox.big{max-height:58vh}
canvas.strip{display:block;width:100%;height:20px;border-radius:4px;background:#14161a;margin-top:6px}
canvas.strip.big{height:34px;cursor:pointer}
.ovid{display:block;width:100%;max-height:300px;background:#000;border-radius:6px}

/* pages */
.page{padding:18px 22px;max-width:1280px}
.plist{display:flex;flex-direction:column;gap:6px}
.prow{display:flex;align-items:center;gap:12px;padding:8px 10px;background:var(--bg2);border:1px solid var(--line);border-radius:8px}
.prow[draggable=true]{cursor:grab}
.prow.ready{border-color:rgba(56,193,114,.45)}
.prow video{width:54px;height:96px;object-fit:cover;background:#000;border-radius:5px;flex:none}
.prow .pi{flex:1;min-width:0}
.prow .pt{font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.grip{color:var(--dim);flex:none}
.drop{margin:8px;border:1.5px dashed #464953;border-radius:8px;padding:14px 10px;text-align:center;color:var(--dim);font-size:12px;cursor:pointer}
.drop.over{border-color:var(--acc);color:var(--text);background:rgba(77,132,245,.08)}

/* frame editor */
.fe{padding:14px 18px;max-width:1500px}
.fe-top{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:10px}
.fe-top h2{margin:0;flex:1;min-width:200px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.fe-grid{display:grid;grid-template-columns:minmax(0,1fr) auto;gap:18px;align-items:start}
@media(max-width:980px){.fe-grid{grid-template-columns:1fr}}
.vwrap{position:relative;background:#000;border-radius:8px;overflow:hidden;max-height:60vh;margin:auto}
.vwrap video{position:absolute;inset:0;width:100%;height:100%}
.vwrap canvas{position:absolute;inset:0;width:100%;height:100%;cursor:ew-resize;touch-action:none}
.vwrap.vert canvas{cursor:ns-resize}
.pvwrap{position:relative;height:min(60vh,560px);aspect-ratio:9/16;background:#000;border-radius:8px;overflow:hidden;margin:auto}
.pvwrap canvas{position:absolute;inset:0;width:100%;height:100%}
.fcap{position:absolute;left:5.6%;right:5.6%;text-align:center;color:#fff;font-weight:700;font-family:ClipperCaption,"DejaVu Sans",Verdana,sans-serif;line-height:1.18;white-space:pre-line;cursor:ns-resize;touch-action:none;text-shadow:0 0 2px #000,2px 2px 0 #000,-2px 2px 0 #000,2px -2px 0 #000,-2px -2px 0 #000;outline:1px dashed rgba(255,210,63,.55);outline-offset:3px;border-radius:2px}
.fcap.sample{color:rgba(255,255,255,.75)}
.hint{font-size:12px;color:var(--dim);margin:6px 0}

/* console */
.console{border-top:1px solid var(--line);background:var(--bg1)}
.ch{height:29px;display:flex;align-items:center;gap:8px;padding:0 12px;cursor:pointer;font-size:12px;color:var(--dim);user-select:none}
.ch .count{background:rgba(229,83,75,.2);color:#ff8f88;border-radius:4px;padding:0 6px;font-size:11px}
.ch .count:empty{display:none}
.cb{height:190px;overflow:auto;font:12px/1.5 var(--mono);padding:4px 12px 8px;display:none;border-top:1px solid var(--line)}
.console.open .cb{display:block}
.cb div{white-space:pre-wrap;overflow-wrap:anywhere}.cb span{color:var(--dim);margin-right:8px}

/* library */
.lgrid{display:flex;flex-direction:column;gap:2px}
.ltrow{display:flex;align-items:center;gap:10px}
.ltrow img,.ltrow .ph0{width:30px;height:44px;object-fit:cover;border-radius:3px;background:#2a2c33;flex:none}
.line{cursor:pointer;border-radius:4px;padding:0 4px}.line:hover{background:#2a2f3d}.line.sel{background:#35446f}
details summary{cursor:pointer;color:var(--dim);margin:12px 0 6px}
.shorts{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:10px;margin-top:10px}
.short{background:var(--bg2);border:1px solid var(--line);border-radius:8px;padding:10px;min-width:0;overflow-wrap:anywhere}
.short h4{margin:0 0 6px}
.short video,video.res{display:block;max-width:100%;max-height:50vh;margin:6px 0;border-radius:6px;background:#000}
progress{width:100%;height:8px;accent-color:var(--acc)}

/* trim editor (modal) */
.modal{position:fixed;inset:0;background:rgba(5,6,8,.78);display:flex;justify-content:center;align-items:flex-start;padding:24px 12px;overflow:auto;z-index:20}
.sheet{background:var(--bg1);border:1px solid var(--line);border-radius:12px;padding:16px;width:min(1100px,100%)}
.ed{display:grid;grid-template-columns:auto 1fr;gap:20px;align-items:start}
@media(max-width:760px){.ed{grid-template-columns:1fr}}
.frame{position:relative;aspect-ratio:9/16;height:min(58vh,600px);background:#000;border-radius:10px;overflow:hidden;margin:auto}
.frame canvas{position:absolute;inset:0;width:100%;height:100%}
.frame video{position:absolute;left:0;top:50%;width:100%;max-height:none;margin:0;border-radius:0;transform:translateY(-50%);display:none}
.frame video.on{display:block}
.frame.full video{top:0;height:100%;transform:none;object-fit:cover}.frame.full canvas{display:none}
.frame.flip video{transform:translateY(-50%) scaleX(-1)}.frame.full.flip video{transform:scaleX(-1)}.frame.flip canvas{transform:scaleX(-1)}
.capt{position:absolute;left:5.6%;right:5.6%;text-align:center;color:#fff;font-weight:700;font-family:ClipperCaption,"DejaVu Sans",Verdana,sans-serif;line-height:1.18;white-space:pre-line;pointer-events:none;text-shadow:0 0 2px #000,2px 2px 0 #000,-2px 2px 0 #000,2px -2px 0 #000,-2px -2px 0 #000,0 3px 4px rgba(0,0,0,.6)}
.tinsp{display:grid;gap:2px;align-content:start}
.tc{font:600 18px/1 var(--mono);font-variant-numeric:tabular-nums}
.tlwrap{display:flex;margin-top:14px;border:1px solid var(--line);border-radius:8px;overflow:hidden;background:#14161a;user-select:none;-webkit-user-select:none}
.gut{width:38px;flex:none;border-right:1px solid var(--line);font-size:11px;color:var(--dim);position:relative;background:#1b1e24}
.gut div{position:absolute;left:0;right:0;text-align:center}
.tl{flex:1;overflow-x:auto;overflow-y:hidden;position:relative}
.tl-in{position:relative;height:126px;min-width:100%;touch-action:none;cursor:text}
.tl-ruler{position:absolute;left:0;right:0;top:0;height:24px;border-bottom:1px solid var(--line)}
.tick{position:absolute;top:0;height:24px;border-left:1px solid #3a3e48;font-size:10px;color:var(--dim);padding:5px 0 0 3px;white-space:nowrap}
.clipb{position:absolute;top:32px;height:56px;background:#33467f;border:1px solid #7c9cff;border-radius:6px;overflow:hidden;font-size:12px;color:#fff;padding:6px 14px;cursor:pointer;white-space:nowrap}
.clipb.sel{background:#4a63b3;box-shadow:inset 0 0 0 2px #fff}
.clipb .eh{position:absolute;top:0;bottom:0;width:10px;cursor:ew-resize;background:rgba(255,255,255,.2);touch-action:none}
.clipb .eh:hover{background:rgba(255,255,255,.5)}.clipb .eh.l{left:0}.clipb .eh.r{right:0}
.ccb{position:absolute;top:94px;height:26px;background:#24493d;border:1px solid #4fbf95;border-radius:4px;font-size:11px;color:#dff5ec;padding:4px 5px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;cursor:pointer}
.ph{position:absolute;top:0;bottom:0;width:2px;margin-left:-1px;background:#ff5a5a;pointer-events:none;z-index:3}
.ph:before{content:"";position:absolute;top:0;left:-6px;border:7px solid transparent;border-top:9px solid #ff5a5a}
.modal .tval{font-variant-numeric:tabular-nums;min-width:100px;text-align:center}
/* intro */
#splash{position:fixed;inset:0;z-index:100;background:radial-gradient(circle at 50% 46%,#1d1e26,var(--bg0) 70%);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:4px;transition:opacity .55s ease,visibility .55s;cursor:pointer}
#splash.out{opacity:0;visibility:hidden}
#splash canvas{display:block}
.splash-t{font:700 26px/1 system-ui,-apple-system,"Segoe UI",sans-serif;letter-spacing:.32em;text-indent:.32em;color:#e8e9ee;opacity:0;transform:translateY(8px);transition:opacity .6s ease,transform .6s ease}
.splash-t.on{opacity:1;transform:none}
.brand{display:flex;align-items:center;gap:8px}.brand img{width:22px;height:22px;border-radius:50%;object-fit:cover;box-shadow:0 0 0 1px #3a3d48}
/* animator */
.thumbs{display:grid;grid-template-columns:repeat(3,1fr);gap:6px;margin-top:6px}
.thumb{position:relative;border-radius:5px;overflow:hidden;aspect-ratio:3/4;background:conic-gradient(#2a2c33 25%,#202228 0 50%,#2a2c33 0 75%,#202228 0) 0 0/14px 14px;border:1px solid var(--line)}
.thumb img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain}
.thumb b{position:absolute;left:3px;bottom:3px;font:600 9.5px var(--mono);background:rgba(0,0,0,.7);padding:1px 4px;border-radius:3px;color:var(--ylw)}
.inspo{display:flex;gap:8px;align-items:center;margin:6px 0}
.wrow{display:flex;gap:10px;align-items:center}
.chip.curs{font-style:italic;font-family:Georgia,serif;border-color:#b98cff;color:#d8c2ff}.dplan{max-height:200px;overflow:auto}.dplan .mrow{display:flex;gap:8px}.dplan .grow{flex:1;min-width:0}
.gfix{margin:8px 0;padding:8px 10px;border-radius:8px;background:var(--well);border:1px solid var(--line)}.gfix .grow2{display:flex;gap:8px;align-items:center}
.gfix>.small{margin-top:4px}.gedits{max-height:260px;overflow:auto}.gedit{margin:6px 0}.gedit pre{margin:0;padding:4px 6px;font-size:10.5px;white-space:pre-wrap;word-break:break-word;max-height:120px;overflow:auto}
.gold{background:rgba(229,72,77,.14);border-left:2px solid #e5484d}.gnew{background:rgba(48,164,108,.16);border-left:2px solid #30a46c}.gedit.no .gold{opacity:.6}.node.drag{transition:none}
.sfxcats{display:flex;flex-wrap:wrap;gap:4px;margin:6px 0}.sfxcats .chip{font-size:11px;padding:2px 7px;border-radius:10px;background:var(--well);border:1px solid var(--line)}
.sfxres{max-height:220px;overflow:auto;margin-top:6px}.sfxrow{display:flex;gap:8px;align-items:center;cursor:pointer}.sfxrow .grow{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.sfxrow .vplay,.sfxp .vplay{width:26px;height:26px;flex:none}.sfxlist{max-height:380px;overflow:auto;margin:6px 0}
.sgrow{display:flex;gap:8px;align-items:center;margin-top:4px}.sgrow .sg{flex:1}
.sfxpick{font-size:12px;margin-top:3px}.chk{display:flex;gap:6px;align-items:center;margin:6px 0}.lprow{display:flex;gap:6px;align-items:flex-start}.lprow .grow{flex:1}.sfxsel{flex:1;min-width:0;font-size:11px}.sfxp{align-items:flex-start}
.radar{position:relative;width:46px;height:46px;flex:none;border-radius:50%;border:1px solid var(--line);background:var(--well);overflow:hidden}
.radar i{position:absolute;inset:50% auto auto 50%;width:6px;height:6px;margin:-3px;border-radius:50%;background:#556}
.radar.on i{background:#3ddc84;animation:ping 2s ease-out infinite}.radar.on i:nth-child(2){animation-delay:.66s}.radar.on i:nth-child(3){animation-delay:1.33s}
@keyframes ping{0%{transform:scale(1);opacity:.9}100%{transform:scale(7);opacity:0}}
.cmd{white-space:pre-wrap;word-break:break-all;font-size:10.5px;margin:6px 0}
.wait{display:flex;gap:8px;align-items:center;margin:6px 0;padding:6px 8px;background:var(--well);border-radius:6px}
.lay{margin:6px 0;max-height:150px;overflow:auto}
.igrid{display:grid;grid-template-columns:repeat(2,1fr);gap:8px;margin:8px 0;max-height:380px;overflow:auto}
.icard{position:relative;border-radius:7px;overflow:hidden;border:1px solid var(--line);background:var(--well)}
.icard.over{border-color:#5866f0;box-shadow:0 0 0 2px #5866f0}
.icard img{display:block;width:100%;aspect-ratio:1;object-fit:cover}
.icard>b{position:absolute;left:5px;top:5px;font:600 10px var(--mono);background:rgba(0,0,0,.7);padding:1px 6px;border-radius:3px}
.iacts{display:flex;gap:4px;padding:5px}.iacts button{flex:1;padding:4px 0;font-size:11.5px}
.inspo img{width:64px;height:64px;object-fit:cover;border-radius:6px;border:1px solid var(--line);background:var(--well)}
.inspo .drop{margin:0;flex:1;padding:10px 6px}
.scr{max-height:120px;overflow:auto;font-size:12px;background:var(--well);border-radius:5px;padding:6px 8px;margin:4px 0;white-space:pre-wrap}
.istrip{display:flex;gap:6px;overflow-x:auto;overflow-y:hidden;padding:4px 0 8px;margin:6px 0 2px;scrollbar-width:thin;min-height:124px}
.ibox{position:relative;flex:0 0 86px;height:114px;border-radius:6px;overflow:hidden;border:1px solid var(--line);cursor:default;
  background:conic-gradient(#2a2c33 25%,#202228 0 50%,#2a2c33 0 75%,#202228 0) 0 0/12px 12px;--p:0%}
.ibox img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain}
.istrip.cutmode img.raw{clip-path:inset(0 0 0 var(--p))}
.ibox img.cut{clip-path:inset(0 calc(100% - var(--p)) 0 0)}
.ibox .scan{position:absolute;top:0;bottom:0;left:var(--p);width:2px;margin-left:-1px;background:var(--red);box-shadow:0 0 12px 4px rgba(229,83,75,.7);opacity:0;pointer-events:none}
.ibox.cutting .scan{opacity:1;animation:scanx 1.3s ease-in-out infinite alternate}
.ibox.cutting img.raw{filter:brightness(.7) saturate(.8)}
.ibox.cutting::after{content:"";position:absolute;inset:0;background:linear-gradient(100deg,transparent 30%,rgba(255,255,255,.12) 50%,transparent 70%);background-size:250% 100%;animation:shimmer 1.4s linear infinite}
.ibox.revealing .scan{opacity:1}
@keyframes scanx{from{left:0}to{left:100%}}
@keyframes shimmer{from{background-position:150% 0}to{background-position:-50% 0}}
.ibox .il{position:absolute;left:0;right:0;top:0;font:600 9.5px var(--mono);padding:3px 4px 8px;background:linear-gradient(rgba(0,0,0,.8),transparent);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;z-index:2}
.ibox .ib{position:absolute;left:3px;right:3px;bottom:7px;font:600 9px var(--mono);background:rgba(0,0,0,.72);padding:1px 4px;border-radius:3px;color:#cfd1d6;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;z-index:2}
.ibox .ib.bad{color:#ff8f88}.ibox .ib.warn{color:var(--ylw)}
.ibox .spin{position:absolute;left:50%;top:50%;margin:-8px 0 0 -8px;z-index:2}
.ibox .pbar{position:absolute;left:4px;right:4px;bottom:2px;margin:0;z-index:2}
.ibox.s-failed{border-color:rgba(229,83,75,.6)}.ibox.s-done{border-color:#3b4a40}
.istrip .ibox{cursor:pointer}
.ivover{position:fixed;inset:0;background:rgba(0,0,0,.55);display:flex;align-items:center;justify-content:center;z-index:200;backdrop-filter:blur(2px)}
.ivcard{width:min(460px,92vw);max-height:92vh;overflow:auto;background:var(--bg2);border:1px solid var(--line);border-radius:12px;padding:12px 14px;box-shadow:0 20px 60px rgba(0,0,0,.5)}
.ivhead{display:flex;align-items:baseline;gap:6px;margin-bottom:8px}.ivhead b{font-size:14px}.ivx{margin-left:auto;font-size:18px;line-height:1;padding:2px 8px}
.ivwrap{position:relative}.ivstage{height:min(52vh,420px);border-radius:8px;background:var(--well);display:flex;align-items:center;justify-content:center;overflow:hidden}
.ivstage.checker{background:repeating-conic-gradient(#2a2a30 0 25%,#1d1d22 0 50%) 0 0/18px 18px}
.ivimg{max-width:100%;max-height:100%;object-fit:contain}.ivstage .spin{position:absolute}
.ivnav{position:absolute;top:50%;transform:translateY(-50%);width:34px;height:34px;border-radius:50%;padding:0;display:flex;align-items:center;justify-content:center;background:rgba(0,0,0,.55);border:1px solid var(--line)}
.ivnav.l{left:8px}.ivnav.r{right:8px}.ivtabs{display:flex;gap:4px;margin:8px 0 4px}.ivtabs button{font-size:12px;padding:3px 10px}.ivtabs button.on{background:var(--accent,#5866f0);color:#fff;border-color:transparent}
.ivinfo{margin:4px 0;line-height:1.45}
.vlist{max-height:360px;overflow:auto;margin:6px 0;padding-right:2px}
.vrow{display:grid;grid-template-columns:28px minmax(0,1fr);gap:8px;align-items:center;padding:7px 8px;border-radius:6px;background:var(--well);margin:4px 0;cursor:pointer;border:1px solid transparent}
.vrow:hover{border-color:var(--line)}.vrow.sel{border-color:#5866f0}
.vrow.rendered{border-color:#2fb36b;background:#16241d}.vrow.rendered .vs{color:#7fd8a4}.vrow.rendered .pbar i{background:#2fb36b}
.vrow.rendered.sel{border-color:#2fb36b;box-shadow:0 0 0 2px #5866f0}.vrow.bad .vs{color:#ff8f88}.vrow.playing{background:#22283a}
.vrow .vt{font-size:12.5px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.vrow .vs{font-size:11px;color:var(--dim);white-space:nowrap;overflow:hidden;text-overflow:ellipsis;margin:1px 0 4px}
.vrow .pbar{margin:0}
.vplay{width:28px;height:28px;border-radius:50%;padding:0;display:grid;place-items:center}
.irow{padding:5px 7px;background:var(--well);border-radius:5px;font-size:12px;margin:3px 0}
.irow .q{color:var(--dim);font-size:11px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
audio{width:100%;height:32px;margin:6px 0}
@media(prefers-reduced-motion:reduce){.spin,button.busy::before,.w.on{animation:none}}
</style></head><body>
<div id="splash" title="Click to skip"><canvas id="splashCv"></canvas><div class="splash-t">CLIPPER</div></div>
<div id="app">
  <div class="top">
    <div class="dots"><i></i><i></i><i></i></div>
    <button id="sideBtn" class="ghost" title="Show or hide the left panel"></button>
    <span class="brand"><img src="/icon.jpg" alt="">Clipper</span>
    <div class="crumb" id="crumb">Clipper / Pipeline</div>
    <div class="chip" id="driveChip"><i></i><span>Drive</span></div>
    <button id="bellBtn" class="ghost" title="Chrome notifications when shows, podcasts, voices or animations are ready"></button>
    <button id="inspBtn" class="ghost" title="Show or hide the inspector"></button>
    <button id="reeditBtn" class="main" title="Drop a zip of clips, move the frame and the captions, post or scrap">Re-edit</button>
    <button id="cancelBtn" class="danger" title="Stop every running and queued job. Finished clips are kept.">Cancel all</button>
  </div>
  <div class="body">
    <nav class="rail" id="rail"></nav>
    <aside class="side" id="side"></aside>
    <section class="center" id="center"></section>
    <aside class="insp" id="insp"></aside>
  </div>
  <div class="console" id="console"><div class="ch" id="consoleHead"><span>Console</span><span class="count" id="consoleCount"></span><span style="flex:1"></span><span id="conn" class="dim"></span></div><div class="cb" id="consoleBody"></div></div>
</div>
<svg width="0" height="0" style="position:absolute"><filter id="clipSharp"><feConvolveMatrix id="clipSharpK" order="3" preserveAlpha="true" kernelMatrix="0 0 0 0 1 0 0 0 0"/></filter></svg>
<script>
// ---------------------------------------------------------------- intro: the icon rains down into a circle, pixel column by column
(function splash(){
  const sp=document.getElementById('splash'),cv=document.getElementById('splashCv'),title=sp.querySelector('.splash-t');
  let gone=false;const done=()=>{if(gone)return;gone=true;sp.classList.add('out');setTimeout(()=>sp.remove(),650)};
  sp.onclick=done;setTimeout(done,4500);   // never in the way for long
  const reduce=matchMedia('(prefers-reduced-motion: reduce)').matches,dpr=Math.min(2,window.devicePixelRatio||1);
  const S=Math.round(Math.min(240,innerWidth*0.55,innerHeight*0.3)),R=S/2,CW=S+60,CH=Math.round(S*1.9);
  cv.width=CW*dpr;cv.height=CH*dpr;cv.style.width=CW+'px';cv.style.height=CH+'px';
  const g=cv.getContext('2d');g.scale(dpr,dpr);
  const cx=CW/2,cy=CH-R-30;
  const img=new Image();img.src='/icon.jpg';
  img.onerror=done;
  img.onload=()=>{
    const off=document.createElement('canvas');off.width=off.height=S;const og=off.getContext('2d');og.drawImage(img,0,0,S,S);
    let px;try{px=og.getImageData(0,0,S,S).data}catch(e){px=null}
    const ring=()=>{const gr=g.createLinearGradient(cx-R,cy-R,cx+R,cy+R);gr.addColorStop(0,'#5866f0');gr.addColorStop(1,'#ff7a3d');return gr};
    const drawPhoto=a=>{g.save();g.globalAlpha=a;g.beginPath();g.arc(cx,cy,R,0,Math.PI*2);g.clip();g.drawImage(img,cx-R,cy-R,S,S);g.restore()};
    if(reduce||!px){drawPhoto(1);g.lineWidth=3;g.strokeStyle=ring();g.beginPath();g.arc(cx,cy,R+5,0,Math.PI*2);g.stroke();title.classList.add('on');setTimeout(done,900);return}
    // one particle per few pixels inside the circle; it starts high above, in its own column, and falls into place
    const step=Math.max(4,Math.round(S/56)),parts=[];
    for(let y=0;y<S;y+=step)for(let x=0;x<S;x+=step){const dx=x+step/2-R,dy=y+step/2-R;if(dx*dx+dy*dy>R*R)continue;
      const i=((y|0)*S+(x|0))*4;const col=(x/step|0)%7;   // columns fall in waves, like the streaks in the picture
      parts.push({x:cx-R+x,y:cy-R+y,c:`rgb(${px[i]},${px[i+1]},${px[i+2]})`,from:-40-Math.random()*CH*0.9,delay:0.05+(x/S)*0.32+col*0.012+Math.random()*0.12,len:0.45+Math.random()*0.25})}
    const t0=performance.now(),ease=k=>1-Math.pow(1-k,3);
    const frame=now=>{if(gone)return;const t=(now-t0)/1000;g.clearRect(0,0,CW,CH);
      // glow behind the circle
      const glow=Math.min(1,Math.max(0,(t-0.7)/0.6));if(glow>0){const rg=g.createRadialGradient(cx,cy,R*0.6,cx,cy,R*1.6);rg.addColorStop(0,`rgba(255,122,61,${0.16*glow})`);rg.addColorStop(1,'rgba(88,102,240,0)');g.fillStyle=rg;g.fillRect(0,0,CW,CH)}
      const photo=Math.min(1,Math.max(0,(t-1.0)/0.45));
      if(photo<1)for(const p of parts){const k=Math.min(1,Math.max(0,(t-p.delay)/p.len));if(k<=0)continue;const e=ease(k),y=p.from+(p.y-p.from)*e,stretch=(1-e)*step*7;
        g.globalAlpha=Math.min(1,k*2.2)*(1-photo);g.fillStyle=p.c;g.fillRect(p.x,y-stretch,step*0.86,step*0.86+stretch)}
      g.globalAlpha=1;if(photo>0)drawPhoto(photo);
      const rk=Math.min(1,Math.max(0,(t-0.95)/0.55));
      if(rk>0){g.lineWidth=3;g.strokeStyle=ring();g.shadowColor='rgba(255,122,61,.6)';g.shadowBlur=14*rk;g.beginPath();g.arc(cx,cy,R+6,-Math.PI/2,-Math.PI/2+Math.PI*2*ease(rk));g.stroke();g.shadowBlur=0}
      if(t>1.35)title.classList.add('on');
      if(t<2.3)requestAnimationFrame(frame);else setTimeout(done,250)};
    requestAnimationFrame(frame)}})();
const [CAPTION_SIZE,CAPTION_GAP]=[__CAPTION__];
const DEFAULT_STYLE=__STYLE__, SHARP_MAX=__SHARPMAX__;
const $=s=>document.querySelector(s);
function el(tag,props,...kids){const e=document.createElement(tag);Object.assign(e,props||{});e.append(...kids.flat().filter(k=>k!=null&&k!==false));return e}
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
const store={get(k,d){try{const v=localStorage.getItem('clipper.'+k);return v==null?d:JSON.parse(v)}catch(e){return d}},
  set(k,v){try{localStorage.setItem('clipper.'+k,JSON.stringify(v))}catch(e){}}};
const ICONS={'chevron-left':'M15 6l-6 6 6 6','chevron-right':'M9 6l6 6-6 6',nodes:'M4 5h5v5H4zM15 14h5v5h-5zM9 7.5h3a3 3 0 0 1 3 3V14',crop:'M6 2v14a2 2 0 0 0 2 2h14M18 22V8a2 2 0 0 0-2-2H2',
  post:'M12 15V4m0 0L8 8m4-4 4 4M4 15v4a1 1 0 0 0 1 1h14a1 1 0 0 0 1-1v-4',film:'M4 4h16v16H4zM8 4v16M16 4v16M4 9h4M4 15h4M16 9h4M16 15h4',
  folder:'M3 7a2 2 0 0 1 2-2h4l2 2h8a2 2 0 0 1 2 2v8a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2z',grip:'M9 6h.01M15 6h.01M9 12h.01M15 12h.01M9 18h.01M15 18h.01',
  panel:'M4 4h16v16H4zM15 4v16',side:'M4 4h16v16H4zM9 4v16',play:'M8 5v14l11-7z',pause:'M7 5h4v14H7zM13 5h4v14h-4z',
  bell:'M6 8a6 6 0 0 1 12 0c0 7 3 9 3 9H3s3-2 3-9M10.3 21a1.94 1.94 0 0 0 3.4 0',anim:'M12 3l2.4 5.2 5.6.6-4.2 3.8 1.2 5.6L12 15.4l-5 2.8 1.2-5.6L4 8.8l5.6-.6z'};
function icon(n,s=18){const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg'),p=document.createElementNS(ns,'path');
  for(const [k,v] of Object.entries({viewBox:'0 0 24 24',width:s,height:s,fill:n==='play'||n==='pause'?'currentColor':'none',stroke:'currentColor','stroke-width':n==='grip'?3.2:1.8,'stroke-linecap':'round','stroke-linejoin':'round'}))svg.setAttribute(k,v);
  p.setAttribute('d',ICONS[n]);svg.append(p);return svg}
async function api(url,body){
  const r=await fetch(url,body?{method:'POST',headers:{'Content-Type':'application/json','X-Clipper':'1'},body:JSON.stringify(body)}:undefined);
  const d=await r.json();if(!r.ok)throw new Error(d.error||r.statusText);return d}
async function copyText(t){
  if(navigator.clipboard&&window.isSecureContext){try{await navigator.clipboard.writeText(t);return true}catch(e){}}
  const a=el('textarea',{value:t,readOnly:true});a.style.cssText='position:fixed;top:0;left:0;opacity:0';document.body.append(a);a.focus();a.select();a.setSelectionRange(0,t.length);
  const ok=document.execCommand('copy');a.remove();return ok}
function toast(text){const t=el('div',{className:'toast',textContent:text});document.body.append(t);setTimeout(()=>t.remove(),5000)}
function loader(text){return el('div',{className:'loader'},el('span',{className:'spin'}),el('span',{textContent:text}))}
function fmtBytes(n){if(!n)return '0 B';const u=['B','KB','MB','GB','TB'];let i=0;while(n>=1024&&i<4){n/=1024;i++}return n.toFixed(i>1?1:0)+' '+u[i]}
function fmtT(t){t=Math.max(0,+t||0);const h=Math.floor(t/3600),m=Math.floor(t/60)%60,s=t%60;return (h?h+':'+String(m).padStart(2,'0'):m)+':'+s.toFixed(2).padStart(5,'0')}
function pbar(cls){const i=el('i'),b=el('div',{className:'pbar '+(cls||'')},i);b.set=p=>{i.style.width=Math.max(0,Math.min(100,+p||0))+'%'};return b}
function kv(label){const v=el('b'),r=el('div',{className:'kv'},el('span',{textContent:label}),v);r.set=(t,cls)=>{v.textContent=t==null||t===''?'-':t;v.className=cls||''};return r}
function copyBtn(label,get){const b=el('button',{textContent:label,title:'Copy the '+label.toLowerCase()+' for YouTube'});
  b.onclick=async()=>{const ok=await copyText(get()||'');b.textContent=ok?'Copied':'Copy failed';setTimeout(()=>b.textContent=label,1300)};return b}
function field(label,value){return [el('div',{className:'flabel',textContent:label}),el('div',{className:'field',textContent:value||'-'})]}

// ---------------------------------------------------------------- state
let CLIPS=[], BYID={}, PIPE=null, GROUPS={groups:[],pending:{batches:0}}, SEL=store.get('sel',null), VIEW='pipeline', LOGSEQ=0, LOGS=[], unseen=0;
let lib={movies:[],shows:[]}, folders=[];
const isActive=c=>['queued','working'].includes(c.state)||c.analysis_state==='working'||c.reframe_state==='working'||c.blur_state==='working';
function stage(c){
  if(!c)return {t:'',k:''};
  if(c.state==='queued')return {t:'Queued',k:'mid',p:0};
  if(c.state==='working')return String(c.status).startsWith('Downloading')?{t:'Downloading',k:'work',p:c.progress}:{t:'Cutting',k:'work',p:c.progress};
  if(c.state==='failed')return {t:'Failed',k:'bad'};
  if(c.analysis_state==='working')return {t:'Analysing',k:'work',p:c.analysis_progress};
  if(c.reframe_state==='working')return {t:'Rendering',k:'work',p:c.reframe_progress};
  if(c.blur_state==='working')return {t:'Blurring',k:'work',p:c.blur_progress};
  if(c.verdict==='post')return {t:'Posted',k:'ok'};
  if(c.verdict==='scrap')return {t:'Scrapped',k:'dimk'};
  if(c.analysis_state==='failed'||c.reframe_state==='failed')return {t:'Needs a look',k:'bad'};
  if(c.reframe)return {t:'Reframed',k:'ok'};
  if(c.analysis_state==='done')return {t:'Analysed',k:''};
  return {t:'Cut',k:''}}
function select(id){SEL=id;store.set('sel',id);refresh()}
async function stopClip(id){if(!id)return;try{const r=await api('/api/clip/cancel',{id});toast(r.message)}catch(e){toast(e.message)}refresh()}
async function verdict(id,v){const c=BYID[id];if(!c)return;const next=c.verdict===v?'':v;
  try{await api('/api/clip/verdict',{id,verdict:next});c.verdict=next;toast(next==='post'?'Posted: linked into the post folder.':next==='scrap'?'Scrapped.':'Mark removed.');refresh()}catch(e){toast(e.message)}}
async function renderClip(id){const c=BYID[id];if(!c)return;
  if(c.analysis_state!=='done')return toast('Analyse the clip first (Frame analysis node, or Open editor).');
  try{if(INSP.id===id&&INSP.cs)await api('/api/clip/style',{id,style:INSP.cs});await api('/api/reframe/render',{id});refresh()}catch(e){toast(e.message)}}
async function analyseClip(id){try{await api('/api/reframe/analyze',{id});refresh()}catch(e){toast(e.message)}}

// ---------------------------------------------------------------- faces (live view and editor overlay)
const GREEN='#2bff7a', YELLOW='#ffd23f';
const SKEL=[[0,18,1],[18,23,0],[23,28,0],[28,34,1],[34,40,1],[40,44,0],[44,54,1],[54,62,1]];
function drawFace(g,f,sc,on,ox=0,oy=0){
  const col=on==='guess'?YELLOW:GREEN, [x1,y1,x2,y2]=[f.box[0]*sc+ox,f.box[1]*sc+oy,f.box[2]*sc+ox,f.box[3]*sc+oy], P=i=>[f.dots[i*2]*sc+ox,f.dots[i*2+1]*sc+oy];
  g.lineWidth=on?2.5:1.3;g.strokeStyle=on?col:'rgba(255,255,255,.7)';g.strokeRect(x1,y1,x2-x1,y2-y1);
  if(f.dots.length>=124){g.lineWidth=on?1.5:1;g.strokeStyle=on?col:'rgba(255,255,255,.45)';
    for(const [a,b,loop] of SKEL){g.beginPath();for(let i=a;i<b;i++){const [x,y]=P(i);i===a?g.moveTo(x,y):g.lineTo(x,y)}if(loop)g.closePath();g.stroke()}}
  g.fillStyle=on?col:'rgba(255,255,255,.85)';
  for(let i=0;i<f.dots.length/2;i++){const [x,y]=P(i);g.beginPath();g.arc(x,y,on?2.3:1.5,0,7);g.fill()}
  if(on){g.font='700 12px ui-monospace,monospace';g.fillStyle=col;g.fillText(on==='guess'?'FRAMED':'SPEAKING',x1,Math.max(12,y1-6))}}
// the real frames the analysis is reading, frame by frame, with every face's box and skeleton; the talker is green.
// Every clip keeps its own picture: frames are cached per clip, and a finished clip shows the last frame it analysed.
const LIVECACHE=new Map();
function liveView(cls){
  const cv=el('canvas'),pct=el('b'),tag=el('small'),idle=el('div',{className:'liveidle',textContent:'The frames show up here, one by one, while a clip is analysed.'}),
    label=el('div',{className:'livelabel'},pct,tag),box=el('div',{className:cls},cv,idle,label);
  let id=null,mode=null,seq=null,d=null,img=null,loop=false;
  const paint=()=>{const W=cv.width=Math.max(1,cv.clientWidth),H=cv.height=Math.max(1,cv.clientHeight),g=cv.getContext('2d');
    g.fillStyle='#000';g.fillRect(0,0,W,H);if(!d||!img)return;
    const sc=Math.min(W/d.w,H/d.h),ox=(W-d.w*sc)/2,oy=(H-d.h*sc)/2;
    g.globalAlpha=mode==='live'?1:.8;g.drawImage(img,ox,oy,d.w*sc,d.h*sc);g.globalAlpha=1;
    for(const f of d.faces)if(!f.speaking)drawFace(g,f,sc,false,ox,oy);
    for(const f of d.faces)if(f.speaking)drawFace(g,f,sc,f.speaking,ox,oy)};
  const go=async()=>{if(loop)return;loop=true;
    while(id){const want=id,m=mode;
      if(m==='done'&&d&&LIVECACHE.has(want))break;   // a finished clip's frame never changes
      if(box.isConnected){try{const r=await api('/api/reframe/live?id='+want+'&seq='+(seq??''));
          if(want!==id)continue;
          if(r.seq===-1&&m==='done'){idle.hidden=false;idle.textContent='No saved frame for this analysis (it was made before this update).';break}
          if(r.jpg&&r.seq!==seq){seq=r.seq;const im=new Image();await new Promise(ok=>{im.onload=im.onerror=ok;im.src='data:image/jpeg;base64,'+r.jpg});
            if(want===id){img=im;d=r;idle.hidden=true;LIVECACHE.set(want,{img:im,d:r,seq:r.seq});while(LIVECACHE.size>60)LIVECACHE.delete(LIVECACHE.keys().next().value);paint()}}}catch(e){}}
      await sleep(m==='live'?180:1200)}
    loop=false;if(id&&!(mode==='done'&&LIVECACHE.has(id)))go()};
  if(window.ResizeObserver)new ResizeObserver(paint).observe(box);
  return {box,run(n,m){m=n?(m||'live'):null;if(n===id&&m===mode)return;id=n;mode=m;
      const hit=n&&LIVECACHE.get(n);img=hit?hit.img:null;d=hit?hit.d:null;seq=hit?hit.seq:null;
      idle.hidden=!!img;idle.textContent=!n?'The frames show up here, one by one, while a clip is analysed.':m==='live'?'Waiting for the first frame...':'Loading this clip\'s last analysed frame...';
      box.classList.toggle('on',m==='live');if(m!=='live'){pct.textContent=n?'ANALYSED':'';tag.textContent=n?'last frame it looked at':''}
      paint();if(n)go()},
    set(p){pct.textContent=p>0?'ANALYSING '+p+'%':'LOADING MODELS';tag.textContent=p>=95?'planning the camera':'finding faces, tracking mouths'}}}
// who-talks strip: one colour per speaker, yellow where nobody talks, white ticks at hard cuts
const spkColour=id=>'hsl('+(id*67%360)+' 70% 55%)';
function paintStrip(cv,d,t,keys){const w=cv.clientWidth,h=cv.clientHeight;if(!w)return;if(cv.width!==w||cv.height!==h){cv.width=w;cv.height=h}
  const g=cv.getContext('2d');g.clearRect(0,0,w,h);if(!d)return;const n=d.ts.length,dur=Math.max(d.duration,.1),gs=d.guessed||[];
  for(let k=0;k<n;k++){const a=d.ts[k]/dur*w,b=(k<n-1?d.ts[k+1]:dur)/dur*w;g.fillStyle=d.speakers[k]==null?'#2b2e36':gs[k]?YELLOW:spkColour(d.speakers[k]);g.fillRect(a,3,Math.max(1,b-a),h-6)}
  g.fillStyle='#fff';for(const x of d.cuts)g.fillRect(x/dur*w,0,1,h);
  if(keys){g.fillStyle='#e9a23b';
    for(const [kt] of keys){const x=kt/dur*w;g.beginPath();g.moveTo(x,0);g.lineTo(x+5,6);g.lineTo(x,12);g.lineTo(x-5,6);g.closePath();g.fill()}}
  if(t!=null){g.fillStyle='#ff5a5a';g.fillRect(t/dur*w-1,0,2,h)}}

// ---------------------------------------------------------------- caption style controls (shared by inspector and editors)
let sharpShown=null;
function previewSharp(s){s=+s||0;if(s===sharpShown)return;sharpShown=s;const a=0.18*Math.min(s,5)+0.35*Math.max(0,s-5);
  document.getElementById('clipSharpK').setAttribute('kernelMatrix',[0,-a,0,-a,1+4*a,-a,0,-a,0].map(x=>x.toFixed(3)).join(' '))}
const sharpCss=s=>(+s||0)>0?'url(#clipSharp)':'';
let ACTX=null;
function soundParams(st){const c=(+st.comp||0)/100,d=(+st.dist||0)/100,n=(+st.noise||0)/100,thr=-6-34*c,ratio=1+19*c**1.5,crush=Math.max(0,(d-0.6)/0.4);
  return {c,d,n,thr,ratio,makeup:-thr*(1-1/ratio)*0.5*c,drive:1+9*d**1.5,crush,bits:16-12*crush,noiseDb:-60+45*n}}
function soundFx(video){
  let nodes=null,key='';
  const build=()=>{ACTX=ACTX||new(window.AudioContext||window.webkitAudioContext)();
    const src=ACTX.createMediaElementSource(video),comp=ACTX.createDynamicsCompressor(),make=ACTX.createGain(),shape=ACTX.createWaveShaper(),out=ACTX.createGain(),ng=ACTX.createGain(),noise=ACTX.createBufferSource();
    const buf=ACTX.createBuffer(1,ACTX.sampleRate*2,ACTX.sampleRate),w=buf.getChannelData(0);for(let i=0;i<w.length;i++)w[i]=Math.random()*2-1;
    noise.buffer=buf;noise.loop=true;noise.start();comp.attack.value=0.005;comp.release.value=0.08;comp.knee.value=2.8;
    src.connect(comp);comp.connect(make);make.connect(shape);shape.connect(out);noise.connect(ng);ng.connect(out);out.connect(ACTX.destination);
    nodes={comp,make,shape,ng}};
  return {update(st){const p=soundParams(st);
    if(!nodes){if(!p.c&&!p.d&&!p.n)return;try{build()}catch(e){return}}
    if(ACTX.state==='suspended'&&!video.paused)ACTX.resume().catch(()=>{});
    const k=[st.comp,st.dist,st.noise,video.paused].join();if(k===key)return;key=k;
    nodes.comp.threshold.value=p.c?p.thr:0;nodes.comp.ratio.value=p.c?Math.min(20,p.ratio):1;nodes.make.gain.value=p.c?10**(p.makeup/20):1;
    if(p.d){const N=2048,curve=new Float32Array(N),steps=2**p.bits,mix=0.7*p.crush;
      for(let i=0;i<N;i++){const x=i/(N-1)*2-1,y=Math.tanh(p.drive*x)/Math.sqrt(p.drive);curve[i]=mix?y*(1-mix)+Math.round(y*steps/2)/(steps/2)*mix:y}
      nodes.shape.curve=curve}else nodes.shape.curve=null;
    nodes.ng.gain.value=p.n&&!video.paused?10**(p.noiseDb/20):0}}}
let FONTS=[], fontsLoaded=null;
function loadFonts(){return fontsLoaded=fontsLoaded||api('/api/style').then(d=>{FONTS=d.fonts}).catch(()=>{})}
function applyFont(name){const f=new FontFace('ClipperCaption',"url('/font?family="+encodeURIComponent(name)+"')",{weight:'700'});
  f.load().then(x=>{for(const o of [...document.fonts])if(o!==x&&o.family.replace(/["']/g,'')==='ClipperCaption')document.fonts.delete(o);document.fonts.add(x)}).catch(()=>{})}
function styleControls(st,onChange){
  const font=el('select'),size=el('input',{type:'number',min:24,max:140,step:2,style:'width:70px'}),pos=el('input',{type:'range',min:40,max:92,step:1}),posL=el('span',{className:'dim small'}),
    sharp=el('input',{type:'range',min:0,max:SHARP_MAX,step:0.1}),sharpL=el('span',{className:'dim small'}),flip=el('input',{type:'checkbox'});
  const amount=v=>v<=0?'off':v<=25?'subtle':v<=60?'strong':v<=85?'heavy':'crazy';
  const sound=['noise','comp','dist'].map(k=>({k,input:el('input',{type:'range',min:0,max:100,step:1}),label:el('span',{className:'dim small',style:'min-width:66px'})}));
  const labels=()=>{posL.textContent=st.pos+'% down';sharpL.textContent=(+st.sharp).toFixed(1)+' '+(st.sharp<=0?'off':st.sharp<=2?'subtle':st.sharp<=5?'strong':st.sharp<=8?'heavy':'crazy');
    for(const s of sound)s.label.textContent=(st[s.k]||0)+' '+amount(st[s.k]||0)};
  const sync=()=>{font.replaceChildren(...[...new Set([st.font,...FONTS])].map(f=>el('option',{value:f,textContent:f})));font.value=st.font;size.value=st.size;pos.value=st.pos;
    sharp.value=st.sharp??1;for(const s of sound)s.input.value=st[s.k]||0;flip.checked=!!st.flip;labels()};
  const changed=()=>{const fontChanged=font.value!==st.font;Object.assign(st,{font:font.value,size:Math.min(140,Math.max(24,+size.value||CAPTION_SIZE)),pos:+pos.value,sharp:+sharp.value,flip:flip.checked,...Object.fromEntries(sound.map(s=>[s.k,+s.input.value]))});
    labels();if(fontChanged)applyFont(st.font);onChange&&onChange()};
  font.onchange=size.oninput=size.onchange=pos.oninput=sharp.oninput=changed;for(const s of sound)s.input.oninput=changed;
  flip.onchange=()=>{st.flip_set=true;changed()};   // ticked by hand: YouTube clips keep it (they are not mirrored otherwise)
  const reset=el('button',{className:'ghost',textContent:'Defaults',onclick:()=>{const f=st.font;Object.assign(st,DEFAULT_STYLE);delete st.flip_set;sync();if(f!==st.font)applyFont(st.font);onChange&&onChange()}});
  sync();loadFonts().then(sync);applyFont(st.font);
  const box=el('div',{},
    el('div',{className:'flabel',textContent:'Captions'}),el('div',{className:'bar styles'},font,size),el('div',{className:'bar styles'},el('span',{className:'dim small',textContent:'height'}),pos,posL),
    el('div',{className:'flabel',textContent:'Picture'}),el('div',{className:'bar styles'},el('span',{className:'dim small',textContent:'sharpen'}),sharp,sharpL),el('div',{className:'bar styles'},el('label',{className:'small'},flip,' Mirror left-right')),
    el('div',{className:'flabel',textContent:'Sound'}),...sound.map(s=>el('div',{className:'bar styles'},el('span',{className:'dim small',style:'width:74px',textContent:{noise:'noise',comp:'compression',dist:'distortion'}[s.k]}),s.input,s.label)),
    el('div',{className:'bar'},reset),el('div',{className:'dim small'},'Sound at 0 is untouched. The preview is close; the render is exact.'));
  box.sync=sync;return box}

// ---------------------------------------------------------------- frame: rail, top bar, console
const VIEWS=[['pipeline','Pipeline','nodes'],['animator','Animator','anim'],['editor','Re-edit','crop'],['posted','Posted','post'],['library','Library','film'],['folders','Folders','folder']];
const rail=$('#rail');
for(const [v,label,ic] of VIEWS){const b=el('button',{title:label},icon(ic,20),el('span',{textContent:label}));b.dataset.v=v;b.onclick=()=>setView(v);rail.append(b)}
$('#reeditBtn').onclick=()=>setView('editor');
$('#inspBtn').append(icon('panel',18));$('#sideBtn').append(icon('side',18));$('#bellBtn').append(icon('bell',18));
const bodyEl=document.querySelector('.body');
function panels(){bodyEl.classList.toggle('hideside',store.get('hideside',false));bodyEl.classList.toggle('hideinsp',store.get('hideinsp',false));
  $('#sideBtn').classList.toggle('off',store.get('hideside',false));$('#inspBtn').classList.toggle('off',store.get('hideinsp',false)&&innerWidth>1200);
  setTimeout(()=>BOARDS.forEach(b=>b.redraw()),260)}
$('#sideBtn').onclick=()=>{store.set('hideside',!store.get('hideside',false));panels()};
$('#inspBtn').onclick=()=>{if(innerWidth<=1200)$('#insp').classList.toggle('show');else{store.set('hideinsp',!store.get('hideinsp',false));panels()}};
// Chrome notifications: Chrome only allows them on https or on localhost
function bellState(){const ok='Notification' in window&&Notification.permission==='granted';$('#bellBtn').classList.toggle('on',ok);$('#bellBtn').title=ok?'Chrome notifications are on':'Turn on Chrome notifications'}
$('#bellBtn').onclick=async()=>{if(!('Notification' in window))return toast('This browser has no notifications.');
  if(!window.isSecureContext)return toast('Chrome only allows notifications on https or localhost. Open Clipper through your PUBLIC_URL (https), or add this address in chrome://flags/#unsafely-treat-insecure-origin-as-secure and relaunch Chrome.');
  const r=await Notification.requestPermission();bellState();toast(r==='granted'?'Notifications are on.':'Notifications are blocked for this site (click the lock icon in the address bar to allow them).')};
let NOTESEQ=-1;
function showNotes(p){if(NOTESEQ<0){NOTESEQ=p.note_seq;return}
  for(const n of p.notes){if(n.seq<=NOTESEQ)continue;NOTESEQ=n.seq;toast(n.title+': '+n.body);
    if('Notification' in window&&Notification.permission==='granted'){try{const x=new Notification(n.title,{body:n.body,icon:'/icon.jpg',tag:'clipper-'+n.seq});x.onclick=()=>{window.focus();x.close()}}catch(e){}}}}
$('#cancelBtn').onclick=async()=>{if(!confirm('Stop every job? Queued and running cuts, downloads, analyses, renders, zips and Telegram sends all stop. Finished clips are kept.'))return;
  const b=$('#cancelBtn');b.disabled=true;b.classList.add('busy');try{toast((await api('/api/cancel',{})).summary)}catch(e){toast(e.message)}b.disabled=false;b.classList.remove('busy');refresh()};
const consoleEl=$('#console');if(store.get('console',false))consoleEl.classList.add('open');
$('#consoleHead').onclick=()=>{consoleEl.classList.toggle('open');store.set('console',consoleEl.classList.contains('open'));unseen=0;drawConsole(true)};
let drawnSeq=-1;
function drawConsole(force){const body=$('#consoleBody'),open=consoleEl.classList.contains('open');
  if(open)unseen=0;$('#consoleCount').textContent=open||!unseen?'':unseen;
  if(!open)return;const atEnd=body.scrollTop+body.clientHeight>=body.scrollHeight-10;
  if(force||drawnSeq!==LOGSEQ){drawnSeq=LOGSEQ;body.replaceChildren(...LOGS.map(([,t,line])=>el('div',{},el('span',{textContent:t}),line)));if(atEnd||force)body.scrollTop=body.scrollHeight}}
function drawTop(){const s=PIPE&&PIPE.storage,chip=$('#driveChip');if(!s)return;
  chip.className='chip '+(!s.ok?'bad':s.on_drive?'ok':'mid');
  chip.lastChild.textContent=s.on_drive?(s.mounted?s.drive+(s.free?' · '+fmtBytes(s.free)+' free':''):s.drive+' missing'):'Local storage';chip.title=s.note||s.root;
  const v=VIEWS.find(x=>x[0]===VIEW),ap=VIEW==='animator'&&aproj();
  $('#crumb').textContent='Clipper / '+(v?v[1]:'')+(ap?' / '+ap.title:SEL&&BYID[SEL]&&(VIEW==='pipeline'||VIEW==='editor')?' / '+BYID[SEL].title:'')}

// ---------------------------------------------------------------- side panels
function clipRow(c){
  const dot=el('i',{className:'sd'}),title=el('div',{className:'rt'}),meta=el('div',{className:'rm'}),pb=pbar('thin'),
    row=el('div',{className:'row'},dot,el('div',{className:'rc'},title,meta,pb));
  row.onclick=()=>select(c.id);row.ondblclick=()=>{select(c.id);setView('editor')};
  row.upd=c=>{const s=stage(c);dot.className='sd '+s.k;title.textContent=c.title;meta.textContent=[c.label,c.length?c.length+'s':'',s.t].filter(Boolean).join(' · ');
    pb.hidden=s.p==null;if(s.p!=null)pb.set(s.p);row.classList.toggle('sel',c.id===SEL)};
  row.upd(c);return row}
function clipsSide(){
  let f=store.get('filter','All');const rows={};
  const seg=el('div',{className:'seg'},...['All','Active','Done','Failed'].map(n=>{const b=el('button',{textContent:n});b.dataset.f=n;b.onclick=()=>{f=n;store.set('filter',n);draw()};return b}));
  const scrap=el('input',{type:'checkbox'}),count=el('span',{className:'dim'}),list=el('div');list.dataset.ids='#';scrap.onchange=()=>draw();
  const root=el('div',{},el('div',{className:'sh'},el('b',{textContent:'Clips'}),count),el('div',{className:'sfil'},seg,el('label',{className:'dim small'},scrap,' scrapped')),el('div',{className:'sbody'},list));
  const failed=c=>c.state==='failed'||c.analysis_state==='failed'||c.reframe_state==='failed';
  const draw=()=>{for(const b of seg.children)b.classList.toggle('on',b.dataset.f===f);
    const want=CLIPS.filter(c=>(scrap.checked||c.verdict!=='scrap')&&(f==='All'||(f==='Active'&&isActive(c))||(f==='Done'&&c.state==='done'&&!isActive(c)&&!failed(c))||(f==='Failed'&&failed(c))));
    count.textContent=want.length;
    const nodes=want.map(c=>{let r=rows[c.id];if(!r)r=rows[c.id]=clipRow(c);else r.upd(c);return r});
    const ids=want.map(c=>c.id).join()||'-';
    if(ids!==list.dataset.ids){list.dataset.ids=ids;list.replaceChildren(...(nodes.length?nodes:[el('div',{className:'empty',textContent:f==='All'?'No clips yet. Paste a shorts.json into the Shows or Podcasts node.':'Nothing here.'})]))}};
  return {el:root,draw}}
function uploadZip(file,bar,msg){
  if(!file)return;if(!/\.zip$/i.test(file.name)){msg.textContent='Drop a .zip file.';return}
  const x=new XMLHttpRequest();x.open('POST','/api/redit/upload');x.setRequestHeader('X-Clipper','1');x.setRequestHeader('X-Name',file.name.replace(/[^\w .()-]/g,''));x.setRequestHeader('Content-Type','application/zip');
  bar.hidden=false;bar.set(0);msg.textContent='Uploading '+file.name+'...';
  x.upload.onprogress=e=>{if(e.lengthComputable){bar.set(e.loaded/e.total*100);msg.textContent='Uploading '+fmtBytes(e.loaded)+' of '+fmtBytes(e.total)+(e.loaded>=e.total?' (unpacking)':'')}};
  x.onload=()=>{bar.hidden=true;let d={};try{d=JSON.parse(x.responseText)}catch(e){}
    if(x.status!==200){msg.textContent=d.error||('Upload failed ('+x.status+')');return}
    msg.textContent=d.known+' known clip'+(d.known===1?'':'s')+' found, '+d.imported+' new video'+(d.imported===1?'':'s')+' imported'+(d.imported?' (they are being cut now)':'')+'.';
    if(d.ids&&d.ids.length)select(d.ids[0]);loadRedit()};
  x.onerror=()=>{bar.hidden=true;msg.textContent='Upload failed (network).'};x.send(file)}
let REDIT=[];
async function loadRedit(){try{REDIT=(await api('/api/redit')).sessions}catch(e){}refresh()}
function editorSide(){
  const input=el('input',{type:'file',accept:'.zip,application/zip',hidden:true}),bar=pbar(),msg=el('div',{className:'small dim',style:'padding:0 10px'});bar.hidden=true;
  const drop=el('div',{className:'drop'},el('div',{},icon('post',20)),el('div',{textContent:'Drop a zip of clips here, or click'}),el('div',{className:'small',textContent:'Zips made by Clipper open with their analysis and captions'}));
  drop.onclick=()=>input.click();input.onchange=()=>{uploadZip(input.files[0],bar,msg);input.value=''};
  drop.ondragover=e=>{e.preventDefault();drop.classList.add('over')};drop.ondragleave=()=>drop.classList.remove('over');
  drop.ondrop=e=>{e.preventDefault();drop.classList.remove('over');uploadZip(e.dataTransfer.files[0],bar,msg)};
  const list=el('div'),rows={};let key='';
  const root=el('div',{},el('div',{className:'sh'},el('b',{textContent:'Re-edit'})),drop,el('div',{style:'padding:0 10px'},bar),msg,el('div',{className:'sbody'},list),input);
  const draw=()=>{const groups=[];const cur=BYID[SEL];
    if(cur&&!REDIT.some(s=>s.ids.includes(cur.id)))groups.push(['Open now',[cur]]);
    for(const s of REDIT)groups.push([s.name+' · '+new Date(s.created*1000).toLocaleDateString(),s.ids.map(i=>BYID[i]).filter(Boolean)]);
    const k=groups.map(([h,cs])=>h+cs.map(c=>c.id).join()).join('|');
    const nodes=groups.flatMap(([h,cs])=>[el('div',{className:'group-h',textContent:h}),...cs.map(c=>{let r=rows[c.id];if(!r)r=rows[c.id]=clipRow(c);else r.upd(c);return r})]);
    if(k!==key){key=k;list.replaceChildren(...(nodes.length?nodes:[el('div',{className:'empty',textContent:'Nothing here yet.'})]))}};
  return {el:root,draw,drop:(f)=>uploadZip(f,bar,msg)}}
function postedSide(){const info=el('div',{className:'small dim',style:'padding:10px 12px'});
  return {el:el('div',{},el('div',{className:'sh'},el('b',{textContent:'Posted'})),info),draw(){const s=PIPE&&PIPE.storage;
    info.replaceChildren(el('p',{textContent:'Shorts you mark Post (green) are linked into:'}),el('div',{className:'field',textContent:s?s.dirs.post:''}),
      el('p',{textContent:'Drag a row from the list onto YouTube Studio\'s upload box, or onto your desktop. Each row has Title and Desc copy buttons.'}),
      el('p',{textContent:'Chrome only: hover a row until it says Ready to drag, so the video is already loaded when you drop it.'}))}}}

// ---------------------------------------------------------------- node boards (Pipeline and Animator): drag nodes, pan, zoom
const BOARDS=[];
function makeBoard(spec){
  const B={nodes:{},paths:null,zoom:store.get('zoom.'+spec.key,1),home:{},h:spec.h};
  const ns='http://www.w3.org/2000/svg',svg=document.createElementNS(ns,'svg');svg.setAttribute('class','wires');
  const board=el('div',{className:'board'},svg);board.style.width=spec.w+'px';board.style.height=spec.h+'px';
  const zwrap=el('div',{className:'zwrap'},board),zl=el('span',{className:'zl'});
  const center=()=>$('#center');
  function makeNode(id){const [x,y,w,title]=spec.defs[id],pos=store.get(spec.key,{})[id]||[x,y];B.home[id]=[pos[0],pos[1]];
    const tag=el('span',{className:'tag'}),body=el('div',{className:'nb'}),head=el('div',{className:'nh'},el('i',{className:'dia'}),el('span',{textContent:title}),tag);
    const n=el('div',{className:'node'},head,body);n.style.cssText=`left:${pos[0]}px;top:${pos[1]}px;width:${w}px`;
    if(spec.wires.some(([,b])=>b===id))n.append(el('i',{className:'port in'}));if(spec.wires.some(([a])=>a===id))n.append(el('i',{className:'port out'}));
    const N={id,el:n,body,active:false,setTag(t,k){tag.textContent=t;tag.className='tag '+(k||'');N.active=k==='work';n.classList.toggle('hot',N.active)}};
    head.onpointerdown=e=>{if(e.button!==0||e.target.closest('button,input,select,textarea,a'))return;e.preventDefault();head.setPointerCapture(e.pointerId);
      const sx=e.clientX,sy=e.clientY,ox=n.offsetLeft,oy=n.offsetTop,z=B.zoom;n.classList.add('drag');
      head.onpointermove=ev=>{n.style.left=Math.max(0,ox+(ev.clientX-sx)/z)+'px';n.style.top=Math.max(0,oy+(ev.clientY-sy)/z)+'px';drawWires()};
      head.onpointerup=head.onpointercancel=()=>{head.onpointermove=null;n.classList.remove('drag');B.home[id]=[n.offsetLeft,n.offsetTop];const all=store.get(spec.key,{});all[id]=B.home[id];store.set(spec.key,all);layout(id)}};
    return N}
  function drawWires(){
    if(!B.paths){B.paths=spec.wires.map(()=>document.createElementNS(ns,'path'));svg.replaceChildren(...B.paths)}
    spec.wires.forEach(([a,b],i)=>{const A=B.nodes[a].el,Bn=B.nodes[b].el,x1=A.offsetLeft+A.offsetWidth,y1=A.offsetTop+22,x2=Bn.offsetLeft,y2=Bn.offsetTop+22,dx=Math.max(60,Math.abs(x2-x1)*.5),p=B.paths[i];
      const d=`M${x1} ${y1} C${x1+dx} ${y1},${x2-dx} ${y2},${x2} ${y2}`,cls=B.nodes[a].active||B.nodes[b].active?'w on':'w';
      if(p.getAttribute('d')!==d)p.setAttribute('d',d);if(p.getAttribute('class')!==cls)p.setAttribute('class',cls)})}
  // nodes never overlap: each keeps its home spot (where you put it), and a node that would cover one above it slides down
  // just below it; when content shrinks they move back up. Runs whenever any node changes size.
  const GAP=18;let lt=0;
  function layout(pinned){
    const ids=Object.keys(B.nodes).sort((a,b)=>a===pinned?-1:b===pinned?1:(B.home[a][1]-B.home[b][1])||(B.home[a][0]-B.home[b][0]));
    const placed=[];let bottom=0;
    for(const id of ids){const n=B.nodes[id].el,[x,hy]=B.home[id],w=n.offsetWidth,h=n.offsetHeight;let y=hy,moved=true;
      while(moved){moved=false;for(const q of placed){if(x<q.x+q.w+GAP&&q.x<x+w+GAP&&y<q.y+q.h+GAP&&q.y<y+h+GAP){y=q.y+q.h+GAP;moved=true}}}
      if(!n.classList.contains('drag')&&n.offsetTop!==y)n.style.top=y+'px';placed.push({x,y,w,h});bottom=Math.max(bottom,y+h)}
    const nh=Math.max(spec.h,bottom+80);if(nh!==B.h){B.h=nh;board.style.height=nh+'px';applyZoom()}
    const t0=performance.now();cancelAnimationFrame(lt);const tick=()=>{drawWires();if(performance.now()-t0<300)lt=requestAnimationFrame(tick)};tick()}
  let lq=0;const ro=new ResizeObserver(()=>{cancelAnimationFrame(lq);lq=requestAnimationFrame(()=>layout())});
  // zoom: the board is scaled with a transform; the wrapper takes the scaled size so the page scrolls correctly
  const applyZoom=()=>{board.style.transform=`scale(${B.zoom})`;zwrap.style.width=spec.w*B.zoom+'px';zwrap.style.height=B.h*B.zoom+'px';zl.textContent=Math.round(B.zoom*100)+'%';store.set('zoom.'+spec.key,B.zoom)};
  const setZoom=(z,cx,cy)=>{const c=center(),old=B.zoom;z=Math.min(1.6,Math.max(0.25,z));if(Math.abs(z-old)<1e-3)return;
    if(cx==null){cx=c.clientWidth/2;cy=c.clientHeight/2}
    const px=(c.scrollLeft+cx)/old,py=(c.scrollTop+cy)/old;B.zoom=z;applyZoom();c.scrollLeft=px*z-cx;c.scrollTop=py*z-cy};
  const fit=()=>{const c=center();let r=0,bt=0;for(const N of Object.values(B.nodes)){r=Math.max(r,N.el.offsetLeft+N.el.offsetWidth);bt=Math.max(bt,N.el.offsetTop+N.el.offsetHeight)}
    setZoom(Math.min((c.clientWidth-30)/Math.max(r+20,1),(c.clientHeight-50)/Math.max(bt+20,1)));c.scrollLeft=0;c.scrollTop=0};
  const reset=el('button',{className:'ghost',textContent:'Reset layout',onclick:()=>{store.set(spec.key,{});for(const [id,N] of Object.entries(B.nodes)){const [x,y]=spec.defs[id];B.home[id]=[x,y];N.el.style.left=x+'px';N.el.style.top=y+'px'}layout()}});
  const tools=el('div',{className:'btools'},el('div',{},reset,el('button',{className:'ghost',textContent:'−',title:'Zoom out (Ctrl + scroll)',onclick:()=>setZoom(B.zoom/1.2)}),zl,
    el('button',{className:'ghost',textContent:'+',title:'Zoom in (Ctrl + scroll)',onclick:()=>setZoom(B.zoom*1.2)}),el('button',{className:'ghost',textContent:'Fit',title:'Fit every node on screen',onclick:fit}),
    el('button',{className:'ghost',textContent:'100%',onclick:()=>setZoom(1)})));
  for(const id of Object.keys(spec.defs)){B.nodes[id]=makeNode(id);board.append(B.nodes[id].el);ro.observe(B.nodes[id].el)}
  const ups=spec.setup(B.nodes);
  // drag the empty canvas to pan; Ctrl (or a pinch) + scroll zooms around the pointer
  const pan=e=>{if(e.target!==board&&e.target!==zwrap&&e.target!==svg)return;const c=center(),sx=e.clientX,sy=e.clientY,ox=c.scrollLeft,oy=c.scrollTop,t=e.currentTarget;t.setPointerCapture(e.pointerId);t.style.cursor='grabbing';
    t.onpointermove=ev=>{c.scrollLeft=ox-(ev.clientX-sx);c.scrollTop=oy-(ev.clientY-sy)};t.onpointerup=t.onpointercancel=()=>{t.onpointermove=null;t.style.cursor=''}};
  zwrap.onpointerdown=pan;
  const root=el('div',{},tools,zwrap);
  root.addEventListener('wheel',e=>{if(!e.ctrlKey&&!e.metaKey)return;e.preventDefault();const r=center().getBoundingClientRect();setZoom(B.zoom*Math.exp(-e.deltaY*0.0016),e.clientX-r.left,e.clientY-r.top)},{passive:false});
  applyZoom();
  B.el=root;B.redraw=drawWires;B.update=()=>{if(!spec.ready())return;const s=spec.sel();for(const f of Object.values(ups))f(s);drawWires()};
  BOARDS.push(B);return B}

const NODE_DEFS={storage:[40,40,280,'Storage'],shows:[40,250,330,'Shows'],podcasts:[40,760,330,'Podcasts'],subs:[430,40,300,'Find subtitles'],
  download:[430,360,300,'Download'],cut:[430,560,300,'Cut'],models:[790,40,310,'Models'],analysis:[790,250,380,'Frame analysis'],
  render:[1230,40,300,'Reframe render'],output:[1230,300,300,'Output'],zip:[1590,40,330,'Zip'],net:[1590,470,310,'Network']};
const WIRES=[['shows','subs'],['podcasts','subs'],['podcasts','download'],['subs','cut'],['download','cut'],['storage','cut'],['cut','analysis'],
  ['models','analysis'],['analysis','render'],['render','output'],['render','zip'],['zip','net'],['output','net']];
function buildBoard(){
  return makeBoard({key:'nodes',defs:NODE_DEFS,wires:WIRES,w:1960,h:1260,ready:()=>!!PIPE,sel:()=>BYID[SEL],
    setup:N=>({storage:nodeStorage(N.storage),shows:nodeShows(N.shows),podcasts:nodePodcasts(N.podcasts),subs:nodeSubs(N.subs),
      download:nodeDownload(N.download),cut:nodeCut(N.cut),models:nodeModels(N.models),analysis:nodeAnalysis(N.analysis),
      render:nodeRender(N.render),output:nodeOutput(N.output),zip:nodeZip(N.zip),net:nodeNet(N.net)})})}
function nodeStorage(N){const path=kv('Folder'),drive=kv('Drive'),pb=pbar('grn'),free=kv('Free'),note=el('div',{className:'small warn'});
  N.body.append(path,drive,pb,free,note);
  return ()=>{const s=PIPE.storage;path.set(s.root);drive.set(s.drive+(s.mounted?' mounted':' not mounted'),s.mounted?'ok':'bad');
    if(s.total){pb.hidden=false;pb.set(100-s.free/s.total*100);free.set(fmtBytes(s.free)+' of '+fmtBytes(s.total))}else{pb.hidden=true;free.set('-')}
    note.textContent=s.note||'';N.setTag(!s.ok?'Missing':s.on_drive?'Mounted':'Local',!s.ok?'bad':s.on_drive?'ok':'mid')}}
function nodeShows(N){
  const msg=el('div',{className:'small dim'}),pb=pbar('org'),eps=el('div',{className:'mini'}),copy=el('button',{textContent:'Copy prompt',disabled:true}),reroll=el('button',{textContent:'Random batch'});
  const paste=el('textarea',{placeholder:"Paste Claude's shorts.json here",spellcheck:false,value:store.get('draft.today','')});
  const deliver=el('select',{title:'Zip: every short is still rendered on its own and shows up as it is done; the zip is made after the last one'},
    el('option',{value:'single',textContent:'One by one'}),el('option',{value:'zip',textContent:'Zip at the end'}));
  const go=el('button',{className:'main',textContent:'Queue'}),test=el('button',{textContent:'Test 1',title:'Only the first short in the JSON'}),note=el('div',{className:'small'});
  paste.oninput=()=>store.set('draft.today',paste.value);pb.hidden=true;
  N.body.append(msg,pb,eps,el('div',{className:'bar'},copy,reroll),paste,el('div',{className:'bar'},deliver,go,test),note);
  let script='',loaded=false,following=false;
  const show=d=>{const j=d.job,b=d.batch,busy=j.state==='working';pb.hidden=!busy;pb.set(j.progress);reroll.disabled=busy;reroll.classList.toggle('busy',busy);
    if(busy){msg.textContent=(j.message||'Picking episodes...')+' · '+j.progress+'%';N.setTag('Picking','work')}
    else if(j.state==='failed'){msg.textContent=j.error+' (press Random batch to try again)';N.setTag('Error','bad')}
    if(b){script=b.text;copy.disabled=false;
      if(!busy&&j.state!=='failed'){msg.textContent=b.date+' · copy the prompt, give it to Claude, paste the JSON it makes below.';N.setTag(b.episodes.length+' episodes','ok')}
      eps.replaceChildren(...b.episodes.map(e=>el('div',{className:'mrow',title:e.path},el('span',{textContent:e.label}),el('span',{className:'dim',textContent:e.fresh+' lines'}))))}
    else copy.disabled=true};
  const follow=async first=>{if(following)return;following=true;
    try{let d=first||await api('/api/today');while(true){show(d);if(d.job.state!=='working')break;await sleep(900);d=await api('/api/today')}}
    catch(e){msg.textContent=e.message;N.setTag('Error','bad')}following=false};
  copy.onclick=async()=>{const ok=await copyText(script);copy.textContent=ok?'Copied':'Copy failed';setTimeout(()=>copy.textContent='Copy prompt',1500)};
  reroll.onclick=async()=>{reroll.disabled=true;try{follow(await api('/api/today',{reroll:true}))}catch(e){msg.textContent=e.message;reroll.disabled=false}};
  const queue=async only=>{go.disabled=test.disabled=true;(only?test:go).classList.add('busy');note.className='small dim';note.textContent='Checking the JSON...';
    try{const d=await api('/api/queue',{json:paste.value,test:!!only,mode:deliver.value});note.className='small';
      note.replaceChildren(el('div',{textContent:'Queued '+d.added+(only?' test clip':' clips')+(d.added&&!only&&deliver.value==='zip'?', zipped after the last one':'')+'.'+(d.skipped.length?' Skipped '+d.skipped.length+':':'')}),
        ...d.skipped.map(s=>el('div',{className:'dim',textContent:'- '+s})));
      if(d.added){paste.value='';store.set('draft.today','');if(d.ids&&d.ids.length)select(d.ids[0]);follow()}}
    catch(e){note.className='small bad';note.textContent=e.message}
    go.disabled=test.disabled=false;go.classList.remove('busy');test.classList.remove('busy')};
  go.onclick=()=>queue(false);test.onclick=()=>queue(true);
  return ()=>{if(!loaded){loaded=true;follow()}else if(!following&&PIPE.showpick&&PIPE.showpick.state==='working')follow()}}
function nodePodcasts(N){
  const msg=el('div',{className:'small dim'}),pb=pbar('org'),eps=el('div',{className:'mini'}),copy=el('button',{textContent:'Copy prompt',disabled:true}),pick=el('button',{textContent:'Pick 3 podcasts'});
  const paste=el('textarea',{placeholder:"Paste Claude's shorts.json for the podcasts",spellcheck:false,value:store.get('draft.pod','')});
  const add=el('button',{className:'main',textContent:'Add, wait for Done',title:'Holds these until you press Done, so you can do more rounds first'}),test=el('button',{textContent:'Test 1',title:'Only the first short; only its video is downloaded'}),note=el('div',{className:'small'});
  const wait=el('div',{className:'boxed',hidden:true}),waitT=el('div',{className:'small'}),more=el('button',{textContent:'Another 3'}),done=el('button',{className:'go on',textContent:'Done, start'}),forget=el('button',{className:'ghost',textContent:'Forget them'});
  wait.append(waitT,el('div',{className:'bar'},more,done,forget));paste.oninput=()=>store.set('draft.pod',paste.value);pb.hidden=true;
  N.body.append(msg,pb,eps,el('div',{className:'bar'},copy,pick),paste,el('div',{className:'bar'},add,test),note,wait);
  let script='',loaded=false,following=false;
  const showWaiting=p=>{wait.hidden=!p||!p.batches;if(p&&p.batches)waitT.textContent=p.shorts+' podcast shorts from '+p.batches+' batch'+(p.batches>1?'es':'')+' are waiting. Another round, or start them?'};
  const show=d=>{const b=d.batch,j=d.job,st=d.status;pb.hidden=j.state!=='working';pb.set(j.progress);pick.disabled=j.state==='working';pick.classList.toggle('busy',j.state==='working');showWaiting(d.pending);
    if(!st.ok){msg.textContent='Podcasts need: '+st.missing.join(', ');eps.replaceChildren(el('pre',{textContent:st.hint}));N.setTag('Setup','bad');return}
    if(j.state==='working'){msg.textContent=(j.message||'Picking podcasts...')+' · '+j.progress+'%';N.setTag('Picking','work')}
    else if(j.state==='failed'&&!b){msg.textContent=j.error;N.setTag('Error','bad')}
    if(!b){copy.disabled=true;if(j.state!=='working'&&j.state!=='failed'){msg.textContent='No podcasts picked yet.';N.setTag('Idle','')}return}
    script=b.text;copy.disabled=false;
    if(j.state!=='working'){msg.textContent='Copy, give it to Claude, paste the JSON back, Add. Press Done when you have enough; they come back as one zip.';N.setTag(b.episodes.length+' episodes','ok')}
    eps.replaceChildren(...b.episodes.map(e=>el('div',{className:'mrow',title:e.path},el('span',{textContent:e.channel+' · '+e.title}),el('a',{href:e.url,target:'_blank',rel:'noopener',textContent:'YouTube'}))))};
  const load=async()=>{if(following)return;following=true;
    try{let d=await api('/api/podcasts');while(true){show(d);if(d.job.state!=='working')break;await sleep(1500);d=await api('/api/podcasts')}}catch(e){msg.textContent=e.message;N.setTag('Error','bad')}
    following=false};
  pick.onclick=async()=>{try{await api('/api/podcasts',{reroll:true})}catch(e){msg.textContent=e.message;return}load()};
  more.onclick=()=>pick.onclick();
  copy.onclick=async()=>{const ok=await copyText(script);copy.textContent=ok?'Copied':'Copy failed';setTimeout(()=>copy.textContent='Copy prompt',1500)};
  const queue=async only=>{add.disabled=test.disabled=true;(only?test:add).classList.add('busy');note.className='small dim';note.textContent='Checking the JSON...';
    try{if(!only){const d=await api('/api/podpending',{json:paste.value});paste.value='';store.set('draft.pod','');note.className='small';
        note.textContent='Added '+d.added+' podcast shorts. Do another 3, or press Done to start.';showWaiting(d);load()}
      else{const d=await api('/api/queue',{json:paste.value,test:true,mode:'single'});note.className='small';
        note.replaceChildren(el('div',{textContent:'Queued '+d.added+' test clip. The episode downloads first (720p).'+(d.skipped.length?' Skipped '+d.skipped.length+':':'')}),...d.skipped.map(s=>el('div',{className:'dim',textContent:'- '+s})));
        if(d.added){paste.value='';store.set('draft.pod','');if(d.ids&&d.ids.length)select(d.ids[0])}}}
    catch(e){note.className='small bad';note.textContent=e.message}
    add.disabled=test.disabled=false;add.classList.remove('busy');test.classList.remove('busy')};
  add.onclick=()=>queue(false);test.onclick=()=>queue(true);
  done.onclick=async()=>{done.disabled=true;done.classList.add('busy');
    try{const d=await api('/api/podpending/done',{});note.className='small';note.replaceChildren(el('div',{textContent:'Started '+d.added+' podcast shorts. They come back as one zip (see the Zip node).'+(d.skipped.length?' Skipped '+d.skipped.length+':':'')}),...d.skipped.map(s=>el('div',{className:'dim',textContent:'- '+s})));showWaiting({batches:0})}
    catch(e){note.className='small bad';note.textContent=e.message}done.disabled=false;done.classList.remove('busy')};
  forget.onclick=async()=>{if(!confirm('Forget the podcast shorts that are waiting to start?'))return;try{showWaiting(await api('/api/podpending/clear',{}))}catch(e){toast(e.message)}};
  return ()=>{if(!loaded){loaded=true;load()}else if(!following&&PIPE.podpick&&PIPE.podpick.state==='working')load();showWaiting(GROUPS.pending)}}
function nodeSubs(N){const finder=kv('Finder'),file=kv('File'),track=kv('Clip track'),note=el('div',{className:'small warn'}),asr=kv('Whisper'),pb=pbar('org'),asrMsg=el('div',{className:'small dim'});
  N.body.append(finder,file,track,note,el('div',{className:'sep'}),asr,pb,asrMsg);
  return c=>{const f=PIPE.subfind,a=PIPE.asr,recent=f.at&&Date.now()/1000-f.at<4,noCap=c&&c.caption_note&&c.caption_note.startsWith('No captions');
    finder.set(f.message||'Idle');file.set(f.file||'-');
    track.set(c?(c.imported?'none (imported video)':c.podcast?'YouTube captions':c.track_label||c.track):'select a clip');
    note.textContent=c&&c.caption_note||'';note.className='small '+(noCap?'bad':'warn');
    asr.set(a.available?(a.state==='working'?'transcribing':'on · '+a.waiting+' waiting'):'off',a.available?'ok':'');
    pb.hidden=a.state!=='working';pb.set(a.progress);
    asrMsg.textContent=a.available?((a.state==='working'?a.file+': ':'')+(a.message||'')+(a.error?' Last error: '+a.error:'')):'Episodes with only picture subtitles (PGS) are skipped. To transcribe them instead: '+a.hint;
    N.setTag(a.state==='working'?'Transcribing':recent?'Searching':noCap?'No captions':'Ready',a.state==='working'||recent?'work':noCap?'bad':'ok')}}
function nodeDownload(N){const src=kv('Source'),st=kv('State'),pb=pbar(),line=el('div',{className:'path dim'});N.body.append(src,st,pb,line);
  return c=>{if(!c){src.set('-');st.set('select a clip');pb.hidden=true;line.textContent='';N.setTag('Idle','');return}
    const dl=c.state==='working'&&String(c.status).startsWith('Downloading');
    src.set(c.podcast?'YouTube (720p)':c.imported?'Imported from a zip':'Library');pb.hidden=!dl;pb.set(c.progress);
    st.set(dl?c.status:c.podcast?(c.state==='queued'?'waiting for its turn':'downloaded'):'on disk');
    line.replaceChildren(c.podcast&&c.url?el('a',{href:c.url,target:'_blank',rel:'noopener',textContent:c.url}):document.createTextNode(c.file||''));
    N.setTag(dl?'Downloading':c.podcast?(c.state==='queued'?'Waiting':'Done'):'Local',dl?'work':c.podcast&&c.state!=='queued'?'ok':'')}}
function nodeCut(N){const st=kv('State'),len=kv('Length'),pb=pbar(),segs=el('div',{className:'mini mn'}),trim=el('button',{textContent:'Trim'}),stop=el('button',{className:'danger',textContent:'Stop'});
  N.body.append(st,len,pb,segs,el('div',{className:'bar'},trim,stop));let sk='';
  trim.onclick=()=>{const c=BYID[SEL];if(c)editClip(c,refresh)};stop.onclick=()=>stopClip(SEL);
  return c=>{if(!c){st.set('select a clip');len.set('-');pb.hidden=true;segs.replaceChildren();sk='';trim.disabled=stop.disabled=true;N.setTag('Idle','');return}
    const s=stage(c),working=c.state==='working'&&!String(c.status).startsWith('Downloading');
    st.set(c.state==='failed'?c.error:c.state==='done'?(c.error||'done'):c.status,c.state==='failed'?'bad':'');len.set(c.length?c.length+' s':'-');
    pb.hidden=!working;pb.set(c.progress);
    const k=JSON.stringify(c.segments);if(k!==sk){sk=k;const list=c.segments.slice(0,8).map(([a,b])=>el('div',{className:'mrow'},el('span',{textContent:fmtT(a)+' to '+fmtT(b)}),el('span',{className:'dim',textContent:(b-a).toFixed(1)+'s'})));
      if(c.segments.length>8)list.push(el('div',{className:'dim',textContent:'+ '+(c.segments.length-8)+' more parts'}));segs.replaceChildren(...list)}
    trim.disabled=!c.output||isActive(c);stop.disabled=!isActive(c);
    N.setTag(c.state==='queued'?'Queued':working?'Cutting':c.state==='failed'?'Failed':c.state==='done'?'Done':s.t,working?'work':c.state==='failed'?'bad':c.state==='done'?'ok':c.state==='queued'?'mid':'')}}
function nodeModels(N){const pb=pbar('org'),msg=el('div',{className:'small dim'}),miss=el('pre',{hidden:true}),load=el('button',{textContent:'Load models'});
  N.body.append(pb,msg,miss,el('div',{className:'bar'},load));
  load.onclick=async()=>{load.disabled=true;try{await api('/api/models/load',{})}catch(e){toast(e.message)}refresh()};
  return ()=>{const m=PIPE.models,v=PIPE.vision;pb.set(m.progress);msg.textContent=m.error||m.message;msg.className='small '+(m.error?'bad':'dim');
    miss.hidden=v.ok;miss.textContent=v.ok?'':'Missing:\n'+(v.hint||'ffmpeg');load.disabled=!v.ok||m.state==='working'||m.state==='ready';load.textContent=m.state==='ready'?'Loaded':'Load models';
    N.setTag({idle:'Not loaded',working:'Loading',ready:'Ready',failed:'Failed'}[m.state]||m.state,{working:'work',ready:'ok',failed:'bad'}[m.state]||'')}}
function nodeAnalysis(N){const live=liveView('livebox'),pb=pbar('org'),info=el('div',{className:'small dim'}),strip=el('canvas',{className:'strip'}),warn=el('div',{className:'small warn'});
  const run=el('button',{textContent:'Analyse'}),open=el('button',{className:'main',textContent:'Open editor'}),stop=el('button',{className:'danger',textContent:'Stop'});
  N.body.append(live.box,pb,strip,info,warn,el('div',{className:'bar'},run,open,stop));
  run.onclick=()=>analyseClip(SEL);open.onclick=()=>{if(SEL)setView('editor')};stop.onclick=()=>stopClip(SEL);
  let dataFor='',data=null;
  return c=>{const on=!!c&&c.analysis_state==='working';live.run(c&&(on||c.analysis_state==='done')?c.id:null,on?'live':'done');if(on)live.set(c.analysis_progress);pb.hidden=!on;if(on)pb.set(c.analysis_progress);
    stop.hidden=!on;run.disabled=!c||c.state!=='done'||on||c.reframe_state==='working';run.textContent=c&&c.analysis_state==='done'?'Analyse again':'Analyse';open.disabled=!c;
    if(c&&c.analysis_state==='done'){const k=c.id+c.output;if(dataFor!==k){dataFor=k;data=null;api('/api/reframe/data?id='+c.id).then(d=>{if(dataFor===k){data=d;paintStrip(strip,d)}}).catch(()=>{})}}
    else{dataFor='';data=null}
    strip.hidden=!data;if(data)paintStrip(strip,data);
    info.textContent=!c?'Select a clip.':on?'Reading every frame: YOLO boxes the faces, the landmark model draws them, the moving mouth turns green.':
      c.analysis_state==='failed'?'':data?'Who talks when (one colour per person, yellow = nobody, white ticks = cuts). '+data.ts.length+' looks over '+data.duration.toFixed(1)+'s.':
      c.state==='done'?'Not analysed yet.':'Waits for the cut.';
    warn.textContent=c&&c.analysis_state==='failed'?c.analysis_error:data?data.warnings.join(' '):'';warn.className='small '+(c&&c.analysis_state==='failed'?'bad':'warn');
    N.setTag(on?'Analysing':c&&c.analysis_state==='done'?'Done':c&&c.analysis_state==='failed'?'Failed':'Idle',on?'work':c&&c.analysis_state==='done'?'ok':c&&c.analysis_state==='failed'?'bad':'')}}
function nodeRender(N){const st=kv('State'),keys=kv('Hand-placed frames'),pb=pbar('org'),note=el('div',{className:'small warn'}),go=el('button',{className:'main',textContent:'Render'}),blur=el('button',{textContent:'Blurred bg'}),stop=el('button',{className:'danger',textContent:'Stop'});
  N.body.append(st,keys,pb,note,el('div',{className:'bar'},go,blur,stop));
  go.onclick=()=>renderClip(SEL);stop.onclick=()=>stopClip(SEL);
  blur.onclick=async()=>{blur.disabled=true;try{await api('/api/blur',{id:SEL})}catch(e){toast(e.message)}refresh()};
  return c=>{const on=!!c&&c.reframe_state==='working',bl=!!c&&c.blur_state==='working';pb.hidden=!(on||bl);pb.set(on?c.reframe_progress:bl?c.blur_progress:0);
    st.set(!c?'select a clip':on?'rendering '+c.reframe_progress+'%':bl?'blurring '+c.blur_progress+'%':c.reframe_state==='failed'?c.reframe_error:c.reframe?'rendered':'not rendered',c&&c.reframe_state==='failed'?'bad':'');
    keys.set(c?(c.manual||[]).length:'-');note.textContent=c&&c.caption_note||'';
    go.disabled=!c||c.analysis_state!=='done'||on;go.textContent=c&&c.reframe?'Render again':'Render';blur.disabled=!c||c.state!=='done'||bl;blur.textContent=c&&c.blur?'Blur again':'Blurred bg';stop.hidden=!(on||bl);
    N.setTag(on||bl?'Rendering':c&&c.reframe?'Done':c&&c.reframe_state==='failed'?'Failed':'Idle',on||bl?'work':c&&c.reframe?'ok':c&&c.reframe_state==='failed'?'bad':'')}}
const BLOBS=new Map();
function draggableVideo(node,url,name,stateEl){node.draggable=true;
  const abs=()=>new URL(url,location.href).href;
  node.addEventListener('pointerenter',async()=>{if(BLOBS.has(url)){node.classList.add('ready');stateEl&&(stateEl.textContent='Ready to drag');return}
    if(node.dataset.loading)return;node.dataset.loading='1';stateEl&&(stateEl.textContent='Loading for drag...');
    try{const b=await (await fetch(url)).blob();BLOBS.set(url,b);while(BLOBS.size>3)BLOBS.delete(BLOBS.keys().next().value);node.classList.add('ready');stateEl&&(stateEl.textContent='Ready to drag')}
    catch(e){stateEl&&(stateEl.textContent='')}delete node.dataset.loading});
  node.addEventListener('dragstart',e=>{const dt=e.dataTransfer;dt.effectAllowed='copy';dt.setData('DownloadURL','video/mp4:'+name+':'+abs());dt.setData('text/uri-list',abs());
    const b=BLOBS.get(url);if(b){try{dt.items.add(new File([b],name,{type:'video/mp4'}))}catch(x){}}})}
function nodeOutput(N){const vid=el('video',{controls:true,preload:'metadata',playsInline:true,className:'ovid'}),which=el('div',{className:'small dim'}),dl=el('a',{textContent:'Download'});
  const tB=copyBtn('Title',()=>(BYID[SEL]||{}).post_title),dB=copyBtn('Desc',()=>(BYID[SEL]||{}).post_desc),post=el('button',{className:'go',textContent:'Post'}),scrap=el('button',{className:'danger',textContent:'Scrap'});
  N.body.append(vid,which,el('div',{className:'bar'},tB,dB,dl),el('div',{className:'bar'},post,scrap));
  post.onclick=()=>verdict(SEL,'post');scrap.onclick=()=>verdict(SEL,'scrap');let cur='';
  return c=>{const f=c&&(c.reframe||c.output);if((f||'')!==cur){cur=f||'';if(f){const u='/clip?name='+encodeURIComponent(f);vid.src=u;dl.href=u+'&download=1'}else{vid.removeAttribute('src');vid.load()}}
    vid.hidden=!f;dl.hidden=!f;which.textContent=!c?'Select a clip.':c.reframe?'Reframed short (1080x1920)':f?'Plain cut (not reframed yet)':'Nothing yet.';
    tB.disabled=dB.disabled=!c;post.disabled=scrap.disabled=!f;post.classList.toggle('on',!!c&&c.verdict==='post');scrap.classList.toggle('on',!!c&&c.verdict==='scrap');
    post.textContent=c&&c.verdict==='post'?'Posted':'Post';N.setTag(c&&c.verdict==='post'?'Posted':c&&c.verdict==='scrap'?'Scrapped':c&&c.reframe?'Ready':'Idle',c&&c.verdict==='post'||c&&c.reframe?'ok':'')}}
function nodeZip(N){const name=kv('Zip'),pb=pbar('org'),note=el('div',{className:'small dim'}),groups=el('div',{className:'mini'});N.body.append(name,pb,note,el('div',{className:'sep'}),groups);let gk='';
  return ()=>{const z=PIPE.zip,t=PIPE.telegram;name.set(z.name||'-');pb.hidden=z.state!=='working';pb.set(z.total?z.done/z.total*100:0);
    note.textContent=z.state==='working'?fmtBytes(z.done)+' of '+fmtBytes(z.total)+(z.note?' · '+z.note:''):z.note||'Batches set to zip are packed here when their last short is done.';
    const k=JSON.stringify([GROUPS.groups,t]);if(k!==gk){gk=k;
      groups.replaceChildren(...(GROUPS.groups.length?GROUPS.groups.slice(0,5).map(g=>{const send=el('button',{className:'ghost',textContent:'Send to Telegram'});
        send.onclick=async()=>{send.disabled=true;try{await api('/api/group/send',{id:g.id});toast('Zipping and sending; watch the Network node.')}catch(e){toast(e.message)}};
        send.hidden=!(t.on&&t.owner&&g.state==='done'&&g.done>0);
        return el('div',{className:'boxed'},el('div',{},(g.kind==='podcasts'?'Podcasts':'Shows')+' · '+(g.mode==='zip'?'zip':'one by one')+' · '+(g.dest==='tg'?'Telegram':'site')),
          el('div',{className:'dim small',textContent:(g.state==='working'?g.done+'/'+g.total+' done':g.state==='zipping'?'zipping':g.state==='done'?g.done+'/'+g.total+' done':g.state+(g.note?': '+g.note:''))+(g.failed?', '+g.failed+' failed':'')+' · '+new Date(g.created*1000).toLocaleString()}),
          ...(g.zips||[]).map(z=>el('div',{},el('a',{href:'/zip?name='+encodeURIComponent(z),textContent:z}))),send)}):[el('div',{className:'dim',textContent:'No batches yet.'})]))}
    const busy=z.state==='working'||GROUPS.groups.some(g=>g.state==='zipping');
    N.setTag(busy?'Zipping':z.state==='failed'?'Failed':GROUPS.groups.some(g=>g.state==='working')?'Collecting':'Idle',busy?'work':z.state==='failed'?'bad':GROUPS.groups.some(g=>g.state==='working')?'mid':'')}}
function nodeNet(N){const bot=kv('Telegram bot'),st=kv('State'),file=kv('File'),pb=pbar(),speed=kv('Speed'),hist=el('div',{className:'mini'});N.body.append(bot,st,file,pb,speed,el('div',{className:'sep'}),hist);let hk='';
  return ()=>{const n=PIPE.net,t=PIPE.telegram;bot.set(t.on?(t.owner?'on':'on, send it /start'):'off (no TG_BOT_TOKEN)',t.on?'ok':'');
    st.set({idle:'idle',sending:'uploading',waiting:'Telegram is processing it',failed:'failed'}[n.state]||n.state,n.state==='failed'?'bad':'');
    file.set(n.label||'-');pb.hidden=!(n.state==='sending'||n.state==='waiting');pb.set(n.total?n.sent/n.total*100:0);
    speed.set(n.state==='sending'?fmtBytes(n.speed)+'/s · '+fmtBytes(n.sent)+' of '+fmtBytes(n.total):n.error||'-',n.error&&n.state==='failed'?'bad':'');
    const k=JSON.stringify(n.history);if(k!==hk){hk=k;hist.replaceChildren(...(n.history.length?n.history.map(h=>el('div',{className:'mrow'},el('span',{textContent:h.name}),el('span',{className:h.ok?'dim':'bad',textContent:fmtBytes(h.size)+' · '+h.secs+'s'}))):[el('div',{className:'dim',textContent:'Nothing sent yet.'})]))}
    N.setTag(n.state==='sending'||n.state==='waiting'?'Sending':n.state==='failed'?'Failed':'Idle',n.state==='sending'||n.state==='waiting'?'work':n.state==='failed'?'bad':'')}}

// ---------------------------------------------------------------- animator page: channel slots -> scripts -> voice -> scene -> pictures -> render
let ANIM=null, ASEL=store.get('asel',null);
async function loadAnim(){try{ANIM=await api('/api/anim')}catch(e){toast(e.message)}refresh()}
function aselect(id){ASEL=id;store.set('asel',id);refresh()}
const aproj=()=>ANIM&&ANIM.projects.find(p=>p.id===ASEL)||null;
const afile=(p,name)=>'/anim/file?id='+p.id+'&name='+encodeURIComponent(name);
function astage(p){
  if(p.render_state==='working')return {t:'Rendering',k:'work',p:p.render_progress};
  if(p.images_state==='working')return {t:'Pictures',k:'work',p:p.images_progress};
  if(p.voice_state==='done'&&(!p.has_scene||!p.has_images_json)&&p.render_state!=='done')return {t:p.has_scene||p.has_images_json?'One file missing':'Needs Claude files',k:'mid'};
  if(p.voice_state==='working')return {t:'Voice',k:'work',p:p.voice_progress};
  if([p.voice_state,p.images_state,p.render_state].includes('failed'))return {t:'Needs a look',k:'bad'};
  if(p.render_state==='done')return {t:'Done',k:'ok'};
  if(p.render_state==='queued'||p.images_state==='queued')return {t:'Queued',k:'mid'};
  if(p.voice_state==='queued')return {t:'Voice queued',k:'mid'};
  return {t:p.voice_state==='done'?'Ready':'New',k:''}}
async function aact(id,action,extra){try{await api('/api/anim/action',{id,action,...(extra||{})});await loadAnim()}catch(e){toast(e.message)}}
function animSide(){
  const slotSel=el('select',{style:'flex:1;min-width:0'}),count=el('span',{className:'dim'}),list=el('div'),rows={};let key='',sk='';
  slotSel.onchange=()=>{store.set('aslot.filter',slotSel.value);draw()};
  const root=el('div',{},el('div',{className:'sh'},el('b',{textContent:'Animations'}),count),el('div',{className:'sfil'},slotSel),el('div',{className:'sbody'},list));
  const row=p=>{const dot=el('i',{className:'sd'}),title=el('div',{className:'rt'}),meta=el('div',{className:'rm'}),pb=pbar('thin'),
      r=el('div',{className:'row'},dot,el('div',{className:'rc'},title,meta,pb));r.onclick=()=>aselect(p.id);
    r.upd=p=>{const s=astage(p);dot.className='sd '+s.k;title.textContent=p.title;meta.textContent=[p.duration?Math.round(p.duration)+'s':'',s.t,p.scope].filter(Boolean).join(' · ');
      pb.hidden=s.p==null;if(s.p!=null)pb.set(s.p);r.classList.toggle('sel',p.id===ASEL)};r.upd(p);return r};
  const draw=()=>{if(!ANIM){list.replaceChildren(loader('Loading...'));return}
    const k2=ANIM.slots.map(s=>s.slot).join();if(k2!==sk){sk=k2;slotSel.replaceChildren(el('option',{value:'',textContent:'All channels'}),...ANIM.slots.map(s=>el('option',{value:s.slot,textContent:s.name})));slotSel.value=store.get('aslot.filter','')}
    const f=slotSel.value,want=ANIM.projects.filter(p=>!f||p.slot===f);count.textContent=want.length;
    const groups={};for(const p of want)(groups[p.slot]=groups[p.slot]||[]).push(p);
    const nodes=[];for(const [slot,ps] of Object.entries(groups)){const s=ANIM.slots.find(x=>x.slot===slot);nodes.push(el('div',{className:'group-h',textContent:s?s.name:slot}));
      for(const p of ps){let r=rows[p.id];if(!r)r=rows[p.id]=row(p);else r.upd(p);nodes.push(r)}}
    const k=want.map(p=>p.id).join();if(k!==key){key=k;list.replaceChildren(...(nodes.length?nodes:[el('div',{className:'empty',textContent:'No animations yet. Pick a channel in the Channel node and press Write in the Groq node.'})]))}};
  return {el:root,draw}}

function nodeDocker(N){
  const st=kv('State'),step=kv('Step'),pb=pbar('org'),msg=el('div',{className:'small dim'}),err=el('pre',{hidden:true}),img=kv('Image');
  const start=el('button',{className:'main',textContent:'Start Kokoro'}),stop=el('button',{className:'ghost',textContent:'Stop container'});
  N.body.append(st,step,pb,msg,img,err,el('div',{className:'bar'},start,stop));
  start.onclick=async()=>{start.disabled=true;try{await api('/api/anim/kokoro',{action:'start'})}catch(e){toast(e.message)}loadAnim()};
  stop.onclick=async()=>{if(!confirm('Stop the Kokoro container? Voices wait until it is started again.'))return;try{await api('/api/anim/kokoro',{action:'stop'})}catch(e){toast(e.message)}loadAnim()};
  return ()=>{const d=ANIM.docker,up=ANIM.kokoro.up,acc=up?'':ANIM.docker_access,busy=d.state==='working';   // Kokoro answering: Docker is not needed
    st.set(up&&ANIM.docker_access?'not needed (Kokoro answers)':acc?'not usable':{idle:'idle',working:'working',ready:'running',failed:'failed'}[d.state]||d.state,acc||d.state==='failed'?'bad':d.state==='ready'||up?'ok':'');
    step.set(d.step||'-');pb.hidden=!busy;pb.set(d.progress);msg.textContent=d.message||'';img.set(ANIM.image);
    err.hidden=!(acc||d.error);err.textContent=acc||d.error||'';start.disabled=busy||!!ANIM.docker_access||ANIM.kokoro.state==='loading';stop.disabled=!!ANIM.docker_access;
    N.setTag(acc?'Setup':busy?d.step||'Starting':d.state==='ready'||up?'Running':d.state==='failed'?'Failed':'Idle',acc||d.state==='failed'?'bad':busy?'work':d.state==='ready'||up?'ok':'')}}
function nodeKokoro(N){
  const url=kv('Server'),up=kv('Status'),voices=kv('Voices'),pb=pbar('org'),msg=el('div',{className:'small dim'}),err=el('pre',{hidden:true}),load=el('button',{textContent:'Load model'});
  N.body.append(url,up,voices,pb,msg,err,el('div',{className:'bar'},load));
  load.onclick=async()=>{load.disabled=true;try{await api('/api/anim/kokoro',{action:'start'})}catch(e){toast(e.message)}loadAnim()};
  return ()=>{const k=ANIM.kokoro,busy=k.state==='loading';url.set(k.url);up.set(k.up?'answering':'not answering',k.up?'ok':'');
    voices.set(k.voices&&k.voices.length?k.voices.length+' ('+k.voices.slice(0,4).join(', ')+'...)':'-');pb.hidden=!busy;pb.set(k.progress);
    msg.textContent=k.message||'';err.hidden=!k.error;err.textContent=k.error||'';load.disabled=busy||k.state==='ready';load.textContent=k.state==='ready'?'Loaded':'Load model';
    N.setTag(busy?'Loading':k.state==='ready'?'Ready':k.state==='failed'?'Failed':k.up?'Up':'Off',busy?'work':k.state==='ready'?'ok':k.state==='failed'?'bad':'')}}
// every voice of the chosen channel, stacked: a bar per voice (made, then played), and a play button on each
const VPLAYER=new Audio();let VPLAYING='';
function nodeVoice(N){
  const sum=el('div',{className:'small dim'}),list=el('div',{className:'vlist'}),scr=el('div',{className:'scr'}),err=el('div',{className:'small bad'});
  const redo=el('button',{textContent:'Make this voice again'});
  N.body.append(sum,list,el('div',{className:'flabel',textContent:'Selected script'}),scr,err,el('div',{className:'bar'},redo));
  const rows={};let order='';
  redo.onclick=()=>{const p=aproj();if(p&&(p.voice_state!=='done'||confirm('Make the voice again? The scene timing changes, so the scene prompt has to be redone too.')))aact(p.id,'voice')};
  const play=p=>{if(VPLAYING===p.id&&!VPLAYER.paused){VPLAYER.pause();return}
    VPLAYING=p.id;VPLAYER.src=afile(p,'voice.mp3')+'&t='+Math.round(p.duration*100);VPLAYER.play().catch(e=>toast(e.message))};
  const paintPlay=()=>{for(const [id,r] of Object.entries(rows)){const on=id===VPLAYING&&!VPLAYER.paused;r.btn.replaceChildren(icon(on?'pause':'play',13));r.row.classList.toggle('playing',on);
      if(r.state==='done')r.bar.set(id===VPLAYING&&VPLAYER.duration?VPLAYER.currentTime/VPLAYER.duration*100:100)}};
  VPLAYER.addEventListener('timeupdate',paintPlay);VPLAYER.addEventListener('play',paintPlay);VPLAYER.addEventListener('pause',paintPlay);VPLAYER.addEventListener('ended',()=>{VPLAYING='';paintPlay()});
  const make=p=>{const btn=el('button',{className:'vplay',title:'Play'}),t=el('div',{className:'vt'}),sub=el('div',{className:'vs'}),bar=pbar('thin'),
      row=el('div',{className:'vrow'},btn,el('div',{style:'min-width:0'},t,sub,bar));
    btn.onclick=e=>{e.stopPropagation();const q=ANIM.projects.find(x=>x.id===p.id);if(q&&q.voice_state==='done')play(q)};row.onclick=()=>aselect(p.id);
    return {row,btn,t,sub,bar,state:''}};
  return sel=>{const slot=store.get('aslot','');
    const ps=ANIM.projects.filter(p=>!slot||p.slot===slot).slice(0,60);   // newest first
    const k=ps.map(p=>p.id).join();
    for(const id of Object.keys(rows))if(!ps.some(p=>p.id===id)){rows[id].row.remove();delete rows[id]}
    for(const p of ps){const r=rows[p.id]||(rows[p.id]=make(p)),busy=p.voice_state==='working';r.state=p.voice_state;
      r.t.textContent=p.title;r.row.classList.toggle('sel',p.id===ASEL);r.row.classList.toggle('bad',p.voice_state==='failed');r.row.classList.toggle('rendered',p.render_state==='done');r.row.title=p.voice_state==='failed'?p.voice_error:p.script.slice(0,300);
      r.sub.textContent=busy?'reading · '+p.voice_progress+'%':p.voice_state==='done'?(p.render_state==='done'?'video ready · ':p.render_state==='working'?'rendering '+p.render_progress+'% · ':'')+p.duration.toFixed(1)+' s · '+p.words+' words · '+p.voice:p.voice_state==='queued'?'waiting for Kokoro':p.voice_state==='failed'?'failed: '+p.voice_error:p.voice_state||'-';
      r.btn.disabled=p.voice_state!=='done';
      if(p.voice_state!=='done')r.bar.set(busy?p.voice_progress:0);r.bar.hidden=p.voice_state==='queued'||p.voice_state===''||p.voice_state==='failed'}
    if(k!==order){order=k;list.replaceChildren(...ps.map(p=>rows[p.id].row),...(ps.length?[]:[el('div',{className:'empty',textContent:'No voices yet. Press Write in the Groq node.'})]))}
    paintPlay();
    const done=ps.filter(p=>p.voice_state==='done').length,busyN=ps.filter(p=>p.voice_state==='working').length,q=ps.filter(p=>p.voice_state==='queued').length,bad=ps.filter(p=>p.voice_state==='failed').length;
    sum.textContent=ps.length?done+' of '+ps.length+' voices ready'+(q?' · '+q+' waiting':'')+(bad?' · '+bad+' failed':''):'';
    scr.textContent=sel?sel.script:'Click a voice to see its script.';err.textContent=sel&&sel.voice_state==='failed'?sel.voice_error:'';redo.disabled=!sel||sel.voice_state==='working';
    N.setTag(busyN?'Reading':q?q+' queued':bad?'Some failed':done?'Done':'Idle',busyN?'work':q?'mid':bad?'bad':done?'ok':'')}}
function nodeChannel(N){
  const slot=el('select',{style:'width:100%'}),info=el('div',{className:'small dim'}),scopes=el('div',{className:'mini scopes'});
  N.body.append(slot,info,scopes);
  let sk='';const cur=()=>ANIM&&ANIM.slots.find(s=>s.slot===slot.value);
  const showSlot=()=>{const s=cur();if(!s)return;store.set('aslot',s.slot);
    info.textContent=s.scopes.length+' scopes, so '+s.scopes.length+' scripts · voice '+(s.voice||'default')+' · '+s.used+(s.used===1?' topic':' topics')+' made so far';
    scopes.replaceChildren(...s.scopes.map(x=>el('div',{className:'mrow'},el('span',{textContent:x.name}),el('span',{className:'dim',textContent:x.id}))));refresh()};
  slot.onchange=showSlot;
  return ()=>{if(ANIM.slot_error){info.textContent=ANIM.slot_error;N.setTag('Setup','bad');return}
    const k=ANIM.slots.map(s=>s.slot+s.used).join();if(k!==sk){sk=k;const v=slot.value||store.get('aslot','');
      slot.replaceChildren(...ANIM.slots.map(s=>el('option',{value:s.slot,textContent:s.name+' ('+s.slot+')'})));if(ANIM.slots.some(s=>s.slot===v))slot.value=v;showSlot()}
    N.setTag(ANIM.slots.length+' channels','ok')}}
// the style pictures of the channel picked in Channel: add as many as you like, change (overwrite) or remove each
function nodeInspo(N){
  const head=el('div',{className:'small dim'}),grid=el('div',{className:'igrid'}),add=el('div',{className:'drop',textContent:'Add pictures: drop or click'}),
    input=el('input',{type:'file',accept:'image/*',multiple:true,hidden:true}),swap=el('input',{type:'file',accept:'image/*',hidden:true}),note=el('div',{className:'small dim'});
  N.body.append(head,grid,add,input,swap,note);let gk='',swapName='';
  const slot=()=>store.get('aslot','');
  const send=async(f,mode,name)=>{const r=await fetch('/api/anim/inspo',{method:'POST',headers:{'X-Clipper':'1','X-Slot':slot(),'X-Mode':mode,'X-Name':name||''},body:f});
    const d=await r.json();if(!r.ok)throw new Error(d.error);return d};
  const addFiles=async fs=>{fs=[...fs].filter(f=>f.type.startsWith('image/'));if(!fs.length||!slot())return;
    try{for(let i=0;i<fs.length;i++){note.textContent='Adding '+(i+1)+' of '+fs.length+'...';await send(fs[i],'add')}note.textContent='Added.';gk='';await loadAnim()}catch(e){note.textContent=e.message}};
  const replace=async(f,name)=>{if(!f)return;note.textContent='Changing '+name+'...';try{await send(f,'replace',name);note.textContent='Changed.';gk='';await loadAnim()}catch(e){note.textContent=e.message}};
  add.onclick=()=>input.click();input.onchange=()=>{addFiles(input.files);input.value=''};
  swap.onchange=()=>{replace(swap.files[0],swapName);swap.value=''};
  add.ondragover=e=>{e.preventDefault();add.classList.add('over')};add.ondragleave=()=>add.classList.remove('over');
  add.ondrop=e=>{e.preventDefault();add.classList.remove('over');addFiles(e.dataTransfer.files)};
  const card=(name,n)=>{const url='/anim/inspo?slot='+encodeURIComponent(slot())+'&name='+name;
    const img=el('img',{src:url+'&t='+Date.now(),alt:''}),ch=el('button',{textContent:'Change',title:'Pick or drop a picture to overwrite this one'}),
      rm=el('button',{className:'ghost',textContent:'Remove'}),box=el('div',{className:'icard'},img,el('b',{textContent:n}),el('div',{className:'iacts'},ch,rm));
    ch.onclick=()=>{swapName=name;swap.click()};
    rm.onclick=async()=>{if(!confirm('Remove style picture '+n+'?'))return;try{await api('/api/anim/inspo_delete',{slot:slot(),name});gk='';await loadAnim()}catch(e){toast(e.message)}};
    box.ondragover=e=>{e.preventDefault();box.classList.add('over')};box.ondragleave=()=>box.classList.remove('over');
    box.ondrop=e=>{e.preventDefault();box.classList.remove('over');replace(e.dataTransfer.files[0],name)};   // drop on a picture: overwrite it
    return box};
  return ()=>{const s=ANIM.slots.find(x=>x.slot===slot());
    if(!s){head.textContent='Pick a channel in the Channel node.';grid.replaceChildren();N.setTag('Idle','');return}
    const files=s.inspo||[],k=s.slot+files.join();
    head.textContent=files.length?files.length+' style picture'+(files.length>1?'s':'')+' for '+s.name+'. Drop a picture on one to change it.':'No style pictures for '+s.name+' yet.';
    if(k!==gk){gk=k;grid.replaceChildren(...files.map((f,i)=>card(f,i+1)))}
    N.setTag(files.length?files.length+' pictures':'None',files.length?'ok':'mid')}}
function nodeGroq(N){
  const key=kv('API key'),model=kv('Model'),st=kv('State'),pb=pbar('org'),msg=el('div',{className:'small dim'}),wait=el('div',{className:'small warn'});
  const lim=kv('Requests left'),tok=kv('Tokens left this minute'),err=el('pre',{hidden:true}),list=el('div',{className:'mini scopes'});
  const go=el('button',{className:'main',textContent:'Write the scripts'}),stop=el('button',{className:'danger',textContent:'Stop'});
  N.body.append(key,model,st,pb,msg,wait,lim,tok,err,el('div',{className:'bar'},go,stop),list);let lk='';
  go.onclick=async()=>{const s=store.get('aslot','');go.disabled=true;try{await api('/api/anim/groq',{slot:s})}catch(e){toast(e.message)}loadAnim()};
  stop.onclick=async()=>{try{await api('/api/anim/groq',{action:'stop'})}catch(e){toast(e.message)}loadAnim()};
  return ()=>{const g=ANIM.groq,busy=g.state==='working'||g.state==='waiting',slot=ANIM.slots.find(s=>s.slot===store.get('aslot',''));
    key.set(g.key?'set':'missing: GROQ_API_KEY=... in grok_key.txt',g.key?'ok':'bad');model.set(g.model);
    st.set(busy?(g.state==='waiting'?'waiting':'writing')+' '+g.done+' of '+g.total:g.state==='done'?'done, '+g.done+' of '+g.total:g.state,g.state==='failed'?'bad':g.state==='waiting'?'warn':'');
    pb.hidden=!busy;pb.set(g.total?(g.done+(busy?0.5:0))/g.total*100:0);msg.textContent=g.message||'';
    wait.textContent=g.state==='waiting'&&g.wait_left?'Next request in '+Math.ceil(g.wait_left)+'s: '+(g.message||''):'';
    const L=g.limits||{};lim.set(L['remaining-requests']!=null?L['remaining-requests']+' of '+L['limit-requests']+(L['reset-requests']?' (resets in '+L['reset-requests']+'s)':''):'-');
    tok.set(L['remaining-tokens']!=null?L['remaining-tokens']+' of '+L['limit-tokens']:'-');
    err.hidden=!g.error;err.textContent=g.error||'';
    go.disabled=busy||!g.key||!slot;go.textContent=slot?'Write '+slot.scopes.length+' scripts for '+slot.name:'Pick a channel first';stop.hidden=!busy;
    const k=JSON.stringify(g.items);if(k!==lk){lk=k;list.replaceChildren(...(g.items||[]).map(it=>el('div',{className:'mrow',title:it.error||it.title||''},
      el('span',{textContent:it.title||it.name}),el('span',{className:it.state==='failed'?'bad':it.state==='done'?'ok':it.state==='writing'?'warn':'dim',textContent:it.state}))))}
    N.setTag(g.state==='waiting'?'Rate limited':busy?'Writing':g.state==='done'?'Done':g.state==='failed'?'Failed':g.key?'Ready':'Setup',
      g.state==='waiting'?'mid':busy?'work':g.state==='done'?'ok':g.state==='failed'||!g.key?'bad':'')}}
function nodeScene(N){
  const copy=el('button',{textContent:'Copy prompt'}),thumb=el('img',{alt:''}),tlink=el('a',{textContent:'Save the style picture',target:'_blank'});
  const both=el('button',{className:'main',textContent:'Download prompt + pictures',title:'Saves the prompt as a .txt and every style picture as a .jpg: drag them all into Claude together'});
  const hint=el('div',{className:'small dim'});
  const pj=el('textarea',{placeholder:'images.json: the pictures and which ones get their background removed',spellcheck:false,style:'min-height:70px'});
  const pc=el('textarea',{placeholder:'scene.py',spellcheck:false,style:'min-height:90px'});
  const sx=el('textarea',{placeholder:'sfx.json: the sounds Claude describes (Clipper and Groq pick them)',spellcheck:false,style:'min-height:60px'});
  const file=el('input',{type:'file',accept:'.py,.json,text/plain,application/json',multiple:true,hidden:true}),pick=el('button',{textContent:'Open files'});
  const loadJ=el('button',{className:'ghost',textContent:'Saved images.json'}),loadC=el('button',{className:'ghost',textContent:'Saved scene.py'});
  const save=el('button',{className:'main',textContent:'Save'}),note=el('div',{className:'small'});
  const drop=el('div',{className:'drop',textContent:'Drop images.json and scene.py here'});
  const wspin=el('span',{className:'spin'}),wtxt=el('span'),wait=el('div',{className:'wait small'},wspin,wtxt),fplan=el('div',{className:'small dim',hidden:true});
  N.body.append(el('div',{className:'inspo'},thumb,el('div',{},hint,tlink)),el('div',{className:'bar'},both,copy),wait,fplan,drop,
    el('div',{className:'flabel',textContent:'images.json'}),pj,el('div',{className:'flabel',textContent:'scene.py'}),pc,el('div',{className:'bar'},save,pick,loadJ,loadC,file),note);
  let pid='';
  const setDraft=()=>{if(pid){store.set('draft.ij.'+pid,pj.value);store.set('draft.scene.'+pid,pc.value);store.set('draft.sfx.'+pid,sx.value)}};pj.oninput=pc.oninput=sx.oninput=setDraft;
  const isSfx=t=>{try{const d=JSON.parse(t);return !!d&&Array.isArray(d.sfx)&&!d.images}catch(e){return /sfx/i.test(t)&&!/"images"/.test(t)}};
  const readFiles=fs=>{for(const f of fs)f.text().then(t=>{const isJson=/\.json$/i.test(f.name)||/^\s*[\[{]/.test(t);(isJson?(isSfx(t)||/sfx/i.test(f.name)?sx:pj):pc).value=t;setDraft()})};
  pick.onclick=()=>file.click();file.onchange=()=>{readFiles([...file.files]);file.value=''};
  for(const t of [drop,pj,pc,sx]){t.ondragover=e=>{e.preventDefault();drop.classList.add('over')};t.ondragleave=()=>drop.classList.remove('over');
    t.ondrop=e=>{if(e.dataTransfer.files.length){e.preventDefault();drop.classList.remove('over');readFiles([...e.dataTransfer.files])}}}
  copy.onclick=async()=>{const p=aproj();if(!p)return;copy.disabled=true;try{const d=await api('/api/anim/sceneprompt?id='+p.id);const ok=await copyText(d.text);
    note.className='small';note.textContent=ok?'Copied. Attach the style picture in Claude, send it, then bring back images.json and scene.py.':'Copy failed.'}catch(e){note.className='small bad';note.textContent=e.message}copy.disabled=false};
  const fetchDl=async(url,fallback)=>{const r=await fetch(url);if(!r.ok){let m='Download failed';try{m=(await r.json()).error||m}catch(e){}throw new Error(m)}
    const cd=r.headers.get('Content-Disposition')||'',m=cd.match(/filename\*=UTF-8''([^;]+)|filename="([^"]+)"/);
    const name=m?decodeURIComponent(m[1]||m[2]):fallback,u=URL.createObjectURL(await r.blob()),a=el('a',{href:u,download:name});
    document.body.append(a);a.click();a.remove();setTimeout(()=>URL.revokeObjectURL(u),5000)};
  both.onclick=async()=>{const p=aproj();if(!p)return;both.disabled=true;
    try{await fetchDl('/anim/sceneprompt.txt?id='+p.id,'scene prompt.txt');
      const s=ANIM.slots.find(x=>x.slot===p.slot),pics=s?s.inspo||[]:[];
      for(let i=0;i<pics.length;i++){await sleep(250);await fetchDl('/anim/inspo?download=1&slot='+encodeURIComponent(p.slot)+'&name='+pics[i],'style '+(i+1)+'.jpg')}
      const fs='';
      note.className=pics.length?'small':'small warn';
      note.textContent=pics.length?'Saved the prompt, '+pics.length+' style picture'+(pics.length>1?'s':'')+fs+'. Drag them all into Claude together.':'Saved the prompt'+fs+'. This channel has no style pictures yet: add them in the Inspo node.'}
    catch(e){note.className='small bad';note.textContent=e.message}both.disabled=false};
  loadJ.onclick=async()=>{const p=aproj();if(!p)return;try{const d=await api('/api/anim/imagesjson?id='+p.id);pj.value=d.json||'';setDraft();if(!d.json)toast('No images.json saved yet.')}catch(e){toast(e.message)}};
  loadC.onclick=async()=>{const p=aproj();if(!p)return;try{const d=await api('/api/anim/scene?id='+p.id);pc.value=d.code||'';setDraft();if(!d.code)toast('No scene.py saved yet.')}catch(e){toast(e.message)}};
  save.onclick=async()=>{const p=aproj();if(!p)return;if(!pj.value.trim()&&!pc.value.trim()&&!sx.value.trim())return toast('Paste images.json, scene.py or sfx.json first.');
    save.disabled=true;save.classList.add('busy');note.className='small dim';note.textContent='Checking...';const said=[];
    try{if(pj.value.trim()){const d=await api('/api/anim/images',{id:p.id,json:pj.value});said.push(d.images+' pictures ('+d.cutouts+' cut out) are being downloaded.');pj.value=''}
      if(sx.value.trim()){const d=await api('/api/anim/sfxjson',{id:p.id,json:sx.value});said.push('sfx.json used: '+d.sfx+' sounds.');sx.value=''}
      if(pc.value.trim()){const d=await api('/api/anim/scene',{id:p.id,code:pc.value});said.push('scene.py saved: Groq picks the cursive words, then it renders.'+(d.note||''));pc.value=''}
      setDraft();note.className='small';note.textContent=said.join(' ');await loadAnim()}
    catch(e){note.className='small bad';note.textContent=said.join(' ')+' '+e.message}save.disabled=false;save.classList.remove('busy')};
  return p=>{if(!p){pid='';wait.hidden=true;fplan.hidden=true;copy.disabled=both.disabled=save.disabled=true;hint.textContent='Select a project.';thumb.hidden=true;tlink.hidden=true;N.setTag('Idle','');return}
    if(p.id!==pid){pid=p.id;pj.value=store.get('draft.ij.'+p.id,'');pc.value=store.get('draft.scene.'+p.id,'');sx.value=store.get('draft.sfx.'+p.id,'');note.textContent=''}
    const s=ANIM.slots.find(x=>x.slot===p.slot),pics=s?s.inspo||[]:[],has=pics.length>0;thumb.hidden=!has;tlink.hidden=true;
    if(has){const u='/anim/inspo?slot='+encodeURIComponent(p.slot)+'&name='+pics[0];if(thumb.dataset.u!==u){thumb.dataset.u=u;thumb.src=u+'&t='+Date.now()}}
    hint.textContent=has?pics.length+' style picture'+(pics.length>1?'s':'')+' download with the prompt. Attach them all in Claude.':'No style pictures for this channel yet (add them in the Inspo node).';
    const w=ANIM.watch,on=w.ago!=null&&w.ago<12,miss=[!p.has_images_json&&'images.json',!p.has_scene&&'scene.py'].filter(Boolean),last=(w.grabs||[]).find(g=>g.id===p.id);
    wait.hidden=!(p.voice_state==='done');wspin.hidden=!(on&&miss.length);
    wtxt.textContent=!miss.length?'Both files are in'+(last&&last.ok?' (grabbed '+last.file+' from Downloads)':'')+'.':on?'Watching Downloads for '+miss.join(' and ')+' of this project...':'Start the Downloads watcher, or drop the files here.';
    if(last&&!last.ok&&last.ago<120){wtxt.textContent='Refused '+last.file+': '+last.message}
    fplan.hidden=true;
    const nPics=pics.length;both.textContent=nPics?'Download prompt + '+nPics+' file'+(nPics>1?'s':''):'Download prompt';
    copy.disabled=both.disabled=p.voice_state!=='done';save.disabled=p.render_state==='working';
    const filesIn=p.has_scene&&p.has_images_json;
    N.setTag(p.voice_state!=='done'?'Waits for voice':filesIn?'Saved':p.has_scene||p.has_images_json?'One file missing':'Paste files',p.voice_state!=='done'?'':filesIn?'ok':'mid')}}
// pictures stacked sideways in a fixed-height row that scrolls; new ones never resize the node.
// mode 'dl': search and download progress, then the original. mode 'cut': the background being cut, then the cutout.
const REVEALED=new Set();
function imgStrip(mode,onBox){
  const row=el('div',{className:'istrip'+(mode==='cut'?' cutmode':'')}),boxes={};let pid='';
  const make=()=>{const raw=el('img',{className:'raw',alt:''}),cut=el('img',{className:'cut',alt:''}),scan=el('i',{className:'scan'}),spin=el('span',{className:'spin'}),
      lab=el('div',{className:'il'}),badge=el('b',{className:'ib'}),bar=pbar('thin'),box=el('div',{className:'ibox'},raw,cut,scan,spin,lab,badge,bar);
    return {box,raw,cut,scan,spin,lab,badge,bar}};
  const setSrc=(img,url)=>{if(!url){img.removeAttribute('src');img.dataset.u='';img.hidden=true;return}img.hidden=false;if(img.dataset.u!==url){img.dataset.u=url;img.src=url}};
  const reveal=(B,key)=>{REVEALED.add(key);B.rev=true;B.box.classList.add('revealing');const t0=performance.now();
    (function step(){const k=Math.min(1,(performance.now()-t0)/900),e=1-Math.pow(1-k,3);B.box.style.setProperty('--p',(e*100)+'%');
      if(k<1)requestAnimationFrame(step);else{B.rev=false;B.box.classList.remove('revealing')}})()};
  return {el:row,update(p){
    if(!p){if(pid){pid='';row.replaceChildren();for(const k in boxes)delete boxes[k]}return}
    if(p.id!==pid){pid=p.id;row.replaceChildren();for(const k in boxes)delete boxes[k]}
    const list=p.images.filter(i=>mode==='dl'||i.cutout),want=new Set(list.map(i=>i.name));
    for(const k of Object.keys(boxes))if(!want.has(k)){boxes[k].box.remove();delete boxes[k]}
    list.forEach((i,n)=>{let B=boxes[i.name];if(!B){B=boxes[i.name]=make();if(onBox)B.box.onclick=()=>onBox(i.name)}
      if(row.children[n]!==B.box)row.insertBefore(B.box,row.children[n]||null);
      const st=i.state,got=['downloaded','cutting','done'].includes(st)||(st==='failed'&&i.raw);
      B.lab.textContent=i.name;B.box.title=i.name+' · '+i.query+(i.reason?'\n'+i.reason:'')+(i.error?'\n'+i.error:'')+(onBox?'\nClick to open':'');
      B.box.className='ibox s-'+st+(mode==='cut'&&st==='cutting'?' cutting':'')+(B.rev?' revealing':'');
      B.spin.hidden=!(st==='queued'||(st==='downloading'&&!i.progress)||(mode==='cut'&&!got));
      B.bar.hidden=!(st==='downloading');B.bar.set(i.progress);
      setSrc(B.raw,got&&i.thumb?afile(p,i.thumb)+'&v='+encodeURIComponent((i.url||'').slice(-40)+i.src_w):'');
      if(mode==='dl'){setSrc(B.cut,'');
        B.badge.textContent=st==='queued'?'waiting':st==='downloading'?(i.message||'').replace('downloading','dl')+' '+i.progress+'%':st==='failed'?'failed':
          (i.src_w?i.src_w+'×'+i.src_h:'')+(i.cutout?' · cut':' · keep');
        B.badge.className='ib'+(st==='failed'?' bad':i.low?' warn':'')}
      else{const key=p.id+i.name+(i.cthumb||'')+i.w+'x'+i.h+(i.url||'').slice(-40);
        if(st==='done'&&i.cthumb){setSrc(B.cut,afile(p,i.cthumb)+'&v='+i.w+'x'+i.h+encodeURIComponent((i.url||'').slice(-40)));if(!REVEALED.has(key)){B.box.style.setProperty('--p','0%');if(B.cut.complete&&B.cut.naturalWidth)reveal(B,key);else B.cut.onload=()=>{if(!REVEALED.has(key))reveal(B,key)}}
          else if(!B.rev)B.box.style.setProperty('--p','100%')}
        else{setSrc(B.cut,'');B.box.style.setProperty('--p','0%')}
        B.badge.textContent=st==='done'?(i.cut&&i.cut.length?'glued: '+i.cut.join('+'):'whole'):st==='cutting'?'cutting':st==='failed'?'failed':got?'next':'waiting';
        B.badge.className='ib'+(st==='failed'?' bad':'')}})}}}
// ---- picture viewer: click a picture in Image search (or Cutout) to step through them, fetch another one, re-render
let IVIEW=null;
function openImgViewer(mode,name){
  closeImgViewer();const p0=aproj();if(!p0)return;
  const img=el('img',{className:'ivimg',alt:''}),spin=el('span',{className:'spin'}),stage=el('div',{className:'ivstage'},img,spin);
  const prev=el('button',{className:'ivnav l',title:'Previous (←)'},icon('chevron-left',18)),next=el('button',{className:'ivnav r',title:'Next (→)'},icon('chevron-right',18));
  const title=el('b'),count=el('span',{className:'dim small'}),close=el('button',{className:'ghost ivx',textContent:'×',title:'Close (Esc)'});
  const tabO=el('button',{textContent:'Original'}),tabC=el('button',{textContent:'Cut out'}),tabs=el('div',{className:'ivtabs'},tabO,tabC);
  const info=el('div',{className:'small dim ivinfo'}),src=el('a',{className:'small',target:'_blank',rel:'noopener',textContent:'Source'}),state=el('div',{className:'small'}),bar=pbar('thin');
  const again=el('button',{textContent:'Search again'}),cut=el('button',{className:'ghost'}),render=el('button',{className:'main',textContent:'Re-render'}),note=el('div',{className:'small warn'});
  const card=el('div',{className:'ivcard'},el('div',{className:'ivhead'},title,count,close),el('div',{className:'ivwrap'},stage,prev,next),tabs,info,src,state,bar,note,el('div',{className:'bar'},again,cut,render));
  const ov=el('div',{className:'ivover'},card);document.body.append(ov);
  const V=IVIEW={ov,name,view:mode==='cut'?'cut':'orig',timer:0,key:''};
  const list=p=>(p.images||[]).filter(i=>mode==='dl'||i.cutout);
  const go=d=>{const p=aproj();if(!p)return;const L=list(p),k=L.findIndex(i=>i.name===V.name);if(!L.length)return;V.name=L[(k+d+L.length)%L.length].name;paint()};
  prev.onclick=()=>go(-1);next.onclick=()=>go(1);close.onclick=closeImgViewer;ov.onclick=e=>{if(e.target===ov)closeImgViewer()};
  tabO.onclick=()=>{V.view='orig';paint()};tabC.onclick=()=>{V.view='cut';paint()};
  again.onclick=()=>{const p=aproj();if(p)aact(p.id,'research',{name:V.name}).then(()=>toast('Looking for a different picture for '+V.name+'.'))};
  cut.onclick=()=>{const p=aproj();if(p)aact(p.id,'cut',{name:V.name,hold:true})};
  render.onclick=()=>{const p=aproj();if(p)aact(p.id,'render').then(()=>toast('Rendering with the new pictures.'))};
  V.keys=e=>{if(e.key==='Escape')closeImgViewer();else if(e.key==='ArrowLeft')go(-1);else if(e.key==='ArrowRight')go(1)};document.addEventListener('keydown',V.keys);
  img.onload=()=>{spin.hidden=true};img.onerror=()=>{spin.hidden=true};
  function paint(){const p=aproj();if(!p||!IVIEW)return closeImgViewer();const L=list(p),i=L.find(x=>x.name===V.name)||L[0];if(!i)return closeImgViewer();V.name=i.name;
    const k=L.indexOf(i)+1,st=i.state,busy=st==='queued'||st==='downloading'||st==='cutting',hasCut=i.cutout&&st==='done'&&i.file;
    title.textContent=i.name;count.textContent=' '+k+' / '+L.length;prev.disabled=next.disabled=L.length<2;
    tabs.hidden=!i.cutout;tabC.disabled=!hasCut;const view=V.view==='cut'&&hasCut?'cut':'orig';tabO.classList.toggle('on',view==='orig');tabC.classList.toggle('on',view==='cut');
    const ver='&v='+encodeURIComponent((i.url||'').slice(-40)+(i.w||'')+(i.src_w||''));
    const url=view==='cut'?afile(p,'images/cut/'+String(i.file).split('/').pop())+ver:i.raw?afile(p,i.raw)+ver:'';
    stage.classList.toggle('checker',view==='cut');
    if(url&&img.dataset.u!==url){img.dataset.u=url;spin.hidden=false;img.hidden=false;img.src=url}else if(!url){img.hidden=true;img.dataset.u='';spin.hidden=!busy}
    info.textContent='searched: '+i.query+(i.type?' · '+i.type:'')+(i.src_w?' · '+i.src_w+'×'+i.src_h+(i.low?' (low resolution)':''):'')+(i.cutout?' · background removed':' · used whole')
      +((i.rejected||[]).length?' · '+i.rejected.length+' rejected':'')+(i.reason?' · '+i.reason:'');
    src.hidden=!i.url;if(i.url)src.href=i.url;
    state.textContent=st==='queued'?'Waiting to search...':st==='downloading'?(i.message||'searching')+' '+(i.progress||0)+'%':st==='cutting'?'Removing the background...':st==='failed'?'Failed: '+(i.error||''):st==='downloaded'?'Downloaded, finishing...':'';
    state.className='small'+(st==='failed'?' bad':'');bar.hidden=st!=='downloading';bar.set(i.progress||0);
    const imgBusy=p.images_state==='working'||p.images_state==='queued',rBusy=p.render_state==='working'||p.render_state==='queued';
    again.disabled=busy||imgBusy||rBusy;cut.disabled=busy||imgBusy||rBusy;cut.textContent=i.cutout?'Keep it whole':'Remove background';
    render.disabled=imgBusy||rBusy||!p.has_scene;render.textContent=rBusy?'Rendering '+(p.render_progress||0)+'%':'Re-render';
    note.textContent=p.hold_render&&!rBusy?'Pictures changed: press Re-render to put them in the video.':''}
  V.paint=paint;paint();V.timer=setInterval(paint,600)}
function closeImgViewer(){if(!IVIEW)return;clearInterval(IVIEW.timer);document.removeEventListener('keydown',IVIEW.keys);IVIEW.ov.remove();IVIEW=null}
function nodeSearch(N){
  const eng=kv('Engine'),st=kv('State'),pb=pbar('org'),strip=imgStrip('dl',name=>openImgViewer('dl',name)),
    err=el('div',{className:'small warn'}),again=el('button',{textContent:'Retry missing'}),all=el('button',{className:'ghost',textContent:'Download all again'});
  N.body.append(eng,st,pb,strip.el,err,el('div',{className:'bar'},again,all));
  again.onclick=async()=>{const p=aproj();if(!p)return;const n=p.images.filter(i=>i.state==='failed').length;
    if(!n)return toast('Nothing failed.');await aact(p.id,'images');toast('Retrying '+n+' picture'+(n>1?'s':'')+' with every search term.')};all.onclick=()=>{const p=aproj();if(p&&confirm('Search and download every picture again?'))aact(p.id,'images',{all:true})};
  return p=>{eng.set(ANIM.ddgs?'DuckDuckGo images (ddgs)':'missing: pip install ddgs',ANIM.ddgs?'':'bad');strip.update(p);
    if(!p||!p.images.length){st.set(!p?'select a project':'paste images.json');pb.hidden=true;err.textContent='';again.disabled=all.disabled=true;N.setTag('Idle','');return}
    const busy=p.images_state==='working',dl=p.images.filter(i=>['downloaded','cutting','done'].includes(i.state)).length;
    st.set((busy?'working · ':'')+dl+' of '+p.images.length+' downloaded',p.images_state==='failed'?'bad':'');pb.hidden=!busy;pb.set(Math.min(100,p.images_progress*2));
    const failed=p.images.filter(i=>i.state==='failed');
    err.replaceChildren(...failed.map(i=>el('div',{title:(i.why||[]).join('\n'),textContent:i.name+': '+(i.error||'failed')})));
    again.disabled=all.disabled=busy;again.textContent=failed.length?'Retry '+failed.length+' failed':'Retry missing';
    const working=busy&&p.images.some(i=>i.state==='downloading');
    N.setTag(working?'Downloading':p.images.some(i=>i.state==='failed')?'Some failed':dl===p.images.length?'Done':p.images_state==='queued'?'Queued':'Idle',
      working?'work':p.images.some(i=>i.state==='failed')?'bad':dl===p.images.length?'ok':'')}}
function nodeCutout(N){
  const srv=kv('rem.it'),fb=kv('Fallback'),msg=el('div',{className:'small dim'}),strip=imgStrip('cut',name=>openImgViewer('cut',name)),none=el('div',{className:'small dim'});
  N.body.append(srv,fb,msg,strip.el,none);
  return p=>{const r=ANIM.remit;srv.set(r.url+' · '+({up:'running',down:'not running',local:'not running',unknown:'checked on first cutout'}[r.state]||r.state),r.state==='up'?'ok':r.state==='down'?'bad':'');
    fb.set(r.rembg?'rembg installed':'none (pip install rembg)');msg.textContent=r.message||'Cutouts use rem.it when it runs (python3 remit.py), else rembg inside Clipper.';
    strip.update(p);const cuts=p?p.images.filter(i=>i.cutout):[];
    none.textContent=!p?'':!p.images.length?'No pictures yet.':!cuts.length?'No picture in this project needs its background removed.':cuts.filter(i=>i.state==='done').length+' of '+cuts.length+' cut out.';
    const busy=!!p&&p.images.some(i=>i.state==='cutting');
    N.setTag(busy?'Cutting':cuts.length&&cuts.every(i=>i.state==='done')?'Done':r.state==='up'?'rem.it':r.rembg?'rembg':'Setup',busy?'work':cuts.length&&cuts.every(i=>i.state==='done')||r.state==='up'||r.rembg?'ok':'bad')}}
function nodeManim(N){
  const ver=kv('Manim'),latex=kv('LaTeX'),st=kv('State'),pb=pbar('org'),hint=el('pre',{hidden:true}),err=el('pre',{hidden:true});
  const go=el('button',{className:'main',textContent:'Render'}),fix=el('button',{textContent:'Copy fix prompt',hidden:true}),logA=el('a',{textContent:'Render log',target:'_blank'}),stop=el('button',{className:'danger',textContent:'Stop'});
  const lay=el('div',{className:'small warn lay'});
  // Groq's automatic fix of a crash
  const gspin=el('span',{className:'spin'}),gmsg=el('b',{className:'small'}),gexp=el('div',{className:'small'}),gerr=el('div',{className:'small bad'});
  const gsum=el('summary',{className:'small'}),gedits=el('div',{className:'gedits'}),gdet=el('details',{},gsum,gedits);
  const gask=el('button',{textContent:'Ask Groq to fix'}),gorig=el('button',{className:'ghost',textContent:"Use Claude's original"}),gscene=el('a',{textContent:'scene.py',target:'_blank'});
  const gbox=el('div',{className:'gfix'},el('div',{className:'grow2'},gspin,gmsg),gexp,gerr,gdet,el('div',{className:'bar'},gask,gorig,gscene));
  gask.onclick=()=>{const p=aproj();if(p)aact(p.id,'groq_fix')};gorig.onclick=()=>{const p=aproj();if(p&&confirm("Put Claude's scene.py back (undo Groq's changes) and render it?"))aact(p.id,'scene_original')};
  let gk='';
  N.body.append(ver,latex,st,pb,hint,err,gbox,lay,el('div',{className:'bar'},go,fix,stop,logA));
  go.onclick=()=>{const p=aproj();if(p)aact(p.id,'render')};stop.onclick=()=>{const p=aproj();if(p)aact(p.id,'stop')};
  fix.onclick=async()=>{const p=aproj();if(!p)return;try{const d=await api('/api/anim/fixprompt?id='+p.id);toast((await copyText(d.text))?'Copied. Give it to Claude, then paste the fixed scene.py.':'Copy failed.')}catch(e){toast(e.message)}};
  return p=>{const m=ANIM.manim;ver.set(m.ok?(m.version||'installed'):'missing',m.ok?'ok':'bad');latex.set(m.latex?'installed':'not installed (Text only)');hint.hidden=m.ok;hint.textContent=m.hint;
    if(!p){st.set('select a project');pb.hidden=true;err.hidden=true;go.disabled=true;fix.hidden=true;stop.hidden=true;logA.hidden=true;gbox.hidden=true;N.setTag(m.ok?'Ready':'Setup',m.ok?'':'bad');return}
    const g=p.gfix||null,gw=g&&g.state==='working',failed=p.render_state==='failed';
    gbox.hidden=!(g||failed);gspin.hidden=!gw;
    gmsg.textContent=!g?(ANIM.groq&&ANIM.groq.key?'Groq did not try this crash.':'Add a Groq key so Groq can fix crashes.'):
      gw?(g.message||'Groq is fixing it')+(g.round?' (round '+g.round+' of '+(g.rounds||2)+')':''):
      g.state==='reverted'?"Back to Claude's original.":
      g.result==='worked'?'Fixed by Groq'+(g.round?' (round '+g.round+')':'')+': the render worked.':
      g.result==='gave_up'?"Groq couldn't fix it: copy the fix prompt for Claude.":
      g.state==='done'?(p.render_state==='working'||p.render_state==='queued'?"Re-rendering with Groq's fix (round "+g.round+')...':'Groq changed scene.py (round '+g.round+').'):
      g.state==='failed'?'Groq could not fix it.':'';
    gmsg.className='small'+(g&&g.result==='worked'?' ok':g&&(g.result==='gave_up'||g.state==='failed')?' bad':'');
    gexp.textContent=g&&g.explanation?'Groq: '+g.explanation:'';gerr.textContent=g&&g.error?g.error:'';
    const E=(g&&g.edits)||[],ek=JSON.stringify(E.map(e=>[e.find.length,e.replace.length,e.ok]));
    if(ek!==gk){gk=ek;gsum.textContent="Groq's changes ("+E.filter(e=>e.ok).length+(E.some(e=>!e.ok)?', '+E.filter(e=>!e.ok).length+' did not match':'')+')';
      gedits.replaceChildren(...E.map(e=>el('div',{className:'gedit'+(e.ok?'':' no')},el('pre',{className:'gold',textContent:e.find}),el('pre',{className:'gnew',textContent:e.replace||'(removed)'}),e.ok?'':el('div',{className:'small bad',textContent:e.how}))))}
    gdet.hidden=!E.length;gask.hidden=!(failed&&!gw);gorig.hidden=!(p.has_claude_scene&&!gw&&!(g&&g.result==='gave_up'));gscene.href=afile(p,'scene.py');
    const busy=p.render_state==='working',busyAny=busy||p.images_state==='working'||p.voice_state==='working';
    st.set(busy?'rendering '+p.render_progress+'%':p.render_state||(p.has_scene?'waiting':'needs scene.py'),p.render_state==='failed'?'bad':'');pb.hidden=!busy;pb.set(p.render_progress);
    const L=p.render_state==='done'?(p.layout||[]):[];
    lay.replaceChildren(...(L.length?[el('div',{style:'font-weight:600',textContent:L.length+' layout problem'+(L.length>1?'s':'')+' found while rendering:'}),...L.slice(0,8).map(x=>el('div',{textContent:'- '+x}))]:[]));
    err.hidden=p.render_state!=='failed';err.textContent=p.render_error||'';fix.hidden=!(p.render_state==='failed'||L.length);stop.hidden=!busyAny;
    const imgsReady=p.images_state==='done'||(!p.images.length&&['','done'].includes(p.images_state));
    go.disabled=busy||!p.has_scene||!imgsReady||!m.ok;go.textContent=p.render_state==='done'?'Render again':'Render';logA.hidden=!p.has_scene;logA.href=afile(p,'render.log');
    N.setTag(gw?'Groq fixing':busy?'Rendering':p.render_state==='done'?(L.length?'Done, '+L.length+' issues':(g&&g.result==='worked'?'Fixed by Groq':'Done')):p.render_state==='failed'?'Failed':p.render_state==='queued'?'Queued':m.ok?'Idle':'Setup',busy?'work':p.render_state==='done'?(L.length?'mid':'ok'):p.render_state==='failed'||!m.ok?'bad':p.render_state==='queued'?'mid':'')}}
// the watcher that runs on your Mac: finds Claude's scene.py / images.json in Downloads by their project id
function nodeWatch(N){
  const st=kv('Watcher'),where=kv('Folder'),scan=el('div',{className:'small dim'}),radar=el('div',{className:'radar'},el('i'),el('i'),el('i'));
  const cmd=el('pre',{className:'cmd'}),copy=el('button',{textContent:'Copy the command'}),dl=el('a',{textContent:'Download clipper_watch.py',href:'/anim/watcher.py'});
  const grabs=el('div',{className:'mini scopes'}),setup=el('div',{},el('div',{className:'small dim',textContent:'Run this once in Terminal on your Mac. It watches Downloads and sends Claude\'s files here.'}),cmd,el('div',{className:'bar'},copy,dl));
  N.body.append(el('div',{className:'wrow'},radar,el('div',{style:'flex:1;min-width:0'},st,where,scan)),setup,el('div',{className:'small dim',style:'margin-top:8px',textContent:'Grabbed'}),grabs);
  const text=()=>'curl -fsSL '+location.origin+'/anim/watcher.py -o ~/clipper_watch.py && python3 ~/clipper_watch.py '+location.origin;
  copy.onclick=async()=>toast((await copyText(text()))?'Copied. Paste it in Terminal on your Mac.':'Copy failed.');
  let gk='';
  return ()=>{const w=ANIM.watch,on=w.ago!=null&&w.ago<12;cmd.textContent=text();
    st.set(on?'online \u00b7 '+(w.host||'computer'):w.ago==null?'not running':'offline (last seen '+Math.round(w.ago)+'s ago)',on?'ok':'bad');
    where.set(w.folder||'-');radar.classList.toggle('on',on);
    scan.textContent=on?'Scanning every 2s \u00b7 '+w.scanned+' .py/.json files in the folder \u00b7 '+w.checked+' checked':'';
    setup.hidden=on&&(w.grabs||[]).length>0;
    const k=JSON.stringify(w.grabs.map(g=>[g.file,g.ok,g.message,Math.floor(g.ago/30)]));
    if(k!==gk){gk=k;grabs.replaceChildren(...(w.grabs.length?w.grabs.map(g=>el('div',{className:'mrow',title:g.message},
      el('span',{textContent:g.file+(g.title?' \u2192 '+g.title:'')}),el('span',{className:g.ok?'ok':'bad',textContent:(g.ok?'grabbed ':'refused ')+(g.ago<60?g.ago+'s':Math.round(g.ago/60)+'m')+' ago'}))):
      [el('div',{className:'small dim',textContent:'Nothing grabbed yet.'})]))}
    N.setTag(on?'Scanning':w.ago==null?'Setup':'Offline',on?'work':'bad')}}
function nodeAOutput(N){
  const vid=el('video',{controls:true,preload:'metadata',playsInline:true,className:'ovid'}),dl=el('a',{textContent:'Download'}),which=el('div',{className:'small dim'});
  const tB=copyBtn('Title',()=>(aproj()||{}).title),dB=copyBtn('Desc',()=>{const p=aproj()||{};return (p.description||'')+'\n\n'+(p.tags||'')}),rm=el('button',{className:'danger',textContent:'Remove project'});
  N.body.append(vid,which,el('div',{className:'bar'},tB,dB,dl),el('div',{className:'bar'},rm));let cur='';
  rm.onclick=()=>{const p=aproj();if(p&&confirm('Remove "'+p.title+'" and delete its folder (voice, pictures, video)?'))aact(p.id,'remove').then(()=>aselect(null))};
  return p=>{const has=p&&p.render_state==='done'&&p.output;const k=has?p.id+p.render_progress+p.output+'.'+(p.mix_v||0):'';
    if(k!==cur){cur=k;if(has){const u=afile(p,'final.mp4');vid.src=u+'&t='+Date.now();dl.href=u+'&download=1'}else{vid.removeAttribute('src');vid.load()}}
    vid.hidden=dl.hidden=!has;which.textContent=!p?'Select a project.':has?'1080x1920 · also copied to '+ANIM.folder+'/ready':'Nothing rendered yet.';tB.disabled=dB.disabled=rm.disabled=!p;
    N.setTag(has?'Ready':'Idle',has?'ok':'')}}
// ---- SFX: Claude's sfx.json requests, the library candidates, Groq's picks, levels and re-mix
const SFXPLAYER=new Audio();let SFXPLAYING='';
function sfxPaint(){document.querySelectorAll('[data-sfx]').forEach(b=>{const on=b.dataset.sfx===SFXPLAYING&&!SFXPLAYER.paused;b.replaceChildren(icon(on?'pause':'play',12))})}
['play','pause','ended','error'].forEach(ev=>SFXPLAYER.addEventListener(ev,()=>{if(ev==='ended'||ev==='error')SFXPLAYING='';sfxPaint();if(ev==='error')toast('That sound could not be played.')}));
function sfxBtn(get){const b=el('button',{className:'vplay',title:'Play'});b.append(icon('play',12));
  b.onclick=e=>{e.stopPropagation();const s=get();if(!s)return;b.dataset.sfx=s.id;if(SFXPLAYING===s.id&&!SFXPLAYER.paused){SFXPLAYER.pause();return}
    SFXPLAYING=s.id;b.replaceChildren(el('span',{className:'spin'}));SFXPLAYER.src=s.src||('/anim/sfxplay?id='+encodeURIComponent(s.id));SFXPLAYER.play().catch(e=>{toast('Could not play: '+e.message);sfxPaint()})};return b}
// every Re-mix button sends all the changed levels of the project (SFX, music, low-pass) together
const MIXLOCAL={};
function mixLocal(p){return MIXLOCAL[p.id]||(MIXLOCAL[p.id]={volume:p.sfx_volume??25,gains:{...(p.sfx_gain||{})},music_volume:p.music_volume??15,music_fade:p.music_fade??6,music_duck:p.music_duck??true,
  lowpass:{on:(p.lowpass||{}).on??true,cutoff:(p.lowpass||{}).cutoff??500,spans:((p.lowpass||{}).spans||[]).map(x=>!!x.on)},dirty:false})}
function mixSync(p){const L=mixLocal(p);if(!L.dirty){Object.assign(L,{volume:p.sfx_volume??25,gains:{...(p.sfx_gain||{})},music_volume:p.music_volume??15,music_fade:p.music_fade??6,music_duck:p.music_duck??true,
  lowpass:{on:(p.lowpass||{}).on??true,cutoff:(p.lowpass||{}).cutoff??500,spans:((p.lowpass||{}).spans||[]).map(x=>!!x.on)}})}return L}
function sendMix(p){const L=mixLocal(p);L.dirty=false;return aact(p.id,'mix',{volume:L.volume,gains:L.gains,music_volume:L.music_volume,music_fade:L.music_fade,music_duck:L.music_duck,lowpass:L.lowpass})}
function mixStatus(p,L){return p.mix_state==='working'?'Downloading and mixing...':L.dirty?'Changed: press Re-mix video.':''}
const fmtDur=d=>d==null?'?':(+d).toFixed(2).replace(/0$/,'')+' s';
function nodeSfx(N){
  const lib=el('div',{className:'small dim'}),cats=el('div',{className:'sfxcats'});
  const vol=el('input',{type:'range',min:0,max:100,step:1}),volv=el('b'),list=el('div',{className:'sfxlist'}),st=el('div',{className:'small dim'}),err=el('div',{className:'small bad'});
  const mix=el('button',{className:'main',textContent:'Re-mix video'}),repick=el('button',{textContent:'Pick again'});
  const q=el('input',{placeholder:'Browse the library: whoosh, click, coin...'}),cat=el('select'),res=el('div',{className:'mini sfxres'});
  const browse=el('details',{},el('summary',{className:'small',textContent:'Browse the library'}),cats,el('div',{className:'bar'},q,cat),res);
  N.body.append(lib,el('div',{className:'kv'},el('span',{textContent:'SFX volume'}),volv),vol,list,st,err,el('div',{className:'bar'},mix,repick),browse);
  let rk='',rows={};const loc=mixLocal;
  vol.oninput=()=>{const p=aproj();if(!p)return;const L=loc(p);L.volume=+vol.value;L.dirty=true;volv.textContent=vol.value+'%'};
  mix.onclick=()=>{const p=aproj();if(p)sendMix(p)};
  repick.onclick=()=>{const p=aproj();if(p)aact(p.id,'sfx_pick')};
  let t=0;const search=()=>{clearTimeout(t);t=setTimeout(async()=>{try{const d=await api('/api/anim/sfx?q='+encodeURIComponent(q.value)+'&cat='+encodeURIComponent(cat.value));
    res.replaceChildren(...(d.sounds.length?d.sounds.map(s=>el('div',{className:'mrow sfxrow',title:(s.tags||[]).join(', ')+' · '+s.pack},sfxBtn(()=>s),
      el('span',{className:'grow',textContent:s.name}),el('span',{className:'dim',textContent:s.cat+' · '+fmtDur(s.dur)}))):[el('div',{className:'small dim',textContent:'No match.'})]))}catch(e){}},250)};
  q.oninput=search;cat.onchange=search;let ck='';
  const make=(p,r)=>{const bar=pbar('thin'),head=el('div',{className:'vt'}),req=el('div',{className:'vs'}),pickT=el('div',{className:'sfxpick'}),why=el('div',{className:'vs'});
    const sel=el('select',{className:'sfxsel'}),g=el('input',{type:'range',min:0,max:200,step:5,className:'sg'}),gv=el('span',{className:'small'}),again=el('button',{className:'ghost',textContent:'Re-pick',title:'Search and let Groq choose again'});
    const play=sfxBtn(()=>{const P=aproj(),R=P&&(P.sfx||[]).find(x=>x.key===r.key);return R&&R.pick});
    sel.onchange=()=>{const P=aproj();if(P)aact(P.id,'sfx_choose',{key:r.key,sid:sel.value}).then(()=>{loc(P).dirty=true})};
    again.onclick=()=>{const P=aproj();if(P)aact(P.id,'sfx_pick',{key:r.key})};
    g.oninput=()=>{const P=aproj();if(!P)return;const L=loc(P);L.gains[r.key]=+g.value;L.dirty=true;gv.textContent=g.value+'%'};
    const row=el('div',{className:'vrow sfxp'},play,el('div',{style:'min-width:0;flex:1'},head,req,pickT,why,el('div',{className:'sgrow'},sel,again),bar,el('div',{className:'sgrow'},g,gv)));
    return {row,bar,head,req,pickT,why,sel,g,gv,sk:''}};
  return p=>{const L0=ANIM.sfxlib||{};
    lib.textContent=L0.count?'Library: '+L0.count.toLocaleString()+' sounds':'No sound library: put clipper-sounds.json at '+(L0.file||'~/clipper/clipper-sounds.json');lib.className=L0.count?'small dim':'small bad';
    const k=JSON.stringify(L0.cats);if(k!==ck){ck=k;cats.replaceChildren(...Object.entries(L0.cats||{}).filter(([,n])=>n).map(([c,n])=>el('span',{className:'chip',textContent:c+' '+n})));
      cat.replaceChildren(el('option',{value:'',textContent:'All'}),...Object.keys(L0.cats||{}).filter(c=>L0.cats[c]).map(c=>el('option',{value:c,textContent:c})))}
    if(!p){list.replaceChildren(el('div',{className:'empty',textContent:'Select a project.'}));mix.disabled=repick.disabled=vol.disabled=true;st.textContent=err.textContent='';N.setTag(L0.count?'Ready':'No library',L0.count?'':'bad');rk='';return}
    const L=mixSync(p);
    if(document.activeElement!==vol){vol.value=L.volume;volv.textContent=L.volume+'%'}vol.disabled=false;
    const S=(p.sfx||[]).filter(r=>r.key),key=p.id+':'+S.map(s=>s.key).join();
    if(key!==rk){rk=key;rows={};list.replaceChildren(...(S.length?S.map(r=>(rows[r.key]=make(p,r)).row):[el('div',{className:'empty',textContent:'No sounds yet: the Groq Director plans them after the render.'})]))}
    for(const r of S){const R=rows[r.key];if(!R)continue;const n=(p.sfx_counts||{})[r.key];
      R.head.textContent=r.key;R.req.textContent='asked: '+r.search+(r.category?' · '+r.category:'')+(r.length?' · '+fmtDur(r.length):'')+(r.why?' · '+r.why:'');
      const pk=r.pick;R.pickT.textContent=pk?'→ '+pk.name+' · '+pk.cat+' · '+fmtDur(pk.dur)+(pk.credit_required?' · credit needed':''):
        r.state==='none'?'nothing fits: '+(r.error||''):r.state==='picking'?'Groq is choosing...':'searching...';
      R.pickT.classList.toggle('bad',r.state==='none');
      R.why.textContent=pk?(r.pick_why||'')+(n!=null?' · played '+n+'×':'')+(r.dl_state==='failed'?' · '+r.error:''):'';
      const sk=(r.candidates||[]).map(c=>c.id).join()+'|'+(pk&&pk.id);
      if(sk!==R.sk){R.sk=sk;R.sel.replaceChildren(...(r.candidates||[]).map((c,i)=>el('option',{value:c.id,textContent:(i+1)+'. '+c.name+' · '+fmtDur(c.dur)})));if(pk)R.sel.value=pk.id;R.sel.disabled=(r.candidates||[]).length<2}
      R.bar.hidden=r.dl_state!=='working';R.bar.set(r.dl||0);R.row.classList.toggle('bad',r.state==='none'||r.dl_state==='failed');
      const gv=L.gains[r.key]??100;if(document.activeElement!==R.g){R.g.value=gv;R.gv.textContent=gv+'%'}}
    const picking=p.sfx_state==='working',mixing=p.mix_state==='working',none=S.filter(r=>r.state==='none').length;
    mix.disabled=mixing||picking||p.render_state!=='done';repick.disabled=picking||!S.length;
    st.textContent=picking?(p.sfx_message||'Picking sounds...'):mixing?'Downloading the sounds and mixing...':L.dirty?'Changed: press Re-mix video.':
      p.render_state==='done'&&p.sfx_used!=null?p.sfx_used+' sound cues mixed under the voice'+(p.sfx_faded?' ('+p.sfx_faded+' faded before the next line)':'')+'.'+((p.sfx_missing||[]).length?' Not in sfx.json: '+p.sfx_missing.join(', ')+'.':''):S.length?'Mixed in when the video renders.':'';
    err.textContent=p.mix_state==='failed'?p.mix_error:(p.sfx_message&&/Groq/.test(p.sfx_message)&&!picking?p.sfx_message:'');
    N.setTag(picking?'Picking':mixing?'Mixing':none?none+' not found':L.dirty?'Changed':S.length?(p.render_state==='done'?'Mixed':'Picked'):'Idle',picking||mixing?'work':none?'bad':L.dirty?'mid':S.length?'ok':'')}}
function nodeMusic(N){
  const brief=el('div',{className:'small'}),pickT=el('div',{className:'sfxpick'}),why=el('div',{className:'small dim'}),msg=el('div',{className:'small dim'}),err=el('div',{className:'small bad'});
  const list=el('div',{className:'sfxlist'}),vol=el('input',{type:'range',min:0,max:60,step:1}),volv=el('b'),fade=el('input',{type:'range',min:1,max:20,step:0.5}),fadev=el('b');
  const duck=el('input',{type:'checkbox'}),mix=el('button',{className:'main',textContent:'Re-mix video'}),again=el('button',{textContent:'Search again'}),st=el('div',{className:'small dim'});
  N.body.append(brief,pickT,why,msg,err,el('div',{className:'kv'},el('span',{textContent:'Music volume'}),volv),vol,el('div',{className:'kv'},el('span',{textContent:'Fade-out at the end'}),fadev),fade,
    el('label',{className:'small chk'},duck,el('span',{textContent:' Dip the music under the voice'})),list,st,el('div',{className:'bar'},mix,again));
  const upd=f=>()=>{const p=aproj();if(!p)return;const L=mixLocal(p);f(L);L.dirty=true;paint(p)};
  vol.oninput=upd(L=>L.music_volume=+vol.value);fade.oninput=upd(L=>L.music_fade=+fade.value);duck.onchange=upd(L=>L.music_duck=duck.checked);
  mix.onclick=()=>{const p=aproj();if(p)sendMix(p)};again.onclick=()=>{const p=aproj();if(p)aact(p.id,'music_pick')};
  let rk='';
  const paint=p=>{const L=mixSync(p);if(document.activeElement!==vol)vol.value=L.music_volume;volv.textContent=L.music_volume+'%';if(document.activeElement!==fade)fade.value=L.music_fade;fadev.textContent=(+L.music_fade).toFixed(1)+' s';duck.checked=!!L.music_duck};
  return p=>{const m=p&&p.music;
    if(!p||!m){brief.textContent=p?'No music yet: the Groq Director picks it after the render.':'Select a project.';pickT.textContent=why.textContent=msg.textContent=err.textContent=st.textContent='';list.replaceChildren();rk='';
      mix.disabled=again.disabled=vol.disabled=fade.disabled=duck.disabled=true;N.setTag('Idle','');return}
    vol.disabled=fade.disabled=duck.disabled=false;paint(p);const b=m.brief||{};
    brief.textContent=[b.genre,b.mood].filter(Boolean).join(' · ')+((b.search||[]).length?' · searching: '+b.search.join(' / '):'');
    const pk=m.pick;pickT.textContent=pk?'→ '+pk.title+' · '+(pk.uploader||'')+' · '+Math.round(pk.duration||0)+' s':'';why.textContent=pk?(m.why||'').replace(/\s*\(Groq:[^)]*\)?/,' (Groq was busy: best search match)'):'';
    msg.textContent=m.message||'';err.textContent=m.state==='failed'||m.error?m.error:'';
    const res=m.results||[],k=p.id+':'+res.map(r=>r.url).join()+'|'+(pk&&pk.url);
    if(k!==rk){rk=k;list.replaceChildren(...res.map((r,i)=>{const on=pk&&pk.url===r.url,use=el('button',{className:'ghost',textContent:on?'Chosen':'Use',disabled:on});
      use.onclick=()=>aact(p.id,'music_choose',{k:i}).then(()=>{mixLocal(p).dirty=true});
      const row=el('div',{className:'vrow sfxp'+(on?' sel':'')},sfxBtn(()=>({id:'m'+p.id+i,src:'/anim/musicplay?id='+p.id+'&k='+i})),el('div',{style:'min-width:0;flex:1'},el('div',{className:'vt',textContent:r.title}),
        el('div',{className:'sgrow'},el('span',{className:'vs grow',textContent:(r.uploader||'')+' · '+Math.round(r.duration||0)+' s'+(r.genre?' · '+r.genre:'')}),use)));row.title='Play: the first 75 s (it is fetched by the server, give it a few seconds)';return row}))}
    const busy=m.state==='working'||m.state==='queued';mix.disabled=busy||p.mix_state==='working'||p.render_state!=='done';again.disabled=busy;
    st.textContent=mixStatus(p,mixLocal(p))||(p.render_state==='done'&&p.music_used?'In the video.':'');
    N.setTag(busy?'Searching':m.state==='failed'?'Failed':mixLocal(p).dirty?'Changed':pk?'Picked':'Idle',busy?'work':m.state==='failed'?'bad':mixLocal(p).dirty?'mid':pk?'ok':'')}}
function nodeLowpass(N){
  const on=el('input',{type:'checkbox'}),cut=el('input',{type:'range',min:150,max:2000,step:10}),cutv=el('b'),list=el('div',{className:'mini'}),st=el('div',{className:'small dim'});
  const mix=el('button',{className:'main',textContent:'Re-mix video'});
  N.body.append(el('div',{className:'small dim',textContent:'On the dramatic lines the Groq Director marked, the music and sounds go muffled so the words hit harder. The voice stays clear.'}),
    el('label',{className:'small chk'},on,el('span',{textContent:' Low-pass on'})),el('div',{className:'kv'},el('span',{textContent:'Cutoff (lower = more muffled)'}),cutv),cut,list,st,el('div',{className:'bar'},mix));
  const upd=f=>()=>{const p=aproj();if(!p)return;const L=mixLocal(p);f(L);L.dirty=true};
  on.onchange=upd(L=>L.lowpass.on=on.checked);cut.oninput=upd(L=>{L.lowpass.cutoff=+cut.value;cutv.textContent=cut.value+' Hz'});
  mix.onclick=()=>{const p=aproj();if(p)sendMix(p)};let rk='';
  return p=>{const lp=p&&p.lowpass;
    if(!p||!lp){list.replaceChildren(el('div',{className:'empty',textContent:p?'No dramatic lines yet: the Groq Director marks them after the render.':'Select a project.'}));on.disabled=cut.disabled=mix.disabled=true;st.textContent='';rk='';N.setTag('Idle','');return}
    const L=mixSync(p);on.disabled=cut.disabled=false;on.checked=!!L.lowpass.on;if(document.activeElement!==cut){cut.value=L.lowpass.cutoff;cutv.textContent=L.lowpass.cutoff+' Hz'}
    const sp=lp.spans||[],k=p.id+':'+sp.map(x=>x.phrase).join('|');
    if(k!==rk){rk=k;list.replaceChildren(...(sp.length?sp.map((x,i)=>{const cb=el('input',{type:'checkbox',disabled:x.s==null});cb.checked=!!L.lowpass.spans[i];
      cb.onchange=()=>{const P=aproj();if(!P)return;const LL=mixLocal(P);LL.lowpass.spans[i]=cb.checked;LL.dirty=true};
      return el('label',{className:'mrow lprow'},cb,el('span',{className:'grow',textContent:'“'+x.phrase+'”'}),el('span',{className:x.s==null?'bad':'dim',textContent:x.s==null?'not found in the script':x.s.toFixed(1)+'–'+x.e.toFixed(1)+' s'}))}):
      [el('div',{className:'empty',textContent:'No dramatic lines marked.'})]))}
    mix.disabled=p.mix_state==='working'||p.render_state!=='done';st.textContent=mixStatus(p,L);
    const n=sp.filter((x,i)=>x.s!=null&&L.lowpass.spans[i]).length;
    N.setTag(!L.lowpass.on?'Off':L.dirty?'Changed':n?n+' line'+(n>1?'s':''):'Idle',!L.lowpass.on?'':L.dirty?'mid':n?'ok':'')}}
// ---- the Groq Director: cursive words before the render, the sound/music/dips plan after it, crash fixes
function nodeDirector(N){
  const fst=el('div',{className:'grow2'},el('span',{className:'spin'}),el('b',{className:'small'})),fwhy=el('div',{className:'small dim'}),chips=el('div',{className:'sfxcats'}),pool=el('div',{className:'small dim'});
  const shuffle=el('button',{textContent:'Shuffle fonts'}),fagain=el('button',{className:'ghost',textContent:'Choose cursive again'});
  const sst=el('div',{className:'grow2'},el('span',{className:'spin'}),el('b',{className:'small'})),sexp=el('div',{className:'small dim'}),scount=el('div',{className:'small'}),serr=el('div',{className:'small bad'});
  const plan=el('div',{className:'mini dplan'}),pdet=el('details',{},el('summary',{className:'small',textContent:'The plan'}),plan),sagain=el('button',{textContent:'Plan the sounds again'});
  const fx=el('div',{className:'small'});
  N.body.append(el('div',{className:'flabel',textContent:'Fonts'}),fst,fwhy,chips,pool,el('div',{className:'bar'},shuffle,fagain),
    el('div',{className:'flabel',textContent:'Sounds, music and dips'}),sst,sexp,scount,serr,pdet,el('div',{className:'bar'},sagain),
    el('div',{className:'flabel',textContent:'Crash fixes'}),fx);
  shuffle.onclick=()=>{const p=aproj();if(p)aact(p.id,'fonts_shuffle').then(()=>toast('New fonts: re-rendering.'))};
  fagain.onclick=()=>{const p=aproj();if(p)aact(p.id,'director_fonts')};sagain.onclick=()=>{const p=aproj();if(p)aact(p.id,'director_sound')};
  const line=(box,busy,text,cls)=>{box.children[0].hidden=!busy;box.children[1].textContent=text;box.children[1].className='small'+(cls?' '+cls:'')};
  let ck='',pk='';
  return p=>{const G=ANIM.groq||{};
    if(!p){line(fst,false,'Select a project.');line(sst,false,'');[fwhy,pool,sexp,scount,serr,fx].forEach(x=>x.textContent='');chips.replaceChildren();plan.replaceChildren();pdet.hidden=true;
      shuffle.disabled=fagain.disabled=sagain.disabled=true;N.setTag(G.key?'Ready':'No key',G.key?'':'bad');ck=pk='';return}
    const D=p.director||{},F=D.fonts||{},S=D.sound||{},fb=F.state==='working'||F.state==='queued',sb=S.state==='working'||S.state==='queued',rb=p.render_state==='working'||p.render_state==='queued';
    line(fst,fb,fb?(F.message||'Groq is choosing the cursive words'):F.state==='done'?((F.cursive||[]).length?(F.cursive.length+' of '+(F.texts||[]).length+' texts in cursive'):((F.texts||[]).length?'No cursive in this one':'No texts found in scene.py')):F.state==='failed'?'Could not choose: '+(F.error||''):p.has_scene?'Waiting for scene.py':'Waiting for scene.py',F.state==='failed'?'bad':'');
    fwhy.textContent=F.why||'';
    const k=JSON.stringify([F.texts,F.cursive]);if(k!==ck){ck=k;const cur=new Set(F.cursive||[]);chips.replaceChildren(...(F.texts||[]).slice(0,40).map(t=>el('span',{className:'chip'+(cur.has(t)?' curs':''),textContent:t,title:cur.has(t)?'cursive':'random font'})))}
    pool.textContent=(ANIM.fonts||[]).length?'Fonts: '+(ANIM.fonts||[]).map(f=>f.family+(f.role==='emphasis'?' (cursive)':'')).join(', ')+' · the rest are dealt at random':'';
    shuffle.disabled=fagain.disabled=fb||rb||!p.has_scene;
    line(sst,sb,sb?(S.message||'Groq is planning'):S.state==='done'?'Planned '+S.cues+' sound cues ('+S.sounds+' different sounds)'+(p.music&&p.music.brief?', music and '+((p.lowpass||{}).spans||[]).length+' dramatic lines':''):S.state==='failed'?'Could not plan':p.render_state==='done'?'Not planned yet':'Plans the sounds after the first render',S.state==='failed'?'bad':'');
    sexp.textContent=S.explanation||'';serr.textContent=S.state==='failed'?S.error||'':'';
    scount.textContent=S.state==='done'&&p.music&&p.music.brief?'Music: '+[p.music.brief.genre,p.music.brief.mood].filter(Boolean).join(' · '):'';
    const P=S.plan||[],kk=JSON.stringify(P);if(kk!==pk){pk=kk;const names=Object.fromEntries((p.sfx||[]).map(r=>[r.key,r.search]));
      plan.replaceChildren(...P.map(c=>el('div',{className:'mrow'},el('span',{className:'dim',textContent:(+c.t).toFixed(2)+'s'}),el('span',{className:'grow',textContent:(names[c.id]||c.id)+(c.why?' · '+c.why:'')}))))}
    pdet.hidden=!P.length;sagain.disabled=sb||p.render_state!=='done';
    const g=p.gfix;fx.textContent=!g?'None needed.':g.state==='working'?'Groq is fixing a crash (round '+(g.round||1)+')...':g.result==='worked'?'Groq fixed a crash: '+(g.explanation||''):g.result==='gave_up'?"Groq couldn't fix a crash: see the Manim node for Claude's fix prompt.":g.state==='done'?'Groq changed scene.py: '+(g.explanation||''):'';
    N.setTag(fb?'Fonts':sb?'Planning':g&&g.state==='working'?'Fixing':S.state==='failed'||F.state==='failed'?'Problem':S.state==='done'?'Done':'Idle',fb||sb||(g&&g.state==='working')?'work':S.state==='failed'||F.state==='failed'?'bad':S.state==='done'?'ok':'')}}
const ANIM_DEFS={director:[1590,900,360,'Groq Director'],sfx:[1990,40,360,'SFX'],music:[1990,700,360,'Music (SoundCloud)'],lowpass:[2390,700,330,'Low-pass on dramatic lines'],watch:[790,1060,340,'Downloads watcher (your Mac)'],channel:[40,40,330,'Channel'],groq:[40,420,330,'Groq scripts'],inspo:[430,700,300,'Inspo'],docker:[430,40,300,'Docker'],kokoro:[430,360,300,'Kokoro voice'],
  voice:[790,40,320,'Voice'],scene:[790,470,340,'Scene prompt: images.json + scene.py'],search:[1190,40,340,'Image search'],cutout:[1190,470,340,'Cutout (rem.it)'],
  manim:[1590,40,320,'Manim render'],output:[1590,470,320,'Output']};
const ANIM_WIRES=[['groq','director'],['scene','director'],['director','manim'],['manim','director'],['director','sfx'],['director','music'],['director','lowpass'],['sfx','output'],['music','lowpass'],['music','output'],['watch','scene'],['channel','groq'],['channel','inspo'],['inspo','scene'],['groq','voice'],['docker','kokoro'],['kokoro','voice'],['voice','scene'],['scene','search'],['search','cutout'],
  ['cutout','manim'],['voice','manim'],['manim','output']];
function buildAnimBoard(){
  return makeBoard({key:'anodes8',defs:ANIM_DEFS,wires:ANIM_WIRES,w:2780,h:1640,ready:()=>!!ANIM,sel:aproj,
    setup:N=>({director:nodeDirector(N.director),sfx:nodeSfx(N.sfx),music:nodeMusic(N.music),lowpass:nodeLowpass(N.lowpass),watch:nodeWatch(N.watch),channel:nodeChannel(N.channel),groq:nodeGroq(N.groq),inspo:nodeInspo(N.inspo),docker:nodeDocker(N.docker),kokoro:nodeKokoro(N.kokoro),voice:nodeVoice(N.voice),
      scene:nodeScene(N.scene),search:nodeSearch(N.search),cutout:nodeCutout(N.cutout),manim:nodeManim(N.manim),output:nodeAOutput(N.output)})})}

// ---------------------------------------------------------------- inspector
const INSP={id:null,cs:null,parts:null};
function updateInspector(){const box=$('#insp'),c=BYID[SEL];
  if(!c||!['pipeline','editor'].includes(VIEW)){if(INSP.id!==''){INSP.id='';INSP.cs=null;box.replaceChildren(el('div',{className:'empty',textContent:VIEW==='pipeline'||VIEW==='editor'?'Select a clip in the list on the left.':'The inspector shows the selected clip on the Pipeline and Re-edit pages.'}))}return}
  if(INSP.id!==c.id){INSP.id=c.id;INSP.cs={...DEFAULT_STYLE,...(c.style||{})};
    const tag=el('span',{className:'tag'}),title=el('div',{className:'t'}),sub=el('div',{className:'small dim'});
    const post=el('button',{className:'go',textContent:'Post'}),scrap=el('button',{className:'danger',textContent:'Scrap'}),posted=el('div',{className:'small dim'});
    post.onclick=()=>verdict(c.id,'post');scrap.onclick=()=>verdict(c.id,'scrap');
    const bOpen=el('button',{className:'main',textContent:'Open editor',onclick:()=>setView('editor')}),bTrim=el('button',{textContent:'Trim',onclick:()=>editClip(BYID[c.id],refresh)}),
      bAn=el('button',{textContent:'Analyse',onclick:()=>analyseClip(c.id)}),bRen=el('button',{textContent:'Render',onclick:()=>renderClip(c.id)}),bStop=el('button',{className:'danger',textContent:'Stop',onclick:()=>stopClip(c.id)});
    const save=el('button',{textContent:'Save style'});let dirty=false;
    const styles=styleControls(INSP.cs,()=>{dirty=true;save.classList.add('main')});
    save.onclick=async()=>{try{await api('/api/clip/style',{id:c.id,style:INSP.cs});dirty=false;save.classList.remove('main');toast('Style saved. The next render uses it.')}catch(e){toast(e.message)}};
    const info=el('div');
    box.replaceChildren(el('div',{className:'ih'},el('div',{className:'bar',style:'margin:0 0 4px'},el('span',{className:'flabel',textContent:'CLIP'}),tag),title,sub),
      el('div',{className:'sec'},el('div',{className:'st'},'Publish'),el('div',{className:'bar'},copyBtn('Title',()=>(BYID[c.id]||{}).post_title),copyBtn('Desc',()=>(BYID[c.id]||{}).post_desc)),el('div',{className:'bar'},post,scrap),posted),
      el('div',{className:'sec'},el('div',{className:'st'},'Actions'),el('div',{className:'bar'},bOpen,bTrim,bAn,bRen,bStop)),
      el('div',{className:'sec'},el('div',{className:'st'},'Style',save),styles),
      el('div',{className:'sec'},el('div',{className:'st'},'Info'),info));
    INSP.parts={tag,title,sub,post,scrap,posted,bTrim,bAn,bRen,bStop,styles,info,ik:''}}
  const p=INSP.parts,s=stage(c);p.tag.textContent=s.t;p.tag.className='tag '+s.k;p.title.textContent=c.title;p.sub.textContent=c.label+(c.length?' · '+c.length+'s':'');
  const hasFile=!!(c.reframe||c.output);p.post.disabled=p.scrap.disabled=!hasFile;p.post.classList.toggle('on',c.verdict==='post');p.scrap.classList.toggle('on',c.verdict==='scrap');p.post.textContent=c.verdict==='post'?'Posted':'Post';
  p.posted.textContent=c.verdict==='post'&&c.posted?'In the post folder as '+c.posted:'';
  p.bTrim.disabled=!c.output||isActive(c);p.bAn.disabled=c.state!=='done'||isActive(c);p.bRen.disabled=c.analysis_state!=='done'||isActive(c);p.bStop.hidden=!isActive(c);
  const ik=[c.output,c.reframe,c.track_label,c.file].join('|');if(ik!==p.ik){p.ik=ik;p.info.replaceChildren(...field('Source',c.file),...field('Subtitles',c.imported?'none (imported)':c.podcast?'YouTube captions':c.track_label||c.track),...field('Plain cut',c.output),...field('Reframed short',c.reframe))}}
function syncInspectorStyle(){INSP.parts&&INSP.parts.styles.sync()}

// ---------------------------------------------------------------- re-edit page: the frame editor
function editorView(){const root=el('div');let key='',inst=null;
  root.ondragover=e=>{if([...e.dataTransfer.types].includes('Files'))e.preventDefault()};
  root.ondrop=e=>{if(e.dataTransfer.files.length){e.preventDefault();SIDES.editor.drop(e.dataTransfer.files[0])}};
  const update=()=>{const c=BYID[SEL];const k=c?[c.id,c.output,c.state==='done',c.analysis_state==='done'?'done':c.analysis_state==='working'?'working':'no'].join('|'):'';
    if(k!==key){key=k;inst&&inst.destroy&&inst.destroy();inst=null;
      if(!c)root.replaceChildren(el('div',{className:'empty big'},el('h2',{textContent:'Re-edit'}),el('p',{textContent:'Drop a zip of clips on the left (or anywhere here). Clipper finds the clips again, so you can drag the 9:16 frame where you want it, move the captions, render again, and mark each one Post or Scrap.'}),el('p',{textContent:'Or pick a clip on the Pipeline page and press Open editor.'})));
      else{inst=c.state!=='done'?waitCard(c):c.analysis_state==='done'?frameEditor(c):analyseCard(c);root.replaceChildren(inst.el)}}
    inst&&inst.update&&inst.update(c)};
  return {el:root,update,hide(){inst&&inst.pause&&inst.pause()}}}
function waitCard(c){const st=el('div',{className:'small dim'}),pb=pbar('org');
  const root=el('div',{className:'fe'},el('div',{className:'fe-top'},el('h2',{textContent:c.title})),st,pb,el('p',{className:'dim',textContent:'The editor opens when the plain cut is done.'}));
  return {el:root,update(c){st.textContent=c.state==='failed'?c.error:c.status;st.className='small '+(c.state==='failed'?'bad':'dim');pb.hidden=c.state==='failed';pb.set(c.progress)}}}
function analyseCard(c){const live=liveView('livebox big'),pb=pbar('org'),msg=el('div',{className:'small dim'}),err=el('p',{className:'bad'}),models=el('div',{className:'small dim'}),mb=pbar();
  const run=el('button',{className:'main',textContent:'Analyse',onclick:()=>analyseClip(c.id)}),stop=el('button',{className:'danger',textContent:'Stop',onclick:()=>stopClip(c.id)});
  const tB=copyBtn('Title',()=>(BYID[c.id]||{}).post_title),dB=copyBtn('Desc',()=>(BYID[c.id]||{}).post_desc),post=el('button',{className:'go',textContent:'Post',onclick:()=>verdict(c.id,'post')}),scrap=el('button',{className:'danger',textContent:'Scrap',onclick:()=>verdict(c.id,'scrap')});
  const vid=el('video',{controls:true,preload:'metadata',className:'res',src:'/clip?name='+encodeURIComponent(c.output)});
  const vertical=el('div',{hidden:true},el('p',{textContent:'This video is already vertical, so there is no frame to move. Check it and post or scrap it.'}),vid);
  const root=el('div',{className:'fe'},el('div',{className:'fe-top'},el('h2',{textContent:c.title}),run,stop),live.box,pb,msg,models,mb,err,vertical,el('div',{className:'bar'},tB,dB,post,scrap));
  return {el:root,pause(){vid.pause()},update(c){const on=c.analysis_state==='working';live.run(on?c.id:null,'live');if(on)live.set(c.analysis_progress);
    pb.hidden=!on;pb.set(c.analysis_progress);run.disabled=on||isActive(c);stop.hidden=!on;live.box.hidden=!on&&c.analysis_state==='failed';
    msg.textContent=on?'Reading the clip frame by frame. The editor opens when it is done.':c.analysis_state==='failed'?'':'The frame editor needs the face analysis first.';
    const m=PIPE&&PIPE.models;mb.hidden=!(m&&m.state==='working');if(m){mb.set(m.progress);models.textContent=m.state==='working'?'Models: '+m.message:''}
    const vert=c.analysis_state==='failed'&&/vertical/i.test(c.analysis_error);vertical.hidden=!vert;err.textContent=c.analysis_state==='failed'&&!vert?c.analysis_error:'';
    post.classList.toggle('on',c.verdict==='post');scrap.classList.toggle('on',c.verdict==='scrap');post.textContent=c.verdict==='post'?'Posted':'Post'}}}
function frameEditor(c){
  const root=el('div',{className:'fe'},loader('Loading the analysis...'));let alive=true,vid=null,upd=()=>{},keyH=null;
  const inst={el:root,destroy(){alive=false;vid&&vid.pause();keyH&&document.removeEventListener('keydown',keyH)},pause(){vid&&vid.pause()},update(c){upd(c)}};
  Promise.all([api('/api/reframe/data?id='+c.id),api('/api/clip/cues?id='+c.id).catch(()=>({cues:[]}))]).then(([d,q])=>{if(alive)build(d,q.cues||[])})
    .catch(e=>{if(alive)root.replaceChildren(el('p',{className:'bad',textContent:e.message}),el('button',{textContent:'Analyse again',onclick:()=>analyseClip(c.id)}))});
  function build(d,cues){
    const {ts,samples,speakers,guessed=[],cam:camera,cuts,width:W,height:H,duration:dur}=d,[cw,ch]=d.win,ax=d.axis,n=ts.length,len=ax===0?W:H,win=ax===0?cw:ch;
    if(INSP.id!==c.id){INSP.id=null;updateInspector()}
    const cs=INSP.id===c.id&&INSP.cs?INSP.cs:{...DEFAULT_STYLE,...(c.style||{})};
    let keys=(c.manual||[]).map(k=>[+k[0],+k[1]]).sort((a,b)=>a[0]-b[0]),drag=null,dirty=false;
    vid=el('video',{playsInline:true,preload:'auto',src:'/clip?name='+encodeURIComponent(d.output)});
    const fx=soundFx(vid),ov=el('canvas'),wrapV=el('div',{className:'vwrap'+(ax?' vert':'')},vid,ov);
    wrapV.style.aspectRatio=W+'/'+H;wrapV.style.width='min(100%,'+(60*W/H).toFixed(1)+'vh)';
    const pv=el('canvas',{width:360,height:640}),capt=el('div',{className:'fcap'}),pvwrap=el('div',{className:'pvwrap'},pv,capt);
    const strip=el('canvas',{className:'strip big',title:'Who talks when. Orange marks are frames you placed. Click to jump.'});
    const playB=el('button',{className:'main',title:'Play / pause (Space)'},icon('play',14)),time=el('span',{className:'mn'});
    const step=s=>el('button',{className:'ghost',textContent:(s>0?'+':'')+s+'s',onclick:()=>{vid.pause();vid.currentTime=Math.min(Math.max(0,vid.currentTime+s),dur)}});
    const setB=el('button',{textContent:'Pin frame here',title:'Keep the frame where it is now, from here to the next cut'}),delB=el('button',{textContent:'Remove frame here'}),clrB=el('button',{className:'ghost',textContent:'Clear all frames'});
    const saveB=el('button',{textContent:'Save'}),renderB=el('button',{className:'main',textContent:'Render'}),stopB=el('button',{className:'danger',textContent:'Stop',hidden:true}),status=el('span',{className:'small dim'}),rb=pbar('org');rb.hidden=true;
    const tB=copyBtn('Title',()=>(BYID[c.id]||{}).post_title),dB=copyBtn('Desc',()=>(BYID[c.id]||{}).post_desc),post=el('button',{className:'go',textContent:'Post',onclick:()=>verdict(c.id,'post')}),scrap=el('button',{className:'danger',textContent:'Scrap',onclick:()=>verdict(c.id,'scrap')});
    const result=el('div'),hint=el('div',{className:'hint'});
    const idx=t=>{let lo=0,hi=n-1;while(lo<hi){const m=(lo+hi+1)>>1;if(ts[m]<=t)lo=m;else hi=m-1}return lo};
    const camAt=t=>{const i=idx(t);if(i>=n-1)return camera[n-1];const cut=cuts.find(x=>x>ts[i]);if(cut!==undefined&&cut<=ts[i+1])return t<cut-1e-3?camera[i]:camera[i+1];
      return camera[i]+(camera[i+1]-camera[i])*Math.min(Math.max((t-ts[i])/(ts[i+1]-ts[i]),0),1)};
    // a frame you place holds from its time to the next one or the next hard cut (same rule as the render)
    const keyAt=t=>{let i=-1;for(let k=0;k<keys.length;k++)if(keys[k][0]<=t+1e-6)i=k;if(i<0)return -1;const cut=cuts.find(x=>x>keys[i][0]);return cut!==undefined&&cut<=t?-1:i};
    const clamp=p=>Math.min(Math.max(p,0),len-win);
    const posAt=t=>{if(drag)return drag.p;const i=keyAt(t);return clamp(i>=0?keys[i][1]:camAt(t))};
    const markDirty=()=>{dirty=true;saveB.classList.add('main');status.textContent='Not saved';clearTimeout(markDirty.t);markDirty.t=setTimeout(save,1500)};
    const setKey=(t,p)=>{keys=keys.filter(k=>Math.abs(k[0]-t)>0.04);keys.push([Math.round(t*1000)/1000,Math.round(p)]);keys.sort((a,b)=>a[0]-b[0]);markDirty()};
    async function save(force){clearTimeout(markDirty.t);if(!dirty&&force!==true)return true;try{await api('/api/clip/frame',{id:c.id,manual:keys,style:cs});dirty=false;saveB.classList.remove('main');status.textContent='Saved';return true}catch(e){status.textContent=e.message;return false}}
    ov.onpointerdown=e=>{if(e.button!==0)return;e.preventDefault();ov.setPointerCapture(e.pointerId);vid.pause();const r=ov.getBoundingClientRect(),sc=(ax===0?r.width/W:r.height/H),start=ax===0?e.clientX:e.clientY;
      drag={p:posAt(vid.currentTime),p0:posAt(vid.currentTime)};
      ov.onpointermove=ev=>{drag.p=clamp(drag.p0+((ax===0?ev.clientX:ev.clientY)-start)/sc)};
      ov.onpointerup=ov.onpointercancel=()=>{ov.onpointermove=null;if(drag&&Math.abs(drag.p-drag.p0)>=1)setKey(vid.currentTime,drag.p);drag=null}};
    capt.onpointerdown=e=>{e.preventDefault();capt.setPointerCapture(e.pointerId);
      capt.onpointermove=ev=>{const r=pvwrap.getBoundingClientRect();cs.pos=Math.round(Math.min(92,Math.max(40,(ev.clientY-r.top)/r.height*100)));syncInspectorStyle()};
      capt.onpointerup=capt.onpointercancel=()=>{capt.onpointermove=null;markDirty()}};
    strip.onclick=e=>{vid.currentTime=e.offsetX/strip.clientWidth*dur};
    playB.onclick=()=>{if(vid.paused){if(vid.currentTime>=dur-0.05)vid.currentTime=0;vid.play().catch(()=>{})}else vid.pause()};
    vid.onplay=vid.onpause=()=>playB.replaceChildren(icon(vid.paused?'play':'pause',14));
    setB.onclick=()=>setKey(vid.currentTime,posAt(vid.currentTime));
    delB.onclick=()=>{const i=keyAt(vid.currentTime);if(i<0)return toast('No frame placed by hand at this point.');keys.splice(i,1);markDirty()};
    clrB.onclick=()=>{if(!keys.length)return;if(confirm('Remove all '+keys.length+' hand-placed frames? The automatic speaker framing comes back.')){keys=[];markDirty()}};
    saveB.onclick=()=>save(true);
    renderB.onclick=async()=>{renderB.disabled=true;if(await save(true)){try{await api('/api/reframe/render',{id:c.id});refresh()}catch(e){status.textContent=e.message}}renderB.disabled=false};
    stopB.onclick=()=>stopClip(c.id);
    keyH=e=>{if(VIEW!=='editor'||document.querySelector('.modal')||/INPUT|TEXTAREA|SELECT/.test(e.target.tagName))return;
      if(e.key===' '){e.preventDefault();playB.click()}else if(e.key==='ArrowLeft'||e.key==='ArrowRight'){e.preventDefault();vid.pause();vid.currentTime=Math.min(Math.max(0,vid.currentTime+(e.key==='ArrowLeft'?-1:1)*(e.shiftKey?1:0.1)),dur)}};
    document.addEventListener('keydown',keyH);
    hint.textContent='Drag inside the picture to slide the yellow 9:16 frame; it stays where you drop it until the next cut (or your next frame). Drag the caption on the right up or down. Space plays, arrows step.';
    root.replaceChildren(
      el('div',{className:'fe-top'},el('h2',{textContent:c.title}),status,saveB,renderB,stopB),rb,
      el('div',{className:'fe-grid'},
        el('div',{},wrapV,strip,el('div',{className:'bar'},playB,time,step(-1),step(-0.1),step(0.1),step(1),el('span',{style:'flex:1'}),setB,delB,clrB),hint,
          ...d.warnings.map(w=>el('div',{className:'small warn',textContent:w}))),
        el('div',{},el('div',{className:'flabel',style:'text-align:center;margin-bottom:4px',textContent:'Short preview'}),pvwrap,el('div',{className:'bar',style:'justify-content:center'},tB,dB,post,scrap))),
      result);
    const draw=()=>{if(!alive)return;requestAnimationFrame(draw);if(!root.isConnected)return;
      const t=vid.currentTime,i=idx(t),p=posAt(t);
      if(ov.width!==ov.clientWidth||ov.height!==ov.clientHeight){ov.width=ov.clientWidth;ov.height=ov.clientHeight}
      const g=ov.getContext('2d'),sc=ov.width/W;g.clearRect(0,0,ov.width,ov.height);g.fillStyle='rgba(0,0,0,.66)';
      if(ax===0){g.fillRect(0,0,p*sc,ov.height);g.fillRect((p+cw)*sc,0,ov.width,ov.height)}else{g.fillRect(0,0,ov.width,p*sc);g.fillRect(0,(p+ch)*sc,ov.width,ov.height)}
      const hand=drag||keyAt(t)>=0;g.strokeStyle=hand?'#e9a23b':YELLOW;g.lineWidth=3;if(ax===0)g.strokeRect(p*sc,1.5,cw*sc,ov.height-3);else g.strokeRect(1.5,p*sc,ov.width-3,ch*sc);
      g.font='700 12px ui-monospace,monospace';g.fillStyle=hand?'#e9a23b':YELLOW;g.fillText(hand?'9:16 PLACED BY HAND':'9:16 FOLLOWS THE SPEAKER',(ax===0?p*sc:0)+8,(ax===0?0:p*sc)+18);
      for(const f of samples[i])if(f.id!==speakers[i])drawFace(g,f,sc,false);
      for(const f of samples[i])if(f.id===speakers[i])drawFace(g,f,sc,guessed[i]?'guess':true);
      if(vid.readyState>=2){const pg=pv.getContext('2d');pg.save();if(cs.flip){pg.translate(pv.width,0);pg.scale(-1,1)}pg.drawImage(vid,ax?0:p,ax?p:0,cw,ch,0,0,pv.width,pv.height);pg.restore()}
      previewSharp(cs.sharp);const sf=sharpCss(cs.sharp);if(pv.style.filter!==sf)pv.style.filter=sf;fx.update(cs);
      const cue=cues.find(([a,b])=>a<=t&&t<b),text=cue?cue[2]:'Captions sit here';if(capt.textContent!==text)capt.textContent=text;capt.classList.toggle('sample',!cue);
      const PW=pvwrap.clientWidth,PH=pvwrap.clientHeight;capt.style.bottom=(PH*(100-cs.pos)/100)+'px';capt.style.fontSize=(PW*cs.size/1080)+'px';
      paintStrip(strip,d,t,keys);time.textContent=fmtT(t)+' / '+fmtT(dur)};
    draw();
    let shown='';
    upd=c=>{const on=c.reframe_state==='working';rb.hidden=!on;rb.set(c.reframe_progress);renderB.disabled=on;stopB.hidden=!on;renderB.textContent=c.reframe?'Render again':'Render';
      if(on)status.textContent='Rendering '+c.reframe_progress+'%';else if(c.reframe_state==='failed')status.textContent=c.reframe_error;
      post.classList.toggle('on',c.verdict==='post');scrap.classList.toggle('on',c.verdict==='scrap');post.textContent=c.verdict==='post'?'Posted':'Post';post.disabled=scrap.disabled=!(c.reframe||c.output);
      if(c.reframe&&c.reframe!==shown&&!on){shown=c.reframe;const u='/clip?name='+encodeURIComponent(c.reframe);
        result.replaceChildren(el('h3',{textContent:'Rendered short'}),el('div',{className:'bar'},el('video',{src:u,controls:true,preload:'metadata',className:'res'})),el('a',{href:u+'&download=1',textContent:'Download the rendered short'}),
          ...(c.caption_note?[el('div',{className:'small warn',textContent:c.caption_note})]:[]))}};
    upd(BYID[c.id]||c)}
  return inst}

// ---------------------------------------------------------------- posted page
function postedView(){const head=el('div'),list=el('div',{className:'plist'}),root=el('div',{className:'page'},head,list);let key='';
  const row=p=>{const url='/clip?name='+encodeURIComponent(p.file)+'&dir=post',name=(p.title.replace(/[\\/:*?"<>|]/g,'').trim()||'short')+'.mp4',ready=el('span',{className:'small ok'});
    const unpost=el('button',{className:'ghost',textContent:'Unpost',onclick:async()=>{try{await api('/api/clip/verdict',{id:p.id,verdict:''});update(true)}catch(e){toast(e.message)}}});
    const r=el('div',{className:'prow',title:'Drag me onto YouTube Studio or your desktop'},el('span',{className:'grip'},icon('grip',18)),el('video',{src:url+'#t=0.5',preload:'metadata',muted:true}),
      el('div',{className:'pi'},el('div',{className:'pt',textContent:p.title}),el('div',{className:'small dim',textContent:[p.label,p.length+'s',fmtBytes(p.size)].join(' · ')}),ready),
      copyBtn('Title',()=>p.post_title),copyBtn('Desc',()=>p.post_desc),el('a',{href:url+'&download=1',textContent:'Download'}),unpost);
    draggableVideo(r,url,name,ready);return r};
  async function update(force){try{const d=await api('/api/posted');const k=JSON.stringify(d.posted.map(p=>[p.id,p.file,p.size]));if(k===key&&!force)return;key=k;
    head.replaceChildren(el('h2',{textContent:'Ready to post'}),el('p',{className:'dim',textContent:d.posted.length+' short'+(d.posted.length===1?'':'s')+' in '+d.folder+'. Drag a row onto YouTube Studio\'s upload box (hover it first until it says Ready to drag), or onto your desktop.'}));
    list.replaceChildren(...(d.posted.length?d.posted.map(row):[el('div',{className:'empty',textContent:'Nothing posted yet. Mark a clip Post (green) and it shows up here.'})]))}catch(e){head.textContent=e.message}}
  return {el:root,update:()=>{},show:()=>update(true)}}

// ---------------------------------------------------------------- library page
function librarySide(){let tab=store.get('libtab','shows');
  const tm=el('button'),tsb=el('button'),q=el('input',{type:'search',placeholder:'Search',style:'flex:1;min-width:0'}),g=el('select'),list=el('div',{className:'lgrid'});
  const root=el('div',{},el('div',{className:'sh'},el('div',{className:'seg'},tsb,tm),el('button',{className:'ghost',textContent:'Rescan',onclick:rescan})),el('div',{className:'sfil'},q,g),el('div',{className:'sbody'},list));
  tm.onclick=()=>{tab='movies';store.set('libtab',tab);draw()};tsb.onclick=()=>{tab='shows';store.set('libtab',tab);draw()};q.oninput=g.onchange=()=>draw();
  async function rescan(e){const b=e.currentTarget;b.disabled=true;b.classList.add('busy');try{await api('/api/rescan',{});await loadLibrary()}catch(x){toast(x.message)}b.disabled=false;b.classList.remove('busy')}
  let gk='';
  const draw=()=>{tm.textContent='Movies '+lib.movies.length;tsb.textContent='Shows '+lib.shows.length;tm.classList.toggle('on',tab==='movies');tsb.classList.toggle('on',tab==='shows');
    const all=[...new Set([...lib.movies,...lib.shows].flatMap(x=>x.genres))].sort(),k=all.join();if(k!==gk){gk=k;const v=g.value;g.replaceChildren(el('option',{value:'',textContent:'All genres'}),...all.map(x=>el('option',{value:x,textContent:x})));g.value=v}g.hidden=!all.length;
    const s=q.value.toLowerCase(),gv=g.value;
    const items=lib[tab].filter(x=>(x.title+' '+x.year).toLowerCase().includes(s)&&(!gv||x.genres.includes(gv)));
    list.replaceChildren(...(items.length?items.map(x=>{const sub=x.seasons?x.seasons.reduce((n,se)=>n+se.episodes.length,0)+' episodes':x.year;
      const r=el('div',{className:'row ltrow'},x.poster?el('img',{src:'/poster?id='+x.id,loading:'lazy',alt:''}):el('div',{className:'ph0'}),el('div',{className:'rc'},el('div',{className:'rt',textContent:x.title}),el('div',{className:'rm',textContent:sub||''})));
      r.onclick=()=>{for(const o of list.children)o.classList.remove('sel');r.classList.add('sel');x.seasons?libShow(x):libSubs({id:x.id,title:x.title+(x.year?' ('+x.year+')':''),plot:x.plot})};return r}):
      [el('div',{className:'empty',textContent:folders.length?'Nothing found. Press Rescan, or check Folders.':'No folders yet. Open Folders.'})]))};
  return {el:root,draw}}
const LIBPAGE=el('div',{className:'page'},el('div',{className:'empty big'},el('h2',{textContent:'Library'}),el('p',{textContent:'Pick a show or a movie on the left to read its subtitles, cut clips by hand, or run a per-episode batch.'})));
function libShow(s){LIBPAGE.replaceChildren(el('h2',{textContent:s.title}),el('p',{className:'dim',textContent:s.plot}),...s.seasons.map(se=>{
  const d=el('details',{open:s.seasons.length===1},el('summary',{textContent:(se.season?'Season '+se.season:'Specials')+' · '+se.episodes.length+' episodes'}));
  for(const e of se.episodes){const code='S'+String(se.season).padStart(2,'0')+'E'+String(e.number).padStart(2,'0');
    const r=el('div',{className:'row'},el('div',{className:'rc'},el('div',{className:'rt',textContent:code+'  '+(e.title||e.file)})));
    r.onclick=()=>libSubs({id:e.id,title:s.title+' '+code+(e.title?' · '+e.title:''),back:s});d.append(r)}
  return d}));$('#center').scrollTop=0}
let libSeq=0;
async function libSubs(v){const mine=++libSeq;
  const pick=el('select'),mode=el('select',{},el('option',{value:'timed',textContent:'With timestamps'}),el('option',{value:'text',textContent:'Dialogue only'}),el('option',{value:'raw',textContent:'Original file'}));
  const copy=el('button',{className:'main',textContent:'Copy all',disabled:true}),save=el('button',{textContent:'Download',disabled:true}),out=el('pre');out.append(loader('Looking for subtitles...'));
  const asrB=el('button',{textContent:'Transcribe with Whisper',hidden:true,title:'Makes subtitles from the sound (needs faster-whisper). Runs in the background when nothing is encoding.'});
  asrB.onclick=async()=>{asrB.disabled=true;try{const a=await api('/api/asr/add',{id:v.id});toast('Queued for transcription ('+a.waiting+' waiting). Watch the Find subtitles node.')}catch(e){toast(e.message)}asrB.disabled=false};
  const box=el('textarea',{placeholder:'One per line:\n00:01:02            (cuts until the next subtitle line)\n00:01:02 - 00:01:15 (exact range)\nOr click subtitle lines below.'});
  const how=el('select',{},el('option',{value:'next',textContent:'Each stamp to the next subtitle line'}),el('option',{value:'between',textContent:'From my stamp to my next stamp'}));
  const join=el('input',{type:'checkbox',checked:true}),cut=el('button',{className:'main',textContent:'Cut video'}),result=el('div');
  LIBPAGE.replaceChildren(...(v.back?[el('button',{className:'ghost',textContent:'Back to '+v.back.title,onclick:()=>libShow(v.back)})]:[]),el('h2',{textContent:v.title}),el('p',{className:'dim',textContent:v.plot||''}),
    batchPanel(v,pick,()=>mine===libSeq),el('h3',{textContent:'Make a clip'}),box,el('div',{className:'bar'},how,el('label',{},join,' Join into one video'),cut,el('button',{className:'ghost',textContent:'Clear',onclick:()=>{box.value='';show()}})),result,
    el('h3',{textContent:'Subtitles'}),el('div',{className:'bar'},pick,mode,copy,save,asrB),out);
  $('#center').scrollTop=0;
  let data=null,req=0;
  cut.onclick=async()=>{cut.disabled=true;cut.classList.add('busy');result.replaceChildren(loader('Starting...'));
    try{let j=await api('/api/cut',{id:v.id,track:pick.value,stamps:box.value,mode:how.value,join:join.checked});
      const jstop=el('button',{className:'danger',textContent:'Stop'}),jid=j.id;jstop.onclick=()=>{jstop.disabled=true;api('/api/job/cancel',{job:jid}).catch(()=>{})};
      while(j.status!=='done'&&j.status!=='failed'){if(mine!==libSeq)return;result.replaceChildren(el('div',{className:'bar'},el('span',{textContent:j.status+'  ('+j.segments.join(', ')+')'}),jstop));await sleep(1000);j=await api('/api/job?job='+j.id)}
      const nodes=j.files.flatMap(f=>{const u='/clip?name='+encodeURIComponent(f);return [el('video',{src:u,controls:true,preload:'metadata',className:'res'}),el('p',{},el('a',{href:u+'&download=1',textContent:'Download '+f}))]});
      nodes.unshift(el('p',{className:j.error?'bad':'dim',textContent:j.error||('Cut: '+j.segments.join(', '))}));result.replaceChildren(...nodes)}
    catch(e){result.replaceChildren(el('p',{className:'bad',textContent:e.message}))}
    cut.disabled=false;cut.classList.remove('busy')};
  const show=()=>{if(!data)return;if(mode.value!=='timed'||!data.timed){out.textContent=data[mode.value]||'(empty)';return}
    const picked=new Set(box.value.split('\n'));
    out.replaceChildren(...data.timed.split('\n').map(t=>{const st=t.slice(1,9),d=el('div',{className:'line'+(picked.has(st)?' sel':''),textContent:t});
      d.onclick=()=>{if(String(getSelection()))return;const rows=box.value.split('\n').filter(x=>x.trim()),i=rows.indexOf(st);
        if(i<0)rows.push(st);else rows.splice(i,1);rows.sort();box.value=rows.join('\n');d.classList.toggle('sel',i<0)};return d}))};
  const fetchTrack=async()=>{const n=++req;data=null;copy.disabled=save.disabled=true;out.replaceChildren(loader('Loading subtitles (embedded tracks can take a minute)...'));
    try{const d=await api('/api/subtitle?id='+v.id+'&track='+encodeURIComponent(pick.value));if(n!==req)return;data=d;copy.disabled=save.disabled=false;show()}
    catch(e){if(n===req)out.textContent=e.message}};
  pick.onchange=fetchTrack;mode.onchange=show;
  copy.onclick=async()=>{const ok=await copyText(data[mode.value]);copy.textContent=ok?'Copied':'Copy failed';setTimeout(()=>copy.textContent='Copy all',1800)};
  save.onclick=()=>{const a=el('a',{href:URL.createObjectURL(new Blob([data[mode.value]],{type:'text/plain'})),download:v.title.replace(/[\\/:*?"<>|]/g,'')+(mode.value==='raw'?'.original.txt':'.txt')});a.click()};
  try{const d=await api('/api/tracks?id='+v.id);if(mine!==libSeq)return;const usable=d.tracks.filter(t=>t.text);
    asrB.hidden=usable.length>0;
    if(!d.tracks.length){pick.hidden=true;out.textContent='No subtitles found for this video.'+(d.ffprobe?'':' ffmpeg is missing, so embedded tracks cannot be read.');return}
    pick.replaceChildren(...d.tracks.map(t=>el('option',{value:t.key,textContent:t.label})));
    if(d.best)pick.value=d.best;fetchTrack()}
  catch(e){out.textContent=e.message}}
function versions(full,status,target){
  const vid=el('video',{controls:true,preload:'metadata'}),dl=el('a'),bF=el('button',{textContent:'Full size'}),bB=el('button'),note=el('div',{className:'small bad'});
  const box=el('div',{},el('div',{className:'bar'},bF,bB),vid,dl,note);let st={...(status||{})},showing=full;
  const paint=()=>{bF.className=showing===full?'on':'';
    if(st.blur){bB.textContent='Blurred bg';bB.disabled=false;bB.className=showing===st.blur?'on':''}
    else if(st.blur_state==='working'){bB.textContent='Blurring '+(st.blur_progress||0)+'%';bB.disabled=true;bB.className='busy'}
    else{bB.textContent='Make blurred bg';bB.disabled=false;bB.className=''}
    note.textContent=st.blur_state==='failed'?'Blur failed: '+st.blur_error:''};
  const show=f=>{showing=f;const u='/clip?name='+encodeURIComponent(f);vid.src=u;dl.href=u+'&download=1';dl.textContent='Download '+(f===full?'full size':'blurred bg');paint()};
  let following=false;
  const follow=async()=>{if(following)return;following=true;while(st.blur_state==='working'){await sleep(1200);if(!box.isConnected)break;
      try{st={...st,...await api('/api/blur?'+new URLSearchParams(target))}}catch(e){st={...st,blur_state:'failed',blur_error:e.message}}paint()}
    following=false;if(st.blur&&box.isConnected)show(st.blur)};
  bF.onclick=()=>show(full);
  bB.onclick=async()=>{if(st.blur)return show(st.blur);bB.disabled=true;bB.textContent='Starting...';
    try{st={...st,...await api('/api/blur',target)};paint();follow()}catch(e){st={...st,blur_state:'failed',blur_error:e.message};paint()}};
  show(full);if(st.blur_state==='working')follow();return box}
function batchPanel(v,pick,alive){
  const box=el('textarea',{value:store.get('draft.ep.'+v.id,''),spellcheck:false,placeholder:'Paste JSON:\n{"shorts":[{"title":"My short","timestamps":["00:01:02","00:01:05"]}]}'});
  const go=el('button',{className:'main',textContent:'Clip all'}),msg=el('p',{className:'dim small'}),bar=pbar(),grid=el('div',{className:'shorts'});bar.hidden=true;
  box.oninput=()=>store.set('draft.ep.'+v.id,box.value);
  const follow=async b=>{go.disabled=true;bar.hidden=false;
    const cards=b.shorts.map(s=>{const state=el('p',{className:'dim small'}),p=el('progress',{max:100}),media=el('div');return {state,p,media,shown:false,node:el('div',{className:'short'},el('h4',{textContent:s.title}),p,state,media)}});
    grid.replaceChildren(...cards.map(c=>c.node));
    while(alive()){bar.set(b.progress);msg.textContent=(b.done?'Finished: ':'Working: ')+b.shorts.filter(s=>s.status==='done').length+' of '+b.shorts.length+' videos ready · '+b.progress+'%';
      b.shorts.forEach((s,i)=>{const c=cards[i];c.p.value=s.progress;c.p.hidden=['done','failed','cancelled'].includes(s.status);c.state.textContent=s.error||(s.status==='done'?s.length+' seconds':s.status);
        if(s.file&&!c.shown){c.shown=true;c.media.append(versions(s.file,s,{batch:v.id,index:i}))}});
      if(b.done)break;await sleep(1000);
      try{b=(await api('/api/batch?id='+v.id)).batch}catch(e){msg.textContent=e.message;break}
      if(!b){msg.textContent='Batch lost (was the service restarted?)';break}}
    go.disabled=false};
  go.onclick=async()=>{go.disabled=true;msg.textContent='Reading subtitles and checking the JSON...';
    try{follow(await api('/api/batch',{id:v.id,track:pick.value,json:box.value}))}catch(e){msg.textContent=e.message;go.disabled=false}};
  api('/api/batch?id='+v.id).then(d=>{if(d.batch&&alive()&&!go.disabled)follow(d.batch)}).catch(()=>{});
  return el('details',{},el('summary',{textContent:'Per-episode batch (JSON)'}),box,el('div',{className:'bar'},go),bar,msg,grid)}

// ---------------------------------------------------------------- folders page
function foldersView(){const root=el('div',{className:'page'});
  async function show(){let chosen=folders.map(f=>({...f})),cur='/';
    const sel=el('div'),found=el('div'),path=el('input',{value:'/',style:'flex:1;min-width:180px'}),dirs=el('div'),msg=el('p',{className:'dim'});
    const type=el('select',{},...[['auto','Auto detect'],['movies','Movies'],['shows','Shows']].map(([v,t])=>el('option',{value:v,textContent:t})));
    const draw=()=>sel.replaceChildren(...(chosen.length?chosen.map((f,i)=>el('div',{className:'mrow'},el('span',{textContent:f.path+'  ['+f.type+']'}),el('button',{className:'ghost',textContent:'Remove',onclick:()=>{chosen.splice(i,1);draw()}}))):[el('p',{className:'dim',textContent:'No folders selected yet.'})]));
    const add=(p,t)=>{if(!chosen.some(f=>f.path===p))chosen.push({path:p,type:t});draw()};
    const browse=async p=>{try{const d=await api('/api/browse?path='+encodeURIComponent(p));cur=d.path;path.value=cur;msg.textContent=d.videos+' video files directly in this folder';
      dirs.replaceChildren(el('div',{className:'row',onclick:()=>browse(d.parent)},el('span',{className:'dim',textContent:'..  up one folder'})),...d.dirs.map(n=>el('div',{className:'row',onclick:()=>browse(cur.replace(/\/$/,'')+'/'+n)},icon('folder',15),el('span',{textContent:n}))))}
      catch(e){msg.textContent=e.message}};
    path.onkeydown=e=>{if(e.key==='Enter')browse(path.value)};
    const saveBtn=el('button',{className:'main',textContent:'Save and scan',onclick:async()=>{if(!chosen.length){msg.textContent='Add at least one folder first.';return}
      saveBtn.disabled=true;saveBtn.classList.add('busy');saveBtn.textContent='Scanning...';try{await api('/api/config',{folders:chosen});await loadLibrary();setView('library')}catch(e){msg.textContent=e.message}
      saveBtn.disabled=false;saveBtn.classList.remove('busy');saveBtn.textContent='Save and scan'}});
    root.replaceChildren(el('h2',{textContent:'Where is your Jellyfin media?'}),sel,el('div',{className:'bar'},saveBtn),found,el('h3',{textContent:'Browse the server'}),
      el('div',{className:'bar'},path,el('button',{textContent:'Open',onclick:()=>browse(path.value)}),type,el('button',{className:'main',textContent:'Add this folder',onclick:()=>add(cur,type.value)})),msg,dirs);
    draw();browse('/');
    try{const d=await api('/api/detect');if(d.libraries.length)found.replaceChildren(el('h3',{textContent:'Found in Jellyfin (click to add)'}),...d.libraries.map(l=>el('div',{className:'row',onclick:()=>add(l.path,l.type)},el('span',{textContent:l.name+'  '+l.path}))))}catch(e){}}
  return {el:root,show,update:()=>{}}}

// ---------------------------------------------------------------- trim editor (modal)
function editClip(c,done,opts){opts=opts||{};if(!c)return;
  const segs=c.segments.map(s=>[...s]),orig=c.segments.map(s=>[...s]),n=segs.length,PADL=10;
  const wins=segs.map(()=>({ready:false,loaded:false,req:0,start:0,end:0,cues:[],t:0,video:null}));
  let T=0,k=0,sel=0,playing=false,zoom=1,pps=10,view='full';
  const cs={...DEFAULT_STYLE,...(c.style||{})};
  const wrap=el('div',{className:'modal'}),sheet=el('div',{className:'sheet'});wrap.append(sheet);document.body.append(wrap);
  const frame=el('div',{className:'frame'}),bg=el('canvas',{width:216,height:384}),capt=el('div',{className:'capt'}),ctx=bg.getContext('2d');
  frame.append(bg);wins.forEach(w=>{w.video=el('video',{playsInline:true,preload:'auto'});frame.append(w.video)});frame.append(capt);
  const play=el('button',{className:'main',textContent:'Play',title:'Play / pause (Space)'}),tc=el('span',{className:'tc'}),dur=el('span',{className:'dim'}),status=el('p',{className:'dim small'});
  const selName=el('b'),inT=el('span',{className:'tval'}),outT=el('span',{className:'tval'}),partLen=el('span',{className:'dim'});
  const tl=el('div',{className:'tl'}),inner=el('div',{className:'tl-in'}),ruler=el('div',{className:'tl-ruler'}),ccLayer=el('div'),ph=el('div',{className:'ph'});
  inner.append(ruler,ccLayer,ph);tl.append(inner);
  const fmt=t=>{t=Math.max(0,t);const h=Math.floor(t/3600),m=Math.floor(t/60)%60,s=t%60;return String(h).padStart(2,'0')+':'+String(m).padStart(2,'0')+':'+s.toFixed(2).padStart(5,'0')};
  const short=t=>Math.floor(t/60)+':'+String(Math.floor(t%60)).padStart(2,'0')+(t%1?'.5':'');
  const total=()=>segs.reduce((x,[a,b])=>x+b-a,0);
  const offs=()=>{let o=0;return segs.map(([a,b])=>{const r=o;o+=b-a;return r})};
  const locate=t=>{const O=offs();for(let i=0;i<n;i++){const d=segs[i][1]-segs[i][0];if(t<O[i]+d||i===n-1)return [i,segs[i][0]+Math.min(Math.max(t-O[i],0),d)]}};
  const xToT=e=>(e.clientX-inner.getBoundingClientRect().left-PADL)/pps;
  const activate=i=>{wins.forEach((w,j)=>{w.video.classList.toggle('on',j===i);if(j!==i)w.video.pause()});k=i};
  const showFrame=()=>{const [i,s]=locate(T);activate(i);const w=wins[i];if(w.ready){const t=Math.max(0,s-w.start);if(Math.abs(w.video.currentTime-t)>0.04)w.video.currentTime=t}};
  const pause=()=>{playing=false;wins.forEach(w=>w.video.pause());play.textContent='Play'};
  const startPlay=()=>{const [i,s]=locate(T);activate(i);const w=wins[i];
    if(!w.ready){pause();status.textContent='Part '+(i+1)+' is still loading...';return}
    w.video.currentTime=Math.max(0,s-w.start);w.video.play().catch(()=>{});playing=true;play.textContent='Pause'};
  const setT=t=>{T=Math.min(Math.max(0,t),total());if(playing)startPlay();else showFrame()};
  const select_=i=>{sel=i;draw()};
  const loadWin=async i=>{const w=wins[i],id=++w.req,[a,b]=segs[i];status.textContent='Loading preview for part '+(i+1)+'...';
    try{const d=await api('/api/clip/preview?id='+c.id+'&a='+a+'&b='+b);if(id!==w.req||!wrap.isConnected)return;
      w.ready=false;
      await new Promise((ok,fail)=>{w.video.onloadeddata=ok;w.video.onerror=()=>fail(new Error('The preview video did not load.'));w.video.src='/clip?name='+encodeURIComponent(d.name)});
      if(id!==w.req)return;
      w.start=d.start;w.end=isFinite(w.video.duration)?Math.min(d.end,d.start+w.video.duration):d.end;w.cues=d.cues;w.ready=w.loaded=true;
      status.textContent='';draw();if(k===i&&!playing)showFrame();needWindow(i)}
    catch(e){if(id===w.req)status.textContent=e.message}};
  const needWindow=i=>{const w=wins[i];if(!w.loaded)return;if(segs[i][0]<w.start||segs[i][1]>w.end){clearTimeout(w.t);w.t=setTimeout(()=>loadWin(i),600)}};
  const setEdge=(i,side,v)=>{const s=segs[i];v=Math.round(v*100)/100;
    if(side===0)s[0]=Math.min(Math.max(0,v),Math.round((s[1]-0.3)*100)/100);else s[1]=Math.max(v,Math.round((s[0]+0.3)*100)/100);
    const O=offs();T=side===0?O[i]:O[i]+s[1]-s[0]-0.02;sel=i;showFrame();draw();needWindow(i)};
  const edge=(i,side)=>e=>{e.preventDefault();e.stopPropagation();pause();select_(i);const h=e.currentTarget;h.setPointerCapture(e.pointerId);
    const x0=e.clientX,v0=segs[i][side];h.onpointermove=ev=>setEdge(i,side,v0+(ev.clientX-x0)/pps);h.onpointerup=h.onpointercancel=()=>h.onpointermove=null};
  const blocks=segs.map((s,i)=>{const l=el('div',{className:'eh l',title:'Drag to trim the start'}),r=el('div',{className:'eh r',title:'Drag to trim the end'}),label=el('span');
    const b=el('div',{className:'clipb'},l,label,r);inner.insertBefore(b,ccLayer);
    b.onpointerdown=e=>{if(e.target!==b&&e.target!==label)return;e.stopPropagation();select_(i);setT(xToT(e))};
    l.onpointerdown=edge(i,0);r.onpointerdown=edge(i,1);return {b,label}});
  inner.onpointerdown=e=>{inner.setPointerCapture(e.pointerId);setT(xToT(e));inner.onpointermove=ev=>setT(xToT(ev));inner.onpointerup=inner.onpointercancel=()=>inner.onpointermove=null};
  const draw=()=>{const tot=total(),O=offs();pps=Math.max(2,(tl.clientWidth-2*PADL)/Math.max(tot,1))*zoom;
    inner.style.width=(PADL*2+tot*pps)+'px';
    const stp=[0.5,1,2,5,10,15,30,60,120].find(x=>x*pps>=70)||300;
    ruler.replaceChildren(...Array.from({length:Math.floor(tot/stp)+1},(_,j)=>el('div',{className:'tick',style:'left:'+(PADL+j*stp*pps)+'px',textContent:short(j*stp)})));
    blocks.forEach(({b,label},i)=>{const [a,e]=segs[i];b.style.left=(PADL+O[i]*pps)+'px';b.style.width=Math.max(6,(e-a)*pps-1)+'px';
      b.classList.toggle('sel',i===sel);label.textContent=(i+1)+' · '+(e-a).toFixed(1)+'s'});
    ccLayer.replaceChildren(...segs.flatMap(([a,e],i)=>wins[i].cues.filter(([x,y])=>y>a&&x<e).map(([x,y,t])=>{const from=Math.max(x,a),to=Math.min(y,e);
      const d=el('div',{className:'ccb',textContent:t.replace(/\n/g,' '),title:t,style:'left:'+(PADL+(O[i]+from-a)*pps)+'px;width:'+Math.max(2,(to-from)*pps-1)+'px'});
      d.onpointerdown=ev=>{ev.stopPropagation();select_(i);setT(O[i]+from-a)};return d})));
    const [a,e]=segs[sel];selName.textContent='Part '+(sel+1)+' of '+n;inT.textContent=fmt(a);outT.textContent=fmt(e);partLen.textContent='Part length '+(e-a).toFixed(2)+'s';
    dur.textContent=' / '+fmt(tot)+(tot<65||tot>170?'  · target is 65 to 170s':'')};
  const tick=()=>{if(!wrap.isConnected)return;const w=wins[k];
    if(playing&&w.ready){const s=w.start+w.video.currentTime,[a,b]=segs[k];
      if(s>=b-0.01){if(k<n-1){T=offs()[k+1];startPlay()}else{T=total();pause()}}else T=offs()[k]+Math.max(0,s-a)}
    const x=PADL+T*pps;ph.style.left=x+'px';tc.textContent=fmt(T);
    if(playing&&(x>tl.scrollLeft+tl.clientWidth-30||x<tl.scrollLeft))tl.scrollLeft=x-60;
    const [i,s]=locate(T),cue=wins[i].cues.find(([x0,y0])=>x0<=s&&s<y0),text=cue?cue[2]:'';if(capt.textContent!==text)capt.textContent=text;
    const v=wins[k].video,FW=frame.clientWidth,FH=frame.clientHeight;
    if(view==='full')capt.style.bottom=(FH*(100-cs.pos)/100)+'px';
    if(v.videoWidth){const fgH=Math.min(FW*v.videoHeight/v.videoWidth,FH);if(view!=='full')capt.style.bottom=((FH-fgH)/2+FH*CAPTION_GAP/1920)+'px';
      if(view!=='full'&&v.readyState>=2){const sc=Math.max(216/v.videoWidth,384/v.videoHeight)*1.1;ctx.filter='blur(8px) brightness(0.85)';
        ctx.drawImage(v,(216-v.videoWidth*sc)/2,(384-v.videoHeight*sc)/2,v.videoWidth*sc,v.videoHeight*sc)}}
    capt.style.fontSize=(FW*cs.size/1080)+'px';frame.classList.toggle('flip',!!cs.flip);previewSharp(cs.sharp);
    for(const w of wins){const f=sharpCss(cs.sharp);if(w.video.style.filter!==f)w.video.style.filter=f;(w.fx=w.fx||soundFx(w.video)).update(cs)}
    requestAnimationFrame(tick)};
  const nudge=(name,side,span)=>el('div',{className:'bar'},el('b',{textContent:name,style:'width:34px'}),
    ...[-1,-0.1].map(d=>el('button',{textContent:d+'s',onclick:()=>{pause();setEdge(sel,side,segs[sel][side]+d)}})),span,
    ...[0.1,1].map(d=>el('button',{textContent:'+'+d+'s',onclick:()=>{pause();setEdge(sel,side,segs[sel][side]+d)}})));
  const trimToPlayhead=side=>{pause();const [i,s]=locate(T);setEdge(i,side,s)};
  const zoomIn=el('input',{type:'range',min:1,max:12,step:0.5,value:1});zoomIn.oninput=()=>{zoom=+zoomIn.value;draw()};
  const close=()=>{pause();wrap.remove();wins.forEach(w=>{clearTimeout(w.t);w.video.removeAttribute('src');w.video.load()});document.removeEventListener('keydown',keys);removeEventListener('resize',draw)};
  const keys=e=>{if(e.target.tagName==='INPUT'&&e.key.startsWith('Arrow'))return;const key=e.key.toLowerCase();
    if(key==='escape')close();else if(key===' '){e.preventDefault();play.click()}else if(key==='q')trimToPlayhead(0);else if(key==='w')trimToPlayhead(1);
    else if(key==='arrowleft'||key==='arrowright'){e.preventDefault();pause();setT(T+(key==='arrowleft'?-1:1)*(e.shiftKey?1:0.1))}
    else if(key==='home')setT(0);else if(key==='end')setT(total())};
  document.addEventListener('keydown',keys);addEventListener('resize',draw);
  play.onclick=()=>{if(playing)pause();else{if(T>=total()-0.05)T=0;startPlay()}};
  const styles=styleControls(cs),vB=el('button',{textContent:'Blurred bg preview'}),vF=el('button',{textContent:'Full size',className:'on'});
  const setV=m=>{view=m;frame.classList.toggle('full',m==='full');vB.className=m==='blur'?'on':'';vF.className=m==='full'?'on':''};
  vB.onclick=()=>setV('blur');vF.onclick=()=>setV('full');
  const save=el('button',{className:'main',textContent:opts.send?'Save and send back to Telegram':'Save and cut again'});
  save.onclick=async()=>{save.disabled=true;pause();try{await api('/api/clip/edit',{id:c.id,segments:segs,style:cs,send:!!opts.send});close();done&&done()}catch(e){status.textContent=e.message;save.disabled=false}};
  sheet.append(el('div',{className:'bar'},el('h2',{style:'margin:0;flex:1',textContent:'Trim · '+c.title}),el('button',{className:'ghost',textContent:'Close',onclick:close})),
    el('div',{className:'ed'},
      el('div',{},el('div',{className:'bar',style:'justify-content:center;margin-top:0'},vF,vB),frame,el('div',{className:'bar',style:'justify-content:center'},play,tc,dur)),
      el('div',{className:'tinsp'},selName,partLen,nudge('In',0,inT),nudge('Out',1,outT),
        el('div',{className:'bar'},el('button',{textContent:'Trim start to playhead (Q)',onclick:()=>trimToPlayhead(0)}),el('button',{textContent:'Trim end to playhead (W)',onclick:()=>trimToPlayhead(1)})),
        styles,
        el('div',{className:'bar'},el('button',{className:'ghost',textContent:'Reset this part',onclick:()=>{pause();segs[sel]=[...orig[sel]];T=offs()[sel];showFrame();draw();needWindow(sel)}})),
        el('p',{className:'dim small',textContent:'Drag a part edge on V1 to trim or extend it; the parts after it move up or down. Click the ruler or a caption to move the playhead. Space plays, arrows step 0.1s (Shift: 1s).'}))),
    el('div',{className:'tlwrap'},el('div',{className:'gut'},el('div',{style:'top:36px',textContent:'V1'}),el('div',{style:'top:99px',textContent:'C1'})),tl),
    el('div',{className:'bar'},el('span',{className:'dim',textContent:'Zoom'}),zoomIn,status),
    el('div',{className:'bar'},el('span',{style:'flex:1'}),el('button',{className:'ghost',textContent:'Cancel',onclick:close}),save));
  setV('full');draw();showFrame();tick();
  (async()=>{for(let i=0;i<n;i++)if(wrap.isConnected)await loadWin(i)})()}

// ---------------------------------------------------------------- views and polling
const SIDES={},PAGES={};
function setView(v){if(VIEW!==v&&PAGES[VIEW]&&PAGES[VIEW].hide)PAGES[VIEW].hide();VIEW=v;store.set('view',v);
  for(const b of rail.children)b.classList.toggle('on',b.dataset.v===v);
  if(v==='folders')SIDES.folders=SIDES.library||(SIDES.library=librarySide());
  if(!SIDES[v])SIDES[v]=v==='editor'?editorSide():v==='posted'?postedSide():v==='library'?librarySide():v==='animator'?animSide():clipsSide();
  if(!PAGES[v])PAGES[v]=v==='pipeline'?buildBoard():v==='animator'?buildAnimBoard():v==='editor'?editorView():v==='posted'?postedView():v==='library'?{el:LIBPAGE,update:()=>{}}:foldersView();
  document.querySelector('.body').classList.toggle('noinsp',!['pipeline','editor'].includes(v));$('#inspBtn').hidden=!['pipeline','editor'].includes(v);
  $('#side').replaceChildren(SIDES[v].el);const center=$('#center');center.classList.toggle('grid',v==='pipeline'||v==='animator');center.replaceChildren(PAGES[v].el);
  if(v==='editor')loadRedit();if(v==='animator')loadAnim();PAGES[v].show&&PAGES[v].show();refresh()}
function refresh(){drawTop();drawConsole();const s=SIDES[VIEW];s&&s.draw&&s.draw();const p=PAGES[VIEW];if(p&&(PIPE||VIEW==='animator'))p.update&&p.update();updateInspector()}
let PIPE_SEEN=false;
async function poll(){let fails=0;
  while(true){try{const [cl,p,g,an]=await Promise.all([api('/api/clips'),api('/api/pipeline?log='+LOGSEQ+'&note='+Math.max(NOTESEQ,0)),api('/api/groups'),
        VIEW==='animator'?api('/api/anim'):Promise.resolve(null)]);
      CLIPS=cl.clips;BYID=Object.fromEntries(CLIPS.map(c=>[c.id,c]));PIPE=p;GROUPS=g;if(an)ANIM=an;showNotes(p);
      const first=!PIPE_SEEN;PIPE_SEEN=true;
      for(const l of p.log){if(l[0]>LOGSEQ){LOGSEQ=l[0];LOGS.push(l);if(!first)unseen++}}if(LOGS.length>400)LOGS.splice(0,LOGS.length-400);
      fails=0;$('#conn').textContent='';refresh()}
    catch(e){fails++;$('#conn').textContent='Server not answering ('+e.message+')'}
    await sleep(document.hidden?5000:fails?3000:1200)}}
async function loadLibrary(){const d=await api('/api/library');lib=d.library;folders=d.folders;SIDES.library&&SIDES.library.draw()}
async function openEditLink(id){const {clips}=await api('/api/clips'),c=clips.find(x=>x.id===id);
  if(!c||c.state!=='done'){toast(c?'That clip is still being made. Reload in a moment.':'That clip is gone.');return}
  editClip(c,()=>toast('Re-rendering "'+c.title+'". It arrives in Telegram when it is done.'),{send:true})}
panels();bellState();
(async()=>{try{await loadLibrary()}catch(e){toast(e.message)}
  const m=/^#edit=([0-9a-f]+)$/.exec(location.hash);
  setView(!folders.length?'folders':store.get('view','pipeline'));poll();
  if(m)openEditLink(m[1])})();
</script></body></html>"""


# ---------------------------------------------------------------- server

class Handler(BaseHTTPRequestHandler):
    password = ""

    def log_message(self, *args):
        pass

    def send(self, code, body, ctype="application/json", headers=None):
        if not isinstance(body, bytes):
            body = (json.dumps(body) if ctype == "application/json" else body).encode("utf-8", "replace")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        for k, v in (headers or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def authorized(self):
        if not self.password:  # no password unless started with --password
            return True
        header = self.headers.get("Authorization", "")
        if header.startswith("Basic "):
            try:
                _, _, pw = base64.b64decode(header[6:]).decode("utf-8").partition(":")
                if hmac.compare_digest(pw.encode(), self.password.encode()):
                    return True
            except ValueError:
                pass
        self.send(401, {"error": "Password required"}, headers={"WWW-Authenticate": 'Basic realm="Clipper"'})
        return False

    def send_clip(self, q):
        name = q.get("name", "")
        path = (POST_DIR if q.get("dir") == "post" else CLIPS_DIR) / name
        if Path(name).name != name or not name.endswith(".mp4") or not path.is_file():
            return self.send(404, {"error": "Clip not found"})
        self.send_file(path, "video/mp4", bool(q.get("download")))

    def send_file(self, path, ctype, download):
        name = path.name
        size = path.stat().st_size
        start, end, code = 0, size - 1, 200
        m = re.match(r"bytes=(\d*)-(\d*)$", self.headers.get("Range", ""))
        if m and any(m.groups()):
            if m.group(1):
                start = int(m.group(1))
                end = min(int(m.group(2) or end), end)
            else:
                start = max(size - int(m.group(2)), 0)
            if start > end:
                return self.send(416, {"error": "Bad range"})
            code = 206
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Accept-Ranges", "bytes")
        self.send_header("Content-Length", str(end - start + 1))
        if code == 206:
            self.send_header("Content-Range", f"bytes {start}-{end}/{size}")
        if download:
            self.send_header("Content-Disposition", "attachment; filename*=UTF-8''" + quote(name))
        self.end_headers()
        try:
            with open(path, "rb") as f:
                f.seek(start)
                left = end - start + 1
                while left > 0:
                    chunk = f.read(min(left, 1 << 20))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def item(self, q):
        with LOCK:
            it = ITEMS.get(q.get("id", ""))
        if not it:
            raise ValueError("Item not found. Press Rescan.")
        return it

    def do_GET(self):
        if not self.authorized():
            return
        url = urlparse(self.path)
        q = {k: v[0] for k, v in parse_qs(url.query).items()}
        try:
            if url.path == "/":
                self.send(200, PAGE.replace("__CAPTION__", f"{CAPTION_SIZE},{CAPTION_GAP}")
                          .replace("__STYLE__", json.dumps(DEFAULT_STYLE)).replace("__SHARPMAX__", str(SHARP_MAX)), "text/html; charset=utf-8",
                          {"Cache-Control": "no-store"})   # an updated Clipper shows up on a plain reload
            elif url.path == "/api/library":
                with LOCK:
                    self.send(200, {"library": LIBRARY, "folders": load_config().get("folders", [])})
            elif url.path == "/api/detect":
                self.send(200, {"libraries": detect_jellyfin()})
            elif url.path == "/api/browse":
                p = Path(q.get("path") or "/").resolve()
                entries = list(os.scandir(p))
                self.send(200, {"path": str(p), "parent": str(p.parent),
                                "dirs": sorted((e.name for e in entries if e.is_dir() and not e.name.startswith(".")),
                                               key=str.lower),
                                "videos": sum(Path(e.name).suffix.lower() in VIDEO_EXT for e in entries)})
            elif url.path == "/api/tracks":
                it = self.item(q)
                tracks = [{k: t[k] for k in ("key", "label", "text")} for t in list_tracks(it["path"])]
                with STATE_LOCK:   # the track Clipper picked for this video before, if it did (no slow counting here)
                    best = (STATE["subpick"].get(it["path"]) or {}).get("track")
                self.send(200, {"tracks": tracks, "ffprobe": bool(FFPROBE), "best": best})
            elif url.path == "/api/subtitle":
                raw = read_track(self.item(q)["path"], q.get("track", ""))
                self.send(200, {"raw": raw.replace("\r\n", "\n"), "text": plain_text(raw), "timed": plain_text(raw, True)})
            elif url.path == "/api/job":
                job = JOBS.get(q.get("job", ""))
                if not job:
                    raise ValueError("Job not found (was the service restarted?)")
                self.send(200, job)
            elif url.path == "/api/batch":
                self.send(200, {"batch": BATCHES.get(q.get("id", ""))})
            elif url.path == "/api/today":
                self.send(200, shows_overview())
            elif url.path in ("/icon.jpg", "/favicon.ico"):
                custom = APP_DIR / "clipper_icon.jpg"   # drop your own picture there to change it
                self.send(200, custom.read_bytes() if custom.is_file() else ICON_JPG, "image/jpeg",
                          {"Cache-Control": "public, max-age=86400"})
            elif url.path == "/api/anim":
                self.send(200, anim_overview())
            elif url.path in ("/api/anim/sceneprompt", "/api/anim/fixprompt", "/api/anim/scene", "/api/anim/imagesjson"):
                with STATE_LOCK:
                    p = dict(anim_find(q.get("id", "")))
                if url.path == "/api/anim/imagesjson":
                    f = proj_dir(p) / "images.json"
                    self.send(200, {"json": f.read_text(encoding="utf-8") if f.is_file() else ""})
                elif url.path == "/api/anim/scene":
                    f = proj_dir(p) / "scene.py"
                    self.send(200, {"code": f.read_text(encoding="utf-8") if f.is_file() else ""})
                elif url.path == "/api/anim/fixprompt":
                    self.send(200, {"text": fix_prompt(p)})
                else:
                    if p["voice_state"] != "done":
                        raise ValueError("The voice is not ready yet.")
                    self.send(200, {"text": scene_prompt(p)})
            elif url.path == "/anim/file":
                path = anim_file(q)
                types = {".mp4": "video/mp4", ".mp3": "audio/mpeg", ".png": "image/png", ".jpg": "image/jpeg",
                         ".json": "application/json", ".py": "text/plain; charset=utf-8", ".txt": "text/plain; charset=utf-8",
                         ".log": "text/plain; charset=utf-8"}
                self.send_file(path, types.get(path.suffix.lower(), "application/octet-stream"), bool(q.get("download")))
            elif url.path == "/anim/inspo":
                slot = q.get("slot", "")
                files = inspo_files(slot)
                if not files:
                    return self.send(404, {"error": "No style picture for this channel"})
                path = inspo_file(slot, q["name"]) if q.get("name") else files[0]
                head = {"Cache-Control": "no-cache"}
                if q.get("download"):
                    n = files.index(path) + 1 if path in files else 1
                    head["Content-Disposition"] = f'attachment; filename="style {n} - {safe_name(slot, 40)}.jpg"'
                self.send(200, path.read_bytes(), "image/jpeg", head)
            elif url.path == "/anim/sfxplay":   # the play buttons: fetched by the server and sent as mp3 (not kept)
                try:
                    data = sfx_play_bytes(urllib.parse.parse_qs(url.query).get("id", [""])[0])
                except Exception as e:
                    return self.send(404, {"error": str(e)[:300]})
                return self.send(200, data, "audio/mpeg", {"Cache-Control": "max-age=3600"})
            elif url.path == "/anim/musicplay":
                qs = urllib.parse.parse_qs(url.query)
                try:
                    with STATE_LOCK:
                        pp = anim_find(qs.get("id", [""])[0])
                    data = music_play_bytes(pp, int(qs.get("k", ["-1"])[0]))
                except Exception as e:
                    return self.send(404, {"error": str(e)[:300]})
                return self.send(200, data, "audio/mpeg", {"Cache-Control": "max-age=3600"})
            elif url.path == "/api/anim/sfx":
                qs = urllib.parse.parse_qs(url.query)
                return self.send(200, {"sounds": sfx_search(qs.get("q", [""])[0], qs.get("cat", [""])[0])})
            elif url.path == "/anim/fonts.png":   # specimen of the fonts folder, sent with the scene prompt
                try:
                    data = font_sheet_png()
                except Exception as e:
                    return self.send(500, {"error": f"could not draw the font sheet: {e}"})
                self.send(200, data, "image/png", {"Cache-Control": "no-store"})
            elif url.path == "/anim/watcher.py":   # the Downloads watcher, to run on your Mac
                self.send(200, WATCHER_PY.encode("utf-8"), "text/x-python; charset=utf-8",
                          {"Content-Disposition": 'attachment; filename="clipper_watch.py"'})
            elif url.path == "/anim/sceneprompt.txt":   # the scene prompt as a file, to drag into Claude with the picture
                with STATE_LOCK:
                    p = dict(anim_find(q.get("id", "")))
                if p["voice_state"] != "done":
                    raise ValueError("The voice is not ready yet.")
                name = f"scene prompt - {safe_name(p['title'], 50)}.txt"
                self.send(200, scene_prompt(p).encode("utf-8"), "text/plain; charset=utf-8",
                          {"Content-Disposition": f"attachment; filename*=UTF-8''{quote(name)}"})
            elif url.path == "/api/podcasts":
                self.send(200, podcast_overview())
            elif url.path == "/api/clips":
                self.send(200, {"clips": recent_clips()})
            elif url.path == "/api/vision":
                self.send(200, vision_status())
            elif url.path == "/api/reframe/status":
                with STATE_LOCK:
                    self.send(200, reframe_status(find_clip(q.get("id"))))
            elif url.path == "/api/reframe/data":
                self.send(200, reframe_data(q))
            elif url.path == "/api/reframe/live":
                self.send(200, live_frame(q))
            elif url.path == "/api/clip/preview":
                self.send(200, preview(q))
            elif url.path == "/api/pipeline":
                self.send(200, pipeline_status(q))
            elif url.path == "/api/posted":
                self.send(200, posted_list())
            elif url.path == "/api/clip/cues":
                self.send(200, clip_cue_list(q))
            elif url.path == "/api/redit":
                self.send(200, redit_list())
            elif url.path == "/api/groups":
                self.send(200, {"groups": groups_overview(), "pending": pod_pending()})
            elif url.path == "/zip":
                name = q.get("name", "")
                path = ZIPS_DIR / name
                if Path(name).name != name or not name.endswith(".zip") or not path.is_file():
                    return self.send(404, {"error": "Zip not found"})
                self.send_file(path, "application/zip", True)
            elif url.path == "/clip":
                self.send_clip(q)
            elif url.path == "/api/style":
                self.send(200, {"style": DEFAULT_STYLE, "fonts": list(fonts())})
            elif url.path == "/api/blur":
                self.send(200, blur_status(blur_target(q)[0]))
            elif url.path == "/font":
                path = fonts().get(q.get("family", ""))
                if not path:
                    return self.send(404, {"error": "Font not found"})
                ext = Path(path).suffix.lower()[1:]
                self.send(200, Path(path).read_bytes(), "font/" + ext, {"Cache-Control": "private, max-age=86400"})
            elif url.path == "/poster":
                poster = self.item(q)["poster"]
                if not poster:
                    return self.send(404, {"error": "No poster"})
                ext = Path(poster).suffix.lower()[1:]
                self.send(200, Path(poster).read_bytes(), "image/" + ("jpeg" if ext == "jpg" else ext),
                          {"Cache-Control": "private, max-age=3600"})
            else:
                self.send(404, {"error": "Not found"})
        except (ValueError, OSError, subprocess.TimeoutExpired) as e:
            self.send(400, {"error": str(e)})

    def do_POST(self):
        if not self.authorized():
            return
        # Custom header blocks cross-site form posts.
        if self.headers.get("X-Clipper") != "1":
            return self.send(403, {"error": "Forbidden"})
        if self.path == "/api/redit/upload":   # a raw zip, streamed to disk (it can be gigabytes)
            try:
                return self.send(200, redit_import(self.rfile, int(self.headers.get("Content-Length", 0)),
                                                   self.headers.get("X-Name", "clips.zip")))
            except (ValueError, OSError) as e:
                self.close_connection = True   # the rest of the body may still be unread
                return self.send(400, {"error": str(e)})
        if self.path == "/api/anim/inspo":   # a style picture for one channel slot (raw bytes)
            try:
                return self.send(200, save_inspo(self.headers.get("X-Slot", ""), self.rfile,
                                                 int(self.headers.get("Content-Length", 0)),
                                                 self.headers.get("X-Mode", "add"), self.headers.get("X-Name", "")))
            except (ValueError, OSError) as e:
                self.close_connection = True
                return self.send(400, {"error": str(e)})
        try:
            body = json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))) or b"{}")
            if self.path == "/api/config":
                folders = []
                for f in body.get("folders", []):
                    path, kind = str(f.get("path", "")), f.get("type", "auto")
                    if not os.path.isdir(path):
                        raise ValueError(f"Not a folder: {path}")
                    libs = jellyfin_libraries(path)  # pointed at Jellyfin's data folder
                    if libs:
                        folders += [{"path": x["path"], "type": x["type"]} for x in libs]
                    else:
                        folders.append({"path": str(Path(path).resolve()),
                                        "type": kind if kind in ("auto", "movies", "shows") else "auto"})
                save_config({"folders": folders})
                rescan()
            elif self.path == "/api/cut":
                return self.send(200, start_job(self.item(body), body))
            elif self.path == "/api/batch":
                return self.send(200, start_batch(self.item(body), body))
            elif self.path == "/api/blur":
                return self.send(200, make_blur(body))
            elif self.path == "/api/today":
                start_show_pick(bool(body.get("reroll")))
                return self.send(200, shows_overview())
            elif self.path == "/api/anim/groq":
                if body.get("action") == "stop":
                    GROQ["stop"] = True
                    return self.send(200, {"ok": True})
                return self.send(200, start_groq(str(body.get("slot", ""))))
            elif self.path == "/api/anim/sfxjson":
                return self.send(200, save_sfx_json(body))
            elif self.path == "/api/anim/drop":
                code, out = drop_file(body)
                return self.send(code, out)
            elif self.path == "/api/anim/watch":
                return self.send(200, watch_beat(body))
            elif self.path == "/api/anim/inspo_delete":
                return self.send(200, delete_inspo(body))
            elif self.path == "/api/anim/images":
                return self.send(200, save_images(body))
            elif self.path == "/api/anim/scene":
                return self.send(200, save_scene(body))
            elif self.path == "/api/anim/action":
                return self.send(200, anim_action(body))
            elif self.path == "/api/anim/kokoro":
                if body.get("action") == "stop":
                    return self.send(200, stop_kokoro())
                start_kokoro_async()
                return self.send(200, {"ok": True})
            elif self.path == "/api/queue":   # shows (and podcast tests): straight into the pipeline as one group
                return self.send(200, queue_for(str(body.get("json", "")), bool(body.get("test")),
                                                "zip" if body.get("mode") == "zip" else "single", "site"))
            elif self.path == "/api/podpending":
                return self.send(200, pod_pending_add(str(body.get("json", ""))))
            elif self.path == "/api/podpending/done":
                return self.send(200, pod_pending_start("site"))
            elif self.path == "/api/podpending/clear":
                return self.send(200, pod_pending_clear())
            elif self.path == "/api/clip/edit":
                if body.get("send") and not (TG["token"] and tg_owner()):
                    raise ValueError("The Telegram bot is not set up, so there is nowhere to send it.")
                clip = edit_clip(body)
                if body.get("send"):
                    tg_requeue(clip["id"])
                return self.send(200, clip)
            elif self.path == "/api/cancel":
                res = cancel_all()
                if TG["token"] and tg_owner() and res["summary"] != "Nothing was running. Finished clips are kept.":
                    threading.Thread(target=tg_say, args=("From the site: " + res["summary"],), daemon=True).start()
                return self.send(200, res)
            elif self.path == "/api/clip/cancel":
                return self.send(200, cancel_clip(body.get("id")))
            elif self.path == "/api/job/cancel":
                return self.send(200, cancel_job(body.get("job")))
            elif self.path == "/api/podcasts":
                start_podcast_pick(bool(body.get("reroll")))
                return self.send(200, podcast_overview())
            elif self.path == "/api/models/load":
                return self.send(200, load_models_async())
            elif self.path == "/api/clip/frame":
                return self.send(200, save_frame(body))
            elif self.path == "/api/clip/verdict":
                return self.send(200, set_verdict(body))
            elif self.path == "/api/group/send":
                return self.send(200, send_group(str(body.get("id", ""))))
            elif self.path == "/api/asr/add":
                path = self.item(body)["path"]
                if not path:
                    raise ValueError("Pick an episode or a movie.")
                if not asr_available():
                    raise ValueError("Install faster-whisper first: pip install faster-whisper")
                with STATE_LOCK:
                    STATE["needs_asr"] = [path] + [p for p in STATE["needs_asr"] if p != path]
                    save_state()
                return self.send(200, asr_status())
            elif self.path == "/api/clip/style":
                return self.send(200, save_clip_style(body))
            elif self.path == "/api/reframe/analyze":
                return self.send(200, start_analysis(body))
            elif self.path == "/api/reframe/render":
                return self.send(200, start_reframe_render(body))
            elif self.path == "/api/rescan":
                rescan()
            else:
                return self.send(404, {"error": "Not found"})
            self.send(200, {"ok": True})
        except (ValueError, OSError, AttributeError, TypeError) as e:
            self.send(400, {"error": str(e)})


def main():
    ap = argparse.ArgumentParser(description="Clipper: Jellyfin subtitle browser")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=8899)
    ap.add_argument("--password", default="", help="optional; leave unset for no login")
    args = ap.parse_args()
    Handler.password = args.password
    SERVER["port"] = args.port
    server = ThreadingHTTPServer((args.host, args.port), Handler)
    migrate_storage()
    threading.Thread(target=rescan, daemon=True).start()
    threading.Thread(target=asr_worker, daemon=True).start()
    with STATE_LOCK:
        for c in STATE["clips"]:
            if c["state"] == "working":  # interrupted by a restart: run it again
                c["state"] = "queued"
    threading.Thread(target=queue_worker, daemon=True).start()
    threading.Thread(target=download_worker, daemon=True).start()   # YouTube downloads run beside the cuts
    for stage in ("voice", "images", "render"):
        threading.Thread(target=anim_worker, args=(stage,), daemon=True).start()
    threading.Thread(target=tg_pipeline, daemon=True).start()   # cut -> analyse -> reframe -> deliver, site and bot
    if TG["token"]:
        threading.Thread(target=tg_bot, daemon=True).start()
        log("Telegram bot is on. Send /start to it from your phone.", flush=True)
    else:
        log("Telegram bot is off. Put TG_BOT_TOKEN=... in grok_key.txt next to this script to turn it on.", flush=True)
    log(f"Clipper running on http://{args.host}:{args.port}", flush=True)
    if not FFMPEG or not FFPROBE:
        log("Warning: ffmpeg/ffprobe not found; embedded subtitles are disabled.", flush=True)
    elif not HAS_ASS:
        log("Warning: this ffmpeg has no 'ass' filter (libass), so shorts are made without captions.", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()