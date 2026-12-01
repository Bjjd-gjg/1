"""Pinned Lean executable used by the reproduction scripts."""

from pathlib import Path
import shutil

LEAN_PIN = "4.35.0"


def lean_binary():
    name = shutil.which("lean")
    if not name:
        raise SystemExit(f"Install Lean {LEAN_PIN} and add lean to PATH.")
    return str(Path(name).resolve())
