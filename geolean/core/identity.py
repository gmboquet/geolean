"""Byte identities for the standalone checker and dependency lock."""
from pathlib import Path

from .codec import digest, raw_digest

ROOT = Path(__file__).resolve().parents[2]
CONFIGURATION = ("lakefile.toml", "lake-manifest.json", "lean-toolchain")


def _file_identities(paths):
    return {path.relative_to(ROOT).as_posix(): raw_digest(path.read_bytes()) for path in paths}


def build_identity():
    paths = [
        *(ROOT / "geolean").rglob("*.py"),
        *(ROOT / "lean").rglob("*.lean"),
        *(ROOT / name for name in CONFIGURATION),
    ]
    return digest(_file_identities(paths))


def registry_identity():
    return digest(_file_identities(ROOT / name for name in CONFIGURATION))
