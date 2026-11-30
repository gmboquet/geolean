#!/usr/bin/env python3
"""Package the exact Oil replay Python sources as one digest-pinnable executable."""

import argparse
from io import BytesIO
import os
from pathlib import Path
import sys
from zipfile import ZIP_STORED, ZipFile, ZipInfo

from geolean.core.codec import raw_digest


_SOURCES = (
    "geolean/__init__.py",
    *(f"geolean/core/{module}.py" for module in (
        "__init__", "budget", "codec", "errors", "lean_audit", "lean_bridge", "lean_imports", "proof_environment",
    )),
    *(f"tools/{module}.py" for module in (
        "approved_publication_replay", "formal_review", "oil_publication_archive", "prepare_scicert_oil_r01_publication",
        "prepare_scicert_oil_r02_publication", "prepare_scicert_oil_r03_publication",
        "prepare_scicert_oil_r04_publication", "replay_scicert_oil_publication",
    )),
)
_MAIN = b"from tools.replay_scicert_oil_publication import main\nraise SystemExit(main())\n"


def package(project, output, python, *, sources=_SOURCES, entrypoint=_MAIN):
    """Write the selected source closure without its build path or timestamps."""
    interpreter = str(python)
    if (not python.is_absolute() or not interpreter.isascii() or any(ch.isspace() for ch in interpreter)
        or not os.access(python, os.X_OK) or not python.is_file()):
        raise ValueError("Select an absolute Python executable path without whitespace")
    prefix = f"#!{interpreter} -I\n".encode("ascii")
    if len(prefix) > 127:
        raise ValueError("Python executable path exceeds the portable shebang limit")
    data = BytesIO(prefix)
    data.seek(0, os.SEEK_END)
    entries = {"__main__.py": entrypoint, "tools/__init__.py": b"",
               **{name: (project / name).read_bytes() for name in sources}}
    with ZipFile(data, "w", compression=ZIP_STORED) as archive:
        for name, raw in sorted(entries.items()):
            member = ZipInfo(name, date_time=(1980, 1, 1, 0, 0, 0))
            member.create_system = 3
            member.external_attr = 0o100644 << 16
            archive.writestr(member, raw)
    payload = data.getvalue()
    with output.open("xb") as stream:
        stream.write(payload)
    output.chmod(0o755)
    return raw_digest(payload)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--python", type=Path, default=Path(sys.executable))
    args = parser.parse_args(argv)
    try:
        pin = package(Path(__file__).resolve().parents[1], args.output, args.python)
    except (ValueError, OSError) as error:
        parser.exit(2, f"{error}\n")
    print(pin)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
