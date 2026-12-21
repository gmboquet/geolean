#!/usr/bin/env python3
"""Package the exact Time–Geology consumer sources as one host-pinnable executable."""

import argparse
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.package_oil_replay_runner import package
from tools.render_time_geology_receiver_input import DONOR_PROFILE, donor_contract


_SOURCES = (
    "geolean/__init__.py", DONOR_PROFILE,
    *(f"geolean/core/{module}.py" for module in (
        "__init__", "budget", "codec", "errors", "lean_audit", "lean_bridge", "lean_imports", "proof_environment",
        "wire_document_native",
    )),
    *(f"tools/{module}.py" for module in (
        "approved_publication_replay", "formal_review", "render_time_geology_fit_chronology",
        "render_time_geology_material_law", "render_time_geology_publication_v2", "render_time_geology_receiver_input",
        "replay_scicert_time_geology_publication",
    )),
)
_ENTRY = b"from tools.replay_scicert_time_geology_publication import main\nraise SystemExit(main())\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--python", type=Path, default=Path(sys.executable))
    args = parser.parse_args(argv)
    try:
        donor_contract()  # Require the separately installed, pinned profile before packaging.
        print(package(Path(__file__).resolve().parents[1], args.output, args.python, sources=_SOURCES, entrypoint=_ENTRY))
    except (ValueError, OSError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
