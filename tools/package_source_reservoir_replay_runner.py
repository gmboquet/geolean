#!/usr/bin/env python3
"""Package the Source-to-Reservoir replay as one host-pinnable executable."""

import argparse
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.package_oil_replay_runner import package
from tools.render_time_geology_receiver_input import DONOR_PROFILE, donor_contract


SOURCES = (
    "geolean/__init__.py", DONOR_PROFILE,
    *(f"geolean/core/{module}.py" for module in (
        "__init__", "budget", "codec", "errors", "lean_audit", "lean_bridge", "lean_imports",
        "proof_environment", "wire_document_native",
    )),
    *(f"tools/{module}.py" for module in (
        "approved_publication_replay", "formal_review", "render_source_reservoir_original_charge",
        "render_source_reservoir_well_release_fixture", "render_time_geology_receiver_input",
        "replay_scicert_source_reservoir_publication",
    )),
)
ENTRY = b"from tools.replay_scicert_source_reservoir_publication import main\nraise SystemExit(main())\n"


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--python", type=Path, default=Path(sys.executable))
    args = parser.parse_args(argv)
    try:
        donor_contract()  # Require the separately installed, pinned profile before packaging.
        print(package(Path(__file__).resolve().parents[1], args.output, args.python, sources=SOURCES, entrypoint=ENTRY))
    except (OSError, ValueError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
