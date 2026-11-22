#!/usr/bin/env python3
"""Build GeoLean, replay positive and negative fixtures, and audit named theorems."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/lean"
sys.path.insert(0, str(ROOT))

from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.lean_bridge import compiler_resource_exhausted  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable")
    parser.add_argument("--packages", type=Path, help="Optional Lake package overrides")
    parser.add_argument("--lean", help="Replay with this Lean executable and the current LEAN_PATH")
    args = parser.parse_args()
    lake = [args.lake]
    if args.packages is not None:
        lake.append(f"--packages={args.packages.resolve()}")
    if args.lean is None:
        # The trajectory and posterior audits import this separate analysis target.
        subprocess.run(
            [*lake, "build", "GeoLean", "GeoLeanExamples", "+GeoLean.Statistics.E2ERegisteredPosterior"],
            cwd=ROOT, check=True,
        )
    compiler = [args.lean] if args.lean is not None else [*lake, "env", "lean"]

    def replay(path):
        return subprocess.run(
            [*compiler, "-j", "1", "--tstack=65536", path.relative_to(ROOT)],
            cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
        )

    failures = []
    counts = {}
    for kind in ("accept", "reject"):
        paths = sorted((FIXTURES / kind).glob("*.lean"))
        counts[kind] = len(paths)
        for path in paths:
            result = replay(path)
            if kind == "accept":
                passed = result.returncode == 0
            else:
                diagnostics = result.stdout
                error_lines = re.findall(
                    rf"^{re.escape(str(path.relative_to(ROOT)))}:(\d+):\d+: error:",
                    diagnostics, re.MULTILINE,
                )
                passed = (
                    result.returncode == 1
                    and any(int(line) > 1 for line in error_lines)
                    and not compiler_resource_exhausted(diagnostics)
                    and not any(message in diagnostics for message in (
                        "unknown module prefix", "unknown namespace", "Unknown identifier",
                        "Unknown constant", "object file ", "unexpected token",
                    ))
                )
            if not passed:
                failures.append(f"{path.name}\n{result.stdout}")

    path = FIXTURES / "AxiomAudit.lean"
    names = re.findall(r"^#print axioms ([^\s]+)", path.read_text(), re.MULTILINE)
    result = replay(path)
    missing = [name for name, record in audit(result.stdout, names).items() if not record["passed"]]
    if result.returncode or not names or missing:
        failures.append(f"{path.name}\nFailed audits: {', '.join(missing)}\n{result.stdout}")

    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"{counts['accept']} accepted proofs, {counts['reject']} rejected proofs, {len(names)} axiom audits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
