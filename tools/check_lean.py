#!/usr/bin/env python3
"""Build GeoLean, replay positive and negative fixtures, and audit named theorems."""
import argparse
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/lean"
sys.path.insert(0, str(ROOT))

from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.lean_bridge import compiler_resource_exhausted  # noqa: E402


IMPORT = re.compile(
    r"^(?:(?:public|meta|private) )*import ([A-Za-z]\w*(?:\.\w+)*)(?:[ \t]+--[^\n]*)?$",
    re.MULTILINE,
)
FIXTURE_MODULES = {
    "GeoLean.Flooding.R03.ChangedInputFixture": FIXTURES / "accept/R03ChangedFinalDepthPair.lean",
    "GeoLean.Proof.FloodingR03SurveyGraphFixture": FIXTURES / "accept/FloodingR03SurveyGraphFixture.lean",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable")
    parser.add_argument("--packages", type=Path, help="Optional Lake package overrides")
    parser.add_argument("--lean", help="Replay with this Lean executable and the current LEAN_PATH")
    args = parser.parse_args()
    audit_source = FIXTURES / "AxiomAudit.lean"
    audit_text = audit_source.read_text()
    fixtures = {kind: sorted((FIXTURES / kind).glob("*.lean")) for kind in ("accept", "reject")}
    imports_by_source = {
        path: IMPORT.findall(path.read_text()) for paths in fixtures.values() for path in paths
    }
    imports = dict.fromkeys([
        *IMPORT.findall(audit_text),
        *(module for names in imports_by_source.values() for module in names),
    ])
    lake = [args.lake]
    if args.packages is not None:
        lake.append(f"--packages={args.packages.resolve()}")
    if args.lean is None:
        roots = ["GeoLean", "GeoLeanExamples"]
        targets = [
            f"+{module}" for module in imports if module not in roots
            and (ROOT / "lean").joinpath(*module.split(".")).with_suffix(".lean").is_file()
        ]
        subprocess.run(
            [*lake, "build", *roots, *targets],
            cwd=ROOT, check=True,
        )
    compiler = [args.lean] if args.lean is not None else [*lake, "env", "lean"]
    accepted_modules = {path.stem: path for path in fixtures["accept"]} | FIXTURE_MODULES
    support = {module: accepted_modules[module] for module in imports if module in accepted_modules}
    order = TopologicalSorter({
        module: [name for name in imports_by_source[path] if name in support]
        for module, path in support.items()
    }).static_order()
    ordered_support = [(module, support[module]) for module in order]
    with TemporaryDirectory(prefix="geolean-fixture-imports-") as directory:
        return check(compiler, fixtures, audit_source, audit_text, ordered_support, Path(directory))


def check(compiler, fixtures, audit_source, audit_text, support, directory):
    environment = dict(os.environ)
    environment["LEAN_PATH"] = os.pathsep.join(filter(None, (str(directory), environment.get("LEAN_PATH"))))

    def replay(path, *options):
        return subprocess.run(
            [*compiler, "-j", "1", "--tstack=65536", *options, path.relative_to(ROOT)],
            cwd=ROOT, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
        )

    for module, source in support:
        object_path = directory.joinpath(*module.split(".")).with_suffix(".olean")
        object_path.parent.mkdir(parents=True, exist_ok=True)
        built = replay(source, "-o", object_path)
        if built.returncode:
            print(f"{source.name}\n{built.stdout}", file=sys.stderr)
            return 1

    failures = []
    counts = {}
    for kind, paths in fixtures.items():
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

    names = re.findall(r"^#print axioms ([^\s]+)", audit_text, re.MULTILINE)
    result = replay(audit_source)
    missing = [name for name, record in audit(result.stdout, names).items() if not record["passed"]]
    if result.returncode or not names or missing:
        failures.append(f"{audit_source.name}\nFailed audits: {', '.join(missing)}\n{result.stdout}")

    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"{counts['accept']} accepted proofs, {counts['reject']} rejected proofs, {len(names)} axiom audits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
