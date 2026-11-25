#!/usr/bin/env python3
"""Build GeoLean, replay positive and negative fixtures, and audit named theorems."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from graphlib import TopologicalSorter
import json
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Lake executable")
    parser.add_argument("--packages", type=Path, help="Optional Lake package overrides")
    parser.add_argument("--lean", help="Replay with this Lean executable and the current LEAN_PATH")
    parser.add_argument("--jobs", type=int, default=1, help="Number of proof fixtures to check concurrently")
    parser.add_argument("--fixture-timeout", type=int, default=120, help="Time limit in seconds for each proof fixture")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.fixture_timeout < 1:
        parser.error("--fixture-timeout must be positive")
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
    compiler = args.lean
    environment = dict(os.environ)
    if compiler is None:
        roots = ["GeoLean", "GeoLeanExamples"]
        targets = [
            f"+{module}" for module in imports if module not in roots
            and (ROOT / "lean").joinpath(*module.split(".")).with_suffix(".lean").is_file()
        ]
        subprocess.run(
            [*lake, "build", *roots, *targets],
            cwd=ROOT, check=True,
        )
        # Load Lake's environment once and apply replay time limits to Lean itself.
        environment = json.loads(subprocess.check_output(
            [*lake, "env", sys.executable, "-c", "import json, os; print(json.dumps(dict(os.environ)))"],
            cwd=ROOT, text=True,
        ))
        compiler = environment["LEAN"]
    # Standalone fixture modules use their filenames as distinct top-level imports.
    accepted_modules = {path.stem: path for path in fixtures["accept"]}
    support = {module: accepted_modules[module] for module in imports if module in accepted_modules}
    order = TopologicalSorter({
        module: [name for name in imports_by_source[path] if name in support]
        for module, path in support.items()
    }).static_order()
    ordered_support = [(module, support[module]) for module in order]
    with TemporaryDirectory(prefix="geolean-fixture-imports-") as directory:
        return check(
            compiler, environment, fixtures, audit_source, audit_text, ordered_support,
            Path(directory), jobs=args.jobs, fixture_timeout=args.fixture_timeout,
        )


def check(compiler, environment, fixtures, audit_source, audit_text, support, directory, *, jobs, fixture_timeout):
    environment["LEAN_PATH"] = os.pathsep.join(filter(None, (str(directory), environment.get("LEAN_PATH"))))

    def replay(path, *options, timeout=fixture_timeout):
        return subprocess.run(
            [compiler, "-j", "1", "--tstack=65536", *options, path.relative_to(ROOT)],
            cwd=ROOT, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=timeout,
        )

    for module, source in support:
        object_path = directory.joinpath(*module.split(".")).with_suffix(".olean")
        object_path.parent.mkdir(parents=True, exist_ok=True)
        built = replay(source, "-o", object_path)
        if built.returncode:
            print(f"{source.name}\n{built.stdout}", file=sys.stderr)
            return 1

    failures = []
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        for kind, paths in fixtures.items():
            print(f"Checking {len(paths)} {kind} fixtures with {jobs} worker(s)", flush=True)
            for path, result in zip(paths, workers.map(replay, paths), strict=True):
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
    # The combined audit traverses the theorem dependencies for every named declaration.
    print(f"Auditing {len(names)} declarations", flush=True)
    result = replay(audit_source, timeout=600)
    missing = [name for name, record in audit(result.stdout, names).items() if not record["passed"]]
    if result.returncode or not names or missing:
        failures.append(f"{audit_source.name}\nFailed audits: {', '.join(missing)}\n{result.stdout}")

    if failures:
        print("\n".join(failures), file=sys.stderr)
        return 1
    print(f"{len(fixtures['accept'])} accepted proofs, {len(fixtures['reject'])} rejected proofs, {len(names)} axiom audits")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
