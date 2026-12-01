#!/usr/bin/env python3
"""Replay selected W51 affine publication originals in an approved Linux Lean environment."""

import argparse
import json
import os
from pathlib import Path
import platform
import signal
import socket
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import raw_digest
from geolean.core.lean_audit import audit
from geolean.core.proof_environment import canonical, load_manifest, verify_tree
from tools.formal_review import OBSERVATION_COMMANDS, measure, measure_import, observation_rows
from tools.render_registered_affine_producer_input import CLAIMS, DOCUMENTS, read_roles, render_syntax


ROOT = Path(__file__).resolve().parents[1]
DYNAMICS = "GeoLean.Dynamics."
METHODS = ("ProducerWitness", "ProducerWitnessSource", "RegisteredAffineReference", "RegisteredAffineProducer")
GENERATED = "W51RegisteredAffineProducerInput."
REVIEWED = {
    **{GENERATED + target + "Valid": "RegisteredProducerSyntax" for target in DOCUMENTS.values()},
    **{GENERATED + target: "RegisteredProducerInput" for target in
       ("registeredComparisonAccepted", "changedMicrostepStillDecodes", "changedMicrostepRejected")},
    **{DYNAMICS + "RegisteredAffineProducer." + target: DYNAMICS + "RegisteredAffineProducer" for target in
       ("ProducerCheck.stage_chain", "original_comparison", "Comparison.compared_readout_bounds")},
}


def run_lean(label, command, *, work, env, timeout):
    log = work / (label + ".log")
    started = time.monotonic()
    timed_out = False
    with log.open("xb") as diagnostics:
        process = subprocess.Popen(command, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                   stdout=diagnostics, stderr=subprocess.STDOUT, start_new_session=True)
        while True:
            child, status, usage = os.wait4(process.pid, os.WNOHANG)
            if child:
                break
            if time.monotonic() - started >= timeout:
                timed_out = True
                try:
                    os.killpg(process.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                _, status, usage = os.wait4(process.pid, 0)
                break
            time.sleep(0.2)
        process.returncode = os.waitstatus_to_exitcode(status)
    receipt = {
        "argv": command, "elapsed_seconds": round(time.monotonic() - started, 3),
        "peak_rss_kib": usage.ru_maxrss, "exit": process.returncode, "timeout": timed_out,
        "log": {"path": log.name, **measure(log)},
    }
    (work / (label + ".command.json")).write_bytes(canonical(receipt))
    if timed_out or process.returncode:
        raise ValueError(f"{label} did not complete, see {log} and its command receipt")
    print(f"{label}: {receipt['elapsed_seconds']} s, {receipt['peak_rss_kib']} KiB", flush=True)
    return receipt


def measured_imports(observed, staged, project, data, approved):
    result = {}
    for module, observation in sorted(observed.items()):
        if module in staged:
            source, object_path = staged[module]
            if (project / observation["object"]).resolve() != object_path:
                raise ValueError(f"Unexpected object for staged module {module}")
            result[module] = {
                "kind": "fresh-owned",
                "source": {"path": source.name, **measure(source)},
                "object": {"path": object_path.name, **measure(object_path)},
            }
            continue
        selected = measure_import(module, observation, project, data, approved)
        if selected["kind"] == "owned":
            for artifact in (selected["source"], selected["object"]):
                original = approved.get("project/" + artifact["path"], {})
                if original.get("type") != "file" or any(
                    original.get(key) != artifact[key] for key in ("sha256", "bytes")
                ):
                    raise ValueError(f"Precompiled owned import is outside the approved inventory: {module}")
        result[module] = selected
    if not set(staged) <= result.keys():
        raise ValueError("The reviewed import closure is missing freshly compiled modules")
    return result


def replay(archive, archive_pin, bundle, bundle_pin, work, *, memory_mib, timeout):
    if platform.system() != "Linux" or {name for _, name in socket.if_nameindex()} != {"lo"}:
        raise ValueError("Run this replay in its own offline Linux network namespace")
    if work.is_relative_to(bundle):
        raise ValueError("Keep the proof objects outside the approved environment")
    selected = read_roles(archive, archive_pin)
    manifest = load_manifest(bundle / "manifest.json", bundle_pin)
    data = bundle / "data"
    project = data / "project"
    work.mkdir()
    verified_environment = verify_tree(data, manifest)
    print(f"Verified {verified_environment['entries']} environment entries", flush=True)
    lean = data / "toolchain/bin/lean"
    dependencies = sorted((project / ".lake/packages").glob("*/.lake/build/lib/lean"))
    objects = work / "objects"
    objects.mkdir()
    # Lean resolves a package root as a unit. Stage links to the approved
    # precompiled module files so fresh GeoLean modules share that package root.
    approved_library = project / ".lake/build/lib/lean"
    fresh_names = {Path(*DYNAMICS.rstrip(".").split(".")) / method for method in METHODS}
    for module_file in (approved_library / "GeoLean").rglob("*.olean*"):
        relative = module_file.relative_to(approved_library)
        stem, _, kind = relative.name.partition(".olean")
        if kind not in ("", ".private", ".server") or relative.with_name(stem) in fresh_names:
            continue
        target = objects / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.symlink_to(module_file)
    env = {
        "LANG": "C.UTF-8", "PATH": "/usr/bin:/bin", "TMPDIR": str(work),
        "LEAN_PATH": os.pathsep.join(map(str, (objects, approved_library, *dependencies))),
    }
    base = [str(lean), "-j", "1", "-M", str(memory_mib)]
    compiled, commands = {}, {}
    for module, source_root in [
        *((DYNAMICS + name, ROOT / "lean") for name in METHODS),
        ("RegisteredProducerSyntax", work),
        ("RegisteredProducerInput", work),
    ]:
        relative = Path(*module.split("."))
        source = source_root / relative.with_suffix(".lean")
        if module == "RegisteredProducerSyntax":
            source.write_text(render_syntax(selected), encoding="utf-8")
        if module == "RegisteredProducerInput":
            source.write_text(CLAIMS, encoding="utf-8")
        object_path = objects / relative.with_suffix(".olean")
        object_path.parent.mkdir(parents=True, exist_ok=True)
        commands[module] = run_lean(module, [*base, "--root=" + str(source_root), "-o", str(object_path),
                                            str(source)], work=work, env=env, timeout=timeout)
        compiled[module] = (source, object_path)

    for role in DOCUMENTS:
        if (work / f"reconstructed-{role}.json").read_bytes() != selected[role]:
            raise ValueError(f"The Lean-reconstructed original differs from selected role {role}")
    driver = work / "Audit.lean"
    commands_text = ["import Lean", "import RegisteredProducerInput", OBSERVATION_COMMANDS, "#reviewImports"]
    for name in REVIEWED:
        commands_text.extend(("#reviewDeclaration " + name, "#check @" + name, "#print axioms " + name))
    driver.write_text("\n".join(commands_text) + "\n", encoding="utf-8")
    commands["audit"] = run_lean("audit", [*base, "--root=" + str(work), str(driver)],
                                 work=work, env=env, timeout=timeout)
    diagnostics = (work / "audit.log").read_text()
    imports, declarations = observation_rows(diagnostics)
    if {name: row["module"] for name, row in declarations.items()} != REVIEWED:
        raise ValueError("Named declaration origin mismatch")
    for name, row in declarations.items():
        if row["object"] != imports[REVIEWED[name]]["object"]:
            raise ValueError(f"Named declaration {name} differs from its imported object")
    checked = audit(diagnostics, REVIEWED)
    if not all(row["passed"] for row in checked.values()):
        raise ValueError("A named proof is missing its passing axiom audit")
    inventory = measured_imports(imports, compiled, project, data, manifest["inventory"])
    (work / "imports.json").write_bytes(canonical(inventory))
    result = {
        "format": "geolean-w51-registered-affine-linux-replay/1",
        "archive_sha256": archive_pin,
        "originals": {role: {"bytes": len(content), "sha256": raw_digest(content)}
                      for role, content in selected.items()},
        "reconstructed_exactly": list(DOCUMENTS),
        "proof_environment": {"compiler": measure(lean), "verified": verified_environment},
        "imports": {"path": "imports.json", "modules": len(inventory), **measure(work / "imports.json")},
        "commands": commands,
        "audit_driver": {"path": driver.name, **measure(driver)},
        "declarations": {name: {"module": REVIEWED[name], **row} for name, row in checked.items()},
        "limits": {"memory_mib": memory_mib, "seconds_per_compiler_command": timeout, "threads": 1},
    }
    (work / "report.json").write_bytes(canonical(result))
    print("Checked current registered affine original positive and both changed-microstep controls", flush=True)


def positive_int(value):
    number = int(value)
    if number <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return number


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--bundle-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--memory-mib", default=24576, type=positive_int)
    parser.add_argument("--timeout", default=900, type=positive_int)
    args = parser.parse_args()
    replay(args.archive.resolve(), args.archive_sha256, args.bundle.resolve(), args.bundle_sha256,
           args.output.resolve(), memory_mib=args.memory_mib, timeout=args.timeout)


if __name__ == "__main__":
    main()
