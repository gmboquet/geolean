#!/usr/bin/env python3
"""Replay a host-selected W38 publication and stage its unsigned GeoLean return."""

import argparse
from collections import Counter
import os
from pathlib import Path
import re
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic, time

from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.lean_bridge import require_compiler_success, run_unmeasured
from geolean.core.proof_environment import FORMAT as ENVIRONMENT, MAX_MANIFEST, ProofEnvironment


_CODE = "W38_PHYSICAL_CHART_REPLAY"
_PUBLICATION = "scicert-w38-physical-chart"
_RETURN = _PUBLICATION + "-geolean"
_TASK = "GL-W38-A05-HANDOFF"
_INTAKE = "GEOLEAN-IN-W38-A05"
_WORLD_PUBLICATION = "scicert-w38-target-world"
_WORLD_RETURN = _WORLD_PUBLICATION + "-geolean"
_WORLD_TASK = "GL-W38-A02-HANDOFF"
_WORLD_INTAKE = "GEOLEAN-IN-W38-A02"
_WORLD_ROLES = {"model": "Model", "target": "Target", "qoi": "Qoi", "world": "World"}
_WORLD_THEOREM = "GeoLean.SciCertTargetWorld.selected_observed_target"
_WORLD_MODULES = (
    "GeoLean.Scientific.VariationalObservedTarget", "GeoLean.Scientific.VariationalTargetSource",
    "GeoLean.General.ScientificTypes", "GeoLean.General.ScientificTypeSource",
    "GeoLean.Scientific.VariationalTransport",
)
_WORLD_SCOPE = (
    "candidate", "trust_snapshot", "target_world_selection_sha256", "context", "target_binding", "records",
    "functional", "output_unit", "world_authority", "request_assumptions", "remaining_premises",
    "host_preparation_sha256", "statement_sha256", "statements", "required_theorems",
)
_TRANSPORT_PUBLICATION = "scicert-w38-variational-transport"
_TRANSPORT_RETURN = _TRANSPORT_PUBLICATION + "-geolean"
_TRANSPORT_TASK = "GL-W38-A03-HANDOFF"
_TRANSPORT_INTAKE = "GEOLEAN-IN-W38-A03"
_TRANSPORT_THEOREM = "GeoLean.SciCertVariationalTransport.selected_target_transport"
_TRANSPORT_MODULES = (
    "GeoLean.Scientific.VariationalTransportSource", "GeoLean.Scientific.VariationalTargetSource",
    "GeoLean.General.ScientificTypes", "GeoLean.General.ScientificTypeSource",
    "GeoLean.Scientific.VariationalTransport",
)
_TRANSPORT_PREPARATION = (
    "candidate", "trust_snapshot", "matrix_selection_sha256", "context", "transport", "source", "destination",
    "roles", "remaining_premises",
)
_TRANSPORT_SCOPE = (*_TRANSPORT_PREPARATION, "host_preparation_sha256", "statement_sha256", "statements", "required_theorems")
_METHOD_MODULES = (
    "GeoLean.Scientific.PhysicalChartReplay", "GeoLean.General.PhysicalChartSource",
    "GeoLean.General.PhysicalChart", "GeoLean.General.ScientificTypes",
)
_VARIATIONAL_MODULES = (
    "GeoLean.Scientific.PhysicalChartVariational", *_METHOD_MODULES, "GeoLean.Scientific.VariationalTransport",
)
_CASES = {"2d": ("TwoD", ""), "3d": ("ThreeD", "3")}
_SCOPE = (
    "candidate", "trust_snapshot", "chart_selection_sha256", "reference_selection_sha256",
    "host_preparation_sha256", "statement_sha256", "statements", "required_theorems", "remaining_premises",
)
_ARGUMENTS = ["-j", "1", "--tstack=65536"]
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_MODULE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_AXIOM_REPORT = re.compile(r"^.*'([^'\r\n]+)' (?:depends on axioms:|does not depend on any axioms)", re.MULTILINE)
_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_MAX_AUDIT = 2 * 1024 * 1024
_MAX_OBJECT = 64 * 1024 * 1024
_MAX_RETURN = 512 * 1024 * 1024


def _read(path, cap):
    require(path.resolve(strict=True) == path and path.is_file(), _CODE + "_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(cap + 1)
    require(0 < len(raw) <= cap, _CODE + "_LENGTH", str(path))
    return raw


def _fields(value, names, diagnostic):
    require(type(value) is dict and value.keys() == set(names), diagnostic)
    return value


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _checked_scope(manifest, variational):
    method = "GeoLean.General.PhysicalChartSource.OriginalPhysicalChart"
    expected_methods = [f"{method}{suffix}Certificate.{name}"
                        for _, suffix in _CASES.values() for name in ("rectangle_geometry", "rectangle_weakForm")]
    roles = ("geometry", "weak_form")
    if variational:
        roles += ("variational_target",)
        expected_methods.extend(f"{method}{suffix}Certificate.rectangle_variationalTransport"
                                for _, suffix in _CASES.values())
        expected_methods.extend("GeoLean.Scientific.VariationalTransport.Transport." + name
                                for name in ("solutionSet", "outputTarget_image"))
    declarations = {f"GeoLean.SciCertPhysicalChart.{branch}.{role}"
                    for branch, _ in _CASES.values() for role in roles}
    _fields(manifest["statements"], declarations, _CODE + "_STATEMENTS")
    require(manifest["required_theorems"] == expected_methods, _CODE + "_STATEMENTS")


def _check_target_world_scope(manifest):
    method = "GeoLean.General.ScientificTypeSource.Original"
    expected_methods = [f"{method}{kind}Certificate.source_meaning" for kind in _WORLD_ROLES.values()]
    expected_methods.append(
        method + "WorldCertificate.RealizesSelectedObservation.distinctObservedValues_force_setValued",
    )
    _fields(manifest["statements"], (_WORLD_THEOREM,), _CODE + "_STATEMENTS")
    require(manifest["required_theorems"] == expected_methods
            and manifest["functional"] in ("state-integral/v1", "state-l2-squared/v1")
            and manifest["world_authority"] in ("mathematical", "empirical", "review", "operational"),
            _CODE + "_STATEMENTS")


def _check_target_world_originals(manifest, contents, source_raw):
    records = _fields(manifest["records"], _WORLD_ROLES, _CODE + "_ORIGINALS")
    for role, row in records.items():
        fields = _fields(row, ("identifier", "source", "request", "requested_target", "request_authority"),
                         _CODE + "_ORIGINALS")
        require(fields["request_authority"] == "mathematical" and _pin(fields["requested_target"]),
                _CODE + "_ORIGINALS", role)
        for name in ("source", "request"):
            reference = _fields(fields[name], ("sha256", "bytes"), _CODE + "_ORIGINALS")
            pin = reference["sha256"]
            require(_pin(pin) and type(reference["bytes"]) is int and len(contents[pin]) == reference["bytes"]
                    and f'include_str "objects/{pin[7:]}"'.encode() in source_raw, _CODE + "_ORIGINALS", role)


def _check_variational_transport_scope(manifest):
    method = "GeoLean.General.ScientificTypeSource.Original"
    expected = [f"{method}{kind}Certificate.source_meaning" for kind in ("Transport", "Model", "Target", "Qoi")]
    expected.extend((
        method + "TargetCertificate.resolveVariational_exact",
        method + "TransportCertificate.CheckedModels.transportToOriginalTarget_exact",
        "GeoLean.Scientific.VariationalTransport.Transport.solutionSet",
    ))
    _fields(manifest["statements"], (_TRANSPORT_THEOREM,), _CODE + "_STATEMENTS")
    source, destination = manifest["source"], manifest["destination"]
    require(manifest["required_theorems"] == expected
            and source["functional"] == destination["functional"] == "state-integral/v1"
            and source["mode"] == destination["mode"] and source["mode"] in ("unique", "set-valued")
            and source["output_unit"] == destination["output_unit"], _CODE + "_STATEMENTS")


def _check_variational_transport_originals(manifest, contents, source_raw):
    prepared = {role: manifest[role] for role in (*_TRANSPORT_PREPARATION, "whole_space_transport_established",
                                                "formal_intake", "role_checks")}
    preparation_pin = manifest["host_preparation_sha256"]
    require(_pin(preparation_pin) and contents[preparation_pin] == canonical(prepared, _LIMITS)
            and f"-- Exact host preparation {preparation_pin}\n".encode() in source_raw, _CODE + "_PREPARATION")
    matrix = decode(contents[manifest["matrix_selection_sha256"]], _LIMITS)
    require(matrix["candidate"] == manifest["candidate"]
            and any(row["context"] == manifest["context"] and row["transport"] == manifest["transport"]["identifier"]
                    for row in matrix["variational_transports"]), _CODE + "_CONTEXT")
    for side in ("source", "destination"):
        for role in ("model", "space", "target", "qoi", "frame", "domain", "law", "boundary"):
            _check_variational_record(manifest[side][role], contents, source_raw,
                                      included=role in ("model", "target", "qoi"))
    _check_variational_record(manifest["transport"], contents, source_raw, included=True)
    roles = _fields(manifest["roles"], ("frame", "domain", "law", "boundary"), _CODE + "_ROLES")
    for kind, role in roles.items():
        scope, witness = role["checked_scope_sha256"], role["witness_sha256"]
        require(role["role"] == kind and _pin(scope) and scope.encode() in source_raw
                and _pin(witness) and witness in contents
                and role["source"] == manifest["source"][kind]["source"]
                and role["destination"] == manifest["destination"][kind]["source"], _CODE + "_ROLES", kind)


def _check_variational_record(row, contents, source_raw, *, included):
    for key in ("source", "request"):
        pin, size = row[key], row[key + "_bytes"]
        require(_pin(pin) and type(size) is int and size == len(contents[pin])
                and (not included or f'include_str "objects/{pin[7:]}"'.encode() in source_raw), _CODE + "_ORIGINALS")


def _stage_publication(path, selected, workspace):
    raw = _read(path, _LIMITS.bytes)
    require(_pin(selected) and raw_digest(raw) == selected, _CODE + "_PUBLICATION_PIN")
    manifest = decode(raw, _LIMITS)
    require(type(manifest) is dict and canonical(manifest, _LIMITS) == raw, _CODE + "_PUBLICATION")
    target_world = manifest["format"] == _WORLD_PUBLICATION + "-proof-inputs/1"
    target_transport = manifest["format"] == _TRANSPORT_PUBLICATION + "-proof-inputs/1"
    variational = manifest["format"] == _PUBLICATION + "-variational-proof-inputs/1"
    kind = "-variational" if variational else ""
    if target_transport:
        family, task, intake = _TRANSPORT_PUBLICATION, _TRANSPORT_TASK, _TRANSPORT_INTAKE
        source_name, methods = "SelectedVariationalTransport.lean", _TRANSPORT_MODULES
        _check_variational_transport_scope(manifest)
        qualification = "whole_space_transport_established"
    elif target_world:
        family, task, intake = _WORLD_PUBLICATION, _WORLD_TASK, _WORLD_INTAKE
        source_name, methods = "SelectedTargetWorld.lean", _WORLD_MODULES
        _check_target_world_scope(manifest)
        qualification = "empirical_applicability_established"
    else:
        family, task, intake = _PUBLICATION, _TASK, _INTAKE
        source_name = "SelectedPhysicalChartVariational.lean" if variational else "SelectedPhysicalCharts.lean"
        methods = _VARIATIONAL_MODULES if variational else _METHOD_MODULES
        _checked_scope(manifest, variational)
        qualification = "empirical_calibration_established"
    require(manifest["format"] == family + kind + "-proof-inputs/1"
            and path.name == family.removeprefix("scicert-") + kind + "-proof-inputs.json"
            and manifest["proof_file"] == source_name and manifest["producer"] == task
            and manifest["formal_intake"] == intake and manifest["status"] == "OPEN"
            and manifest["kernel_checked"] is manifest[qualification] is False,
            _CODE + "_PUBLICATION")
    files = manifest["files"]
    require(type(files) is dict and 0 < len(files) <= 256, _CODE + "_INVENTORY")
    contents = {}
    received = path.parent / "objects"
    staged = workspace / "objects"
    staged.mkdir()
    size = 0
    for pin, row in files.items():
        require(_pin(pin), _CODE + "_INVENTORY")
        name = "objects/" + pin[7:]
        ref = _fields(row, ("path", "sha256", "bytes"), _CODE + "_INVENTORY")
        require(ref["path"] == name and pin == ref["sha256"] and type(ref["bytes"]) is int
                and 0 < ref["bytes"] <= _LIMITS.bytes, _CODE + "_INVENTORY")
        size += ref["bytes"]
        require(size <= _MAX_OBJECT, _CODE + "_INVENTORY")
        body = _read(path.parent / name, ref["bytes"])
        require(len(body) == ref["bytes"] and raw_digest(body) == pin, _CODE + "_ORIGINAL", name)
        contents[pin] = body
        (workspace / name).write_bytes(body)
    require({item.name for item in received.iterdir()} == {pin[7:] for pin in files}, _CODE + "_INVENTORY")
    source = workspace / source_name
    source_raw = contents[manifest["proof_source_sha256"]]
    require(source_raw.startswith(f"import {methods[0]}\n".encode()), _CODE + "_SOURCE")
    statements = manifest["statements"]
    roster = {"format": family + "-statements/1", "statements": statements}
    require(contents[manifest["statement_sha256"]] == canonical(roster, _LIMITS), _CODE + "_STATEMENTS")
    for name, pin in statements.items():
        require(contents[pin] + b" :=" in source_raw, _CODE + "_STATEMENTS", name)
    source.write_bytes(source_raw)
    known = {manifest["proof_source_sha256"], manifest["statement_sha256"], *statements.values()}
    if target_transport:
        _check_variational_transport_originals(manifest, contents, source_raw)
    elif target_world:
        _check_target_world_originals(manifest, contents, source_raw)
    else:
        known.add(manifest["reference_selection_sha256"])
        for case in _fields(manifest["cases"], _CASES, _CODE + "_CASES").values():
            references = _fields(case["references"], ("measure", "gradient", "diffusion"), _CODE + "_REFERENCES")
            for role, reference in references.items():
                ref = _fields(reference, ("sha256", "bytes"), _CODE + "_REFERENCES")
                require(type(ref["bytes"]) is int and len(contents[ref["sha256"]]) == ref["bytes"],
                        _CODE + "_REFERENCES", role)
                known.add(ref["sha256"])
    return manifest, raw, source, methods, kind, {pin: contents[pin] for pin in known}


def _run(command, *, cwd, env, budget):
    budget.tick()
    remaining = budget.limits.seconds - (monotonic() - budget.started)
    require(remaining > 0, "TIME_LIMIT")
    try:
        result = run_unmeasured(command, cwd=cwd, environment=env, timeout=remaining)
    except TimeoutExpired as error:
        raise VerificationError("TIME_LIMIT", "Selected proof compiler exceeded the budget") from error
    require_compiler_success(result.returncode, result.stdout + result.stderr, _CODE + "_COMPILER")
    return result


def _environment_file(root, inventory, relative, retain):
    entry = inventory.get(relative, {})
    require(entry.get("type") == "file" and 0 < entry["bytes"] <= _MAX_OBJECT,
            _CODE + "_ENVIRONMENT_FILE", relative)
    raw = _read(root / relative, entry["bytes"])
    require(len(raw) == entry["bytes"] and retain(raw) == entry["sha256"], _CODE + "_ENVIRONMENT_FILE", relative)
    return entry


def _checked_proof(environment, source, methods, manifest, retain, budget, *, wire_format):
    root = environment.root
    approved = environment.manifest
    require(approved["format"] == ENVIRONMENT, _CODE + "_ENVIRONMENT")
    inventory = approved["inventory"]
    compiler_path = approved["compiler"]["relative_path"]
    compiler = root / compiler_path
    project_library = root / "project/.lake/build/lib/lean"
    packages = root / "project/.lake/packages"
    libraries = [project_library, root / "toolchain/lib/lean", *sorted(packages.glob("*/.lake/build/lib/lean"))]
    env = {"PATH": os.pathsep.join((str(compiler.parent), "/usr/bin", "/bin")), "LANG": "C",
           "LEAN_SYSROOT": str(root / "toolchain"), "LEAN_PATH": os.pathsep.join(map(str, libraries))}
    environment.verify(tick=budget.tick)
    version = _run([str(compiler), "--version"], cwd=source.parent, env=env, budget=budget)
    require(version.stdout.strip() == approved["compiler"]["version"], _CODE + "_COMPILER_VERSION")
    method_sources = []
    for module in methods:
        relative = "project/lean/" + module.replace(".", "/") + ".lean"
        _environment_file(root, inventory, relative, retain)
        method_sources.append(root / relative)
    dependencies = set()
    for dependency_source in (source, *method_sources):
        deps = _run([str(compiler), "--deps", str(dependency_source)], cwd=source.parent, env=env, budget=budget)
        dependencies.update(deps.stdout.splitlines())
    modules = {}
    for line in sorted(dependencies):
        path = Path(line)
        matches = [path.relative_to(library) for library in libraries if path.is_relative_to(library)]
        require(path.is_absolute() and path.suffix == ".olean" and len(matches) == 1, _CODE + "_IMPORT_PATH", line)
        module = ".".join(matches[0].with_suffix("").parts)
        require(_MODULE.fullmatch(module) and module not in modules, _CODE + "_IMPORT_PATH", line)
        relative = path.relative_to(root).as_posix()
        entry = _environment_file(root, inventory, relative, retain)
        modules[module] = {"path": relative, "bytes": entry["bytes"], "sha256": entry["sha256"]}
    require(set(methods) <= modules.keys(), _CODE + "_IMPORT_METHOD")
    imports_raw = canonical({
        "format": wire_format + "-imports/1", "proof_environment_sha256": environment.identity, "modules": modules,
    }, _LIMITS)
    output = source.with_suffix(".olean")
    started = int(time())
    checked = _run([str(compiler), *_ARGUMENTS, "-o", output.name, source.name],
                   cwd=source.parent, env=env, budget=budget)
    finished = int(time())
    diagnostic = checked.stdout + checked.stderr
    log_raw = diagnostic.encode("utf-8")
    declarations = (*manifest["required_theorems"], *manifest["statements"])
    reports = Counter(_AXIOM_REPORT.findall(diagnostic))
    require(started <= finished and 0 < len(log_raw) <= _MAX_AUDIT
            and all(result["passed"] and reports[name] == 1
                    for name, result in audit(diagnostic, declarations).items()), _CODE + "_AUDIT")
    require(raw_digest(_read(source, _LIMITS.bytes)) == manifest["proof_source_sha256"], _CODE + "_SOURCE")
    environment.verify(tick=budget.tick)
    compiler_entry = _environment_file(root, inventory, compiler_path, retain)
    return {
        "command": ["lean", *_ARGUMENTS, "-o", "<proof-object>", "<proof-source>"],
        "exit_code": checked.returncode, "started_at": started, "finished_at": finished,
        "proof_source_sha256": manifest["proof_source_sha256"], "statement_sha256": manifest["statement_sha256"],
        "compiler_sha256": compiler_entry["sha256"], "proof_object_sha256": retain(_read(output, _MAX_OBJECT)),
        "import_inventory_sha256": retain(imports_raw), "axiom_log_sha256": retain(log_raw),
    }


def prepare(publication, publication_pin, bundle, environment_pin, revision, origin, reviewer, output, *, seconds):
    require(re.fullmatch(r"[0-9a-f]{40}", revision) and origin and reviewer and origin != reviewer,
            _CODE + "_AUTHORITY")
    require(type(seconds) is int and 0 < seconds <= 3600, _CODE + "_BUDGET")
    budget = Budget(Limits(seconds=seconds))
    publication, bundle, output = (Path(value).absolute() for value in (publication, bundle, output))
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
    output.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-w38-", dir=output.parent) as temporary:
        work = Path(temporary).resolve(strict=True)
        staged = work / "result"
        objects = staged / "objects"
        objects.mkdir(parents=True)
        captured = 0

        def retain(raw):
            nonlocal captured
            pin = raw_digest(raw)
            path = objects / pin[7:]
            if not path.exists():
                captured += len(raw)
                require(captured <= _MAX_RETURN, _CODE + "_RETURN_LIMIT")
                path.write_bytes(raw)
            return pin

        workspace = work / "proof"
        workspace.mkdir()
        manifest, raw, source, methods, kind, originals = _stage_publication(publication, publication_pin, workspace)
        for body in originals.values():
            retain(body)
        retain(raw)
        environment_path = bundle / "manifest.json"
        require(retain(_read(environment_path, MAX_MANIFEST)) == environment_pin, _CODE + "_ENVIRONMENT")
        environment = ProofEnvironment(bundle / "data", environment_path, environment_pin)
        target_world = manifest["producer"] == _WORLD_TASK
        target_transport = manifest["producer"] == _TRANSPORT_TASK
        if target_transport:
            wire_format, scope_fields = _TRANSPORT_RETURN, _TRANSPORT_SCOPE
        elif target_world:
            wire_format, scope_fields = _WORLD_RETURN, _WORLD_SCOPE
        else:
            wire_format, scope_fields = _RETURN, _SCOPE
        proof = _checked_proof(environment, source, methods, manifest, retain, budget, wire_format=wire_format)
        scope = {"publication_sha256": publication_pin, "geolean_revision": revision,
                 "proof_environment_sha256": environment_pin, **{role: manifest[role] for role in scope_fields}}
        handoff = canonical({
            "format": wire_format + "-handoff/1", "task_id": manifest["producer"], "scope": scope,
            "origin_issuer": origin, "review_issuer": reviewer, "proof": proof,
        }, _LIMITS)
        handoff_pin = retain(handoff)
        selection = {"format": wire_format + kind + "-selection/1", "geolean_revision": revision,
                     "publication_sha256": publication_pin, "proof_environment_sha256": environment_pin,
                     "handoff_sha256": handoff_pin}
        if target_transport:
            selection.update(context=manifest["context"], transport=manifest["transport"]["identifier"])
        elif not target_world:
            selection["reference_selection_sha256"] = manifest["reference_selection_sha256"]
        statement = {"format": wire_format + "-origin/1", "handoff_sha256": handoff_pin,
                     "publication_sha256": publication_pin}
        (staged / "selection-fields.json").write_bytes(canonical(selection, _LIMITS))
        (staged / "origin-statement.json").write_bytes(canonical(statement, _LIMITS))
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        staged.rename(output)
    return handoff_pin


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--proof-bundle", required=True, type=Path)
    parser.add_argument("--proof-environment-sha256", required=True)
    parser.add_argument("--geolean-revision", required=True)
    parser.add_argument("--origin-issuer", required=True)
    parser.add_argument("--review-issuer", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=300)
    args = parser.parse_args(argv)
    try:
        pin = prepare(args.publication, args.publication_sha256, args.proof_bundle, args.proof_environment_sha256,
                      args.geolean_revision, args.origin_issuer, args.review_issuer, args.output, seconds=args.seconds)
    except (KeyError, OSError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(pin)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
