#!/usr/bin/env python3
"""List GeoLean-owned implementation tasks and their SciCert handoffs."""

import argparse
from dataclasses import dataclass
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "provenance/scicert-formal-task-handoffs.json"
LEDGER = ROOT / "provenance/scicert-plan/release/work-items.json"
HANDOFF_PREFIX = "GL-"
REQUEST_PREFIX = "PROOF-REQUEST-"


def request_for(artifact_id):
    return REQUEST_PREFIX + artifact_id.removeprefix(HANDOFF_PREFIX)


def binding_inputs(artifact):
    return (request_for(artifact["id"]), *artifact.get("scicert_publication_prerequisites", ()))


@dataclass(frozen=True)
class Task:
    identifier: str
    owner: str
    minutes: int
    depends: tuple[str, ...]
    action: str
    done: str
    external_depends: tuple[str, ...] = ()


def build_register():
    manifest = json.loads(MANIFEST.read_bytes())
    ledger = json.loads(LEDGER.read_bytes())
    requirements = {
        check["id"]: check["requirement"]
        for work in ledger for check in work.get("acceptance_checks", [])
    }
    requirements.update(
        (f"{work['id']}-BASE", work["acceptance"])
        for work in ledger if not work.get("acceptance_checks")
    )
    tasks = {}

    def add(identifier, owner, action, done, depends=(), minutes=20, external_depends=()):
        if not identifier.startswith(HANDOFF_PREFIX) or identifier in tasks:
            raise ValueError(f"Invalid or duplicate GeoLean task: {identifier}")
        tasks[identifier] = Task(identifier, owner, minutes, tuple(depends), action, done,
                                 tuple(external_depends))

    for artifact in manifest["artifacts"]:
        key = artifact["id"]
        owner = f"GeoLean {artifact['package']}"
        source = artifact["geolean_source"]
        scope = artifact["proof_scope"]
        requirements_text = "\n".join(
            f"{check} — {requirements[check]}" for check in artifact["scicert_checks"]
        )
        dependencies = tuple(f"{upstream}-HANDOFF" for upstream in artifact["proof_prerequisites"])
        intake = "GEOLEAN-IN-" + key.removeprefix(HANDOFF_PREFIX)
        runtime = not source.startswith(("lean/", "tests/lean/"))
        if key.startswith("GL-ENV-"):
            implementation = (
                "Prepare one standalone Lake dependency, compiler provenance or bundle-export change. "
                "Use lean-toolchain and lake-manifest.json to bind the exact source and imported libraries."
            )
            command = (
                "Use the locked toolchain and run lake build for the selected targets. Export the compiler "
                "and dependency project with tools/proof_environment.py. Use continuations for build, "
                "export, independently approved restore and fixture replay."
            )
        elif runtime:
            implementation = (
                "Change one verifier-owned library, configuration or replay/audit path for the stated scope. "
                "Keep the actual proof outcome and named audit bound to the selected runtime."
            )
            command = (
                "Run the applicable owned replay or environment check with the scoped fixture "
                "and independently selected compiler and import identity."
            )
        else:
            implementation = (
                "Add or repair one definition, lemma or verifier-owned proof template in the selected Lean module. "
                "Keep the requested target and remaining premises unchanged unless the input contract is revised."
            )
            command = (
                "From the GeoLean root build the chosen Lean target with lake, then invoke "
                "lake env lean on the selected fixture. Capture the named proof and axiom output."
            )

        add(f"{key}-SCOPE", owner,
            f"Select one exact obligation and owning module under {source}. {scope}\n{requirements_text}",
            "A named proposition or proof-runtime obligation, required input contract version, "
            "one editable source path and remaining premises. Identify a missing domain input in the handoff.")
        add(f"{key}-CHANGE-01", owner, f"{implementation} Source starting point {source}.",
            "One focused source change and the next exact subgoal, file or command if further work remains.",
            (f"{key}-SCOPE",), minutes=25)
        add(f"{key}-FIXTURE-POSITIVE", owner,
            "Prepare one fixed valid formal fixture using the scoped exact request. Record independently "
            "derived expected semantics and distinguish fixture inputs from later SciCert scientific inputs.",
            "One versioned proof or runtime fixture and exact expected outcome.",
            (f"{key}-SCOPE",), minutes=25)
        add(f"{key}-FIXTURE-NEGATIVE", owner,
            "Change one field that matters to the obligation, such as input identity, model, theorem target, "
            "premise or approved runtime. Specify the expected rejection or remaining obligation.",
            "One changed fixture and its expected formal result.",
            (f"{key}-SCOPE",), minutes=25)
        add(f"{key}-READY", owner,
            "Inspect the source change and every numbered continuation against the scoped theorem "
            "or runtime requirement. Identify the exact commands and candidate.",
            "Implementation ready for scoped proof replay, or a named blocker for any remaining obligation.",
            (f"{key}-CHANGE-01",), minutes=15)
        add(f"{key}-REPLAY-POSITIVE", owner, command,
            "Actual scoped proof or proof-runtime result with exact compiler, input and object identity.",
            (f"{key}-READY", f"{key}-FIXTURE-POSITIVE", *dependencies), minutes=25)
        add(f"{key}-REPLAY-NEGATIVE", owner,
            "Replay the changed fixture with the same candidate and approved environment. Compare "
            "the actual formal outcome with the failed obligation recorded by the fixture.",
            "One observed rejection or restricted proof result with both request identities.",
            (f"{key}-REPLAY-POSITIVE", f"{key}-FIXTURE-NEGATIVE"), minutes=25)
        add(f"{key}-AUDIT", owner,
            "Compare the compiled statement or runtime result with the requested obligation. Check "
            "named declaration axioms, selected original-source and import identities and residual premises.",
            "An actual, scoped proof and runtime audit. Record any open scientific premise or proof limit.",
            (f"{key}-REPLAY-POSITIVE", f"{key}-REPLAY-NEGATIVE"), minutes=20)
        handoff_prerequisites = [f"{key}-AUDIT"]
        if artifact.get("scicert_request_prerequisites"):
            request, *publications = binding_inputs(artifact)
            binding = f"{key}-BIND-REQUEST"
            publication_text = (
                f" Retrieve the original inputs from {', '.join(publications)} and verify the "
                "file digests against the request's declared producer and artifact roles."
                if publications else ""
            )
            add(binding, owner,
                f"Take the candidate request from SciCert's {request}.{publication_text} Match its version, "
                "original input identities, target, model and upstream receipt roles to the audited proof. "
                "Record its exact statement and remaining premises. If the audit covers a provisional fixture, "
                "record the exact original-input replay or additional proof needed and complete it as a continuation.",
                "A request-to-proof binding with the required original-input result or a named open obligation. "
                "Retain the standalone audit as scoped evidence while the request binding is open.",
                (f"{key}-AUDIT",), minutes=20, external_depends=(request, *publications))
            handoff_prerequisites.append(binding)
        add(f"{key}-HANDOFF", owner,
            f"Publish the versioned formal interface, proof and fixture evidence to SciCert's {intake}. "
            "Include the exact statement and premises, source/objects, environment, observed replay, "
            "audit and limitations. Supply the verified proof inputs for fresh SciCert consumer replay.",
            "A candidate-bound GeoLean artifact ready for SciCert's external input task, or a named proof blocker.",
            handoff_prerequisites, minutes=15)
    return tasks


def continuation(identifier, tasks):
    match = re.fullmatch(r"(.+-(?:CHANGE|BIND-REQUEST))-([0-9]{2})", identifier)
    if match is None:
        return None
    prefix, number = match[1], int(match[2])
    original = tasks.get(f"{prefix}-01") if prefix.endswith("-CHANGE") else tasks.get(prefix)
    if original is None or number < 2:
        return None
    previous = prefix if number == 2 and original.identifier == prefix else f"{prefix}-{number - 1:02d}"
    return Task(identifier, original.owner, 25, (previous,),
                "Apply the one next proof subgoal, source change or original-input replay recorded by the preceding task. "
                "Keep the test command and expected result attached to the source and input revision.",
                "One scoped formal result and the exact continuation or remaining obligation for the parent result.")


def validate(tasks):
    manifest = json.loads(MANIFEST.read_bytes())
    if manifest["formal_execution_owner"] != "geolean" or manifest["system_execution_owner"] != "scicert":
        raise ValueError("Incorrect repository ownership")
    source = ROOT / "provenance/scicert-plan/snapshot.json"
    if manifest["ledger_commit"] != json.loads(source.read_bytes())["source_commit"]:
        raise ValueError("Formal handoff manifest and canonical ledger baseline differ")
    missing = {dep for task in tasks.values() for dep in task.depends if dep not in tasks}
    if missing:
        raise ValueError(f"Missing GeoLean prerequisites: {sorted(missing)}")
    for task in tasks.values():
        if not task.identifier.startswith(HANDOFF_PREFIX) or not 0 < task.minutes < 30:
            raise ValueError(f"Invalid GeoLean task or time estimate: {task.identifier}")
    expected_requests = {}
    publications = set()
    for artifact in manifest["artifacts"]:
        key = artifact["id"]
        if not (ROOT / artifact["geolean_source"]).exists():
            raise ValueError(f"Missing GeoLean implementation path for {key}")
        if not artifact["scicert_checks"] and not artifact["scicert_task_inputs"]:
            raise ValueError(f"Consumer missing for {key}")
        expected = {f"{dep}-HANDOFF" for dep in artifact["proof_prerequisites"]}
        if expected - set(tasks[f"{key}-REPLAY-POSITIVE"].depends):
            raise ValueError(f"Missing formal proof dependency for {key}")
        if f"{key}-AUDIT" not in tasks[f"{key}-HANDOFF"].depends:
            raise ValueError(f"Missing formal audit for {key}")
        publication_ids = set(artifact.get("scicert_publication_prerequisites", ()))
        if bool(publication_ids) != bool(artifact.get("scicert_request_prerequisites")):
            raise ValueError(f"Missing request or original-input publication for {key}")
        if publications & publication_ids:
            raise ValueError(f"Original-input publication assigned to more than one request for {key}")
        publications.update(publication_ids)
        if publication_ids:
            binding = f"{key}-BIND-REQUEST"
            expected_requests[binding] = binding_inputs(artifact)
            if binding not in tasks[f"{key}-HANDOFF"].depends or f"{key}-AUDIT" not in tasks[binding].depends:
                raise ValueError(f"Missing formal request binding or audit for {key}")
    actual_requests = {name: task.external_depends for name, task in tasks.items() if task.external_depends}
    if actual_requests != expected_requests:
        raise ValueError("SciCert request prerequisites differ from the formal handoff manifest")
    tuple(TopologicalSorter({name: task.depends for name, task in tasks.items()}).static_order())


def validate_pair(tasks, scicert_root):
    manifest = MANIFEST.read_bytes()
    if manifest != (scicert_root / "contracts/formal-task-handoffs.json").read_bytes():
        raise ValueError("GeoLean and SciCert handoff manifests differ")

    listing = subprocess.check_output(
        [sys.executable, str(scicert_root / "tools/work_plan.py"), "list"],
        cwd=scicert_root, text=True,
    ).splitlines()
    if not listing or listing[0] != "TASK\tPHASE\tOWNER\tMINUTES\tDEPENDS ON":
        raise ValueError("Unrecognized SciCert task register")

    artifacts = json.loads(manifest)["artifacts"]
    expected_producers = {
        "GEOLEAN-IN-" + artifact["id"].removeprefix(HANDOFF_PREFIX): artifact["id"] + "-HANDOFF"
        for artifact in artifacts
    }
    expected_requests = {
        request_for(artifact["id"]): tuple(artifact["scicert_request_prerequisites"])
        for artifact in artifacts if artifact.get("scicert_request_prerequisites")
    }
    expected_publications = {
        publication: request_for(artifact["id"])
        for artifact in artifacts
        for publication in artifact.get("scicert_publication_prerequisites", ())
    }
    dependencies = {name: (*task.depends, *task.external_depends) for name, task in tasks.items()}
    seen_intakes = set()
    seen_requests = set()
    phases = {}
    for row in listing[1:]:
        name, phase, _, minutes, prerequisites = row.split("\t")
        if name in dependencies or name.startswith(HANDOFF_PREFIX):
            raise ValueError(f"SciCert task conflicts with GeoLean ownership: {name}")
        if not 0 < int(minutes) < 30:
            raise ValueError(f"Invalid SciCert task time estimate: {name}")
        required = () if prerequisites == "—" else tuple(prerequisites.split(", "))
        external = tuple(edge for edge in required if edge.startswith(HANDOFF_PREFIX))
        producer = expected_producers.get(name)
        if external != ((producer,) if producer else ()):
            raise ValueError(f"Incorrect GeoLean prerequisite for SciCert task {name}")
        if producer:
            seen_intakes.add(name)
        if name.startswith(REQUEST_PREFIX):
            if phase != "prepare" or expected_requests.get(name) != required:
                raise ValueError(f"Incorrect SciCert request prerequisites for {name}")
            seen_requests.add(name)
        dependencies[name] = required
        phases[name] = phase

    missing_intakes = expected_producers.keys() - seen_intakes
    if missing_intakes:
        raise ValueError(f"Missing SciCert intake tasks: {sorted(missing_intakes)}")
    missing_requests = expected_requests.keys() - seen_requests
    if missing_requests:
        raise ValueError(f"Missing SciCert request tasks: {sorted(missing_requests)}")
    for request in expected_requests:
        if any(phases.get(name) not in {"prepare", "implement"} for name in dependencies[request]):
            raise ValueError(f"SciCert request {request} depends on candidate validation")
    for publication, request in expected_publications.items():
        if (phases.get(publication) != "validate"
                or not {request, "IMPLEMENTATION-READY"} <= set(dependencies[publication])):
            raise ValueError(f"Incorrect SciCert original-input publication prerequisites for {publication}")
    ledger = json.loads(LEDGER.read_bytes())
    check_runs = {}
    for work in ledger:
        for check in work.get("acceptance_checks", ()):
            check_id = check["id"]
            scenarios = check.get("acceptance_tests", ())
            runs = tuple(
                f"{scenario.get('id', f'{check_id}-T{number:02d}')}-RUN"
                for number, scenario in enumerate(scenarios, start=1)
            )
            check_runs[check_id] = runs or (f"{check_id}-RUN",)
    for artifact in artifacts:
        intake = "GEOLEAN-IN-" + artifact["id"].removeprefix(HANDOFF_PREFIX)
        publications = artifact.get("scicert_publication_prerequisites", ())
        for consumer in artifact["scicert_task_inputs"]:
            if not set(publications) <= set(dependencies.get(consumer, ())):
                raise ValueError(f"SciCert task {consumer} lacks its original-input publication")
        consumers = [
            *artifact["scicert_task_inputs"],
            *(run for check in artifact["scicert_checks"]
              for run in check_runs.get(check, (f"{check}-RUN",))),
        ]
        for consumer in consumers:
            if intake not in dependencies.get(consumer, ()):
                raise ValueError(f"SciCert task {consumer} lacks its prerequisite {intake}")

    missing = {edge for prerequisites in dependencies.values() for edge in prerequisites} - dependencies.keys()
    if missing:
        raise ValueError(f"Unknown prerequisites in combined plan: {sorted(missing)}")
    tuple(TopologicalSorter(dependencies).static_order())
    print(f"Checked {len(dependencies) - len(tasks)} SciCert tasks, {len(expected_requests)} SciCert requests, "
          f"{len(expected_publications)} original-input publications and {len(expected_producers)} GeoLean handoffs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    listing = commands.add_parser("list", help="List GeoLean-owned tasks in prerequisite order")
    listing.add_argument("prefix", nargs="?", default="")
    show = commands.add_parser("show", help="Show the operation and its exit evidence")
    show.add_argument("identifier")
    check = commands.add_parser("check", help="Check ownership, formal prerequisites and handoff identities")
    check.add_argument("--scicert-root", type=Path, help="Also check the combined graph with this SciCert checkout")
    args = parser.parse_args()
    tasks = build_register()
    if args.command == "check":
        validate(tasks)
        if args.scicert_root is not None:
            validate_pair(tasks, args.scicert_root.resolve())
        print(f"Checked {len(tasks)} GeoLean tasks and the formal handoff graph.")
        print(f"Handoff manifest sha256:{hashlib.sha256(MANIFEST.read_bytes()).hexdigest()}")
    elif args.command == "list":
        print("TASK\tOWNER\tMINUTES\tDEPENDS ON")
        order = TopologicalSorter({name: task.depends for name, task in tasks.items()}).static_order()
        for identifier in order:
            if identifier.startswith(args.prefix.upper()):
                task = tasks[identifier]
                prerequisites = ", ".join((*task.depends, *task.external_depends)) or "—"
                print(f"{identifier}\t{task.owner}\t{task.minutes}\t{prerequisites}")
    else:
        identifier = args.identifier.upper()
        task = tasks.get(identifier) or continuation(identifier, tasks)
        if task is None:
            parser.error(f"Unknown GeoLean task {identifier}. Use list to find an owned task.")
        print(f"{task.identifier} | {task.owner} | {task.minutes} minutes")
        print(f"Depends on\n{', '.join(task.depends) or 'None'}")
        if task.external_depends:
            print(f"Depends on (SciCert)\n{', '.join(task.external_depends)}")
        print(f"Execute\n{task.action}")
        print(f"Exit evidence\n{task.done}")


if __name__ == "__main__":
    main()
