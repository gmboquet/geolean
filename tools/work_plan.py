#!/usr/bin/env python3
"""Read the GeoLean implementation task register and validate its dependencies."""

import argparse
from dataclasses import dataclass, replace
from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SNAPSHOT = ROOT / "provenance/scicert-plan"
INSTALLED = "CANDIDATE-INSTALLED"
E2E_BRANCHES = {
    "solver_fem": ("W42-E2E01", ()),
    "coupled_dynamics": ("W43-E2E01", ("solver_fem",)),
    "chronology": ("W46-E2E01", ("coupled_dynamics",)),
    "fossil_likelihood": ("W46-E2E01", ("chronology",)),
    "forward_uq": ("W45-E2E01", ("coupled_dynamics", "chronology")),
    "inverse_uq": ("W45-E2E01", ("coupled_dynamics", "fossil_likelihood")),
    "identification": ("W47-E2E01", ("forward_uq", "inverse_uq")),
    "statistical_coverage": ("W44-E2E01", ("forward_uq", "inverse_uq", "identification")),
}


def branch_key(branch):
    return f"E2E-{branch.upper().replace('_', '-')}"


@dataclass(frozen=True)
class Task:
    identifier: str
    owner: str
    minutes: int
    depends: tuple[str, ...]
    action: str
    done: str
    sources: tuple[str, ...] = ()


def load(relative):
    return json.loads((SNAPSHOT / relative).read_bytes())


def build_register():
    tasks = {}
    work = {row["id"]: row for row in load("release/work-items.json")}
    checks = {check["id"] for row in work.values() for check in row.get("acceptance_checks", [])}

    def add(identifier, owner, action, done, depends=(), minutes=20, sources=()):
        if identifier in tasks:
            raise ValueError(f"Duplicate task: {identifier}")
        tasks[identifier] = Task(identifier, owner, minutes, tuple(depends), action, done, tuple(sources))

    def attach(identifier, dependencies):
        task = tasks[identifier]
        tasks[identifier] = replace(task, depends=(*task.depends, *dependencies))

    def proof_check(key, row, check):
        parent = row["id"]
        owner = row["parallel_package"]
        requirement = check["requirement"]
        catalog = ("provenance/scicert-plan/release/work-items.json", "docs/work-plan/packages.md")
        add(f"{key}-SCOPE", owner,
            f"Read {key} and identify the proposition or integration claim. Copy its exact inputs, "
            f"required premises and outcome into the existing {parent} handoff. "
            f"Canonical requirement: {requirement}",
            "One identified proof or consumer obligation, its source/target identity and named unknowns. "
            "If it is a consumer or external obligation, identify the owner and exact evidence GeoLean supplies.",
            (f"{parent}-SCOPE",), sources=catalog)
        add(f"{key}-BASELINE", owner,
            f"Select one existing evidence artifact or test for {key}. Reproduce its proof or consumer "
            f"result using its recorded command. Work-level reference command: {row['verification_command']}",
            "One command, revision, proof environment and observed outcome, or a precise missing "
            "input. The command may cover a wider work item, so record the actual verified scope.",
            (f"{key}-SCOPE",), sources=catalog)
        add(f"{key}-CHANGE-01", owner,
            f"Open the smallest source/witness/test file identified by {key}-BASELINE. Make one change "
            "that advances its named proposition or consumer boundary. Compile the changed Lean file "
            "with its pinned imports or run only the selected consumer test. If the baseline already "
            "satisfies this exact obligation, record why and identify its evidence instead.",
            "One tested change or one exact existing result. Record any remaining subgoal, next file, "
            "command, and expected observation for a numbered continuation.",
            (f"{key}-BASELINE",), minutes=25, sources=catalog)
        add(f"{key}-READY", owner,
            f"Review the completed {key}-CHANGE sequence together with its work package procedure. "
            "Compare the implementation to the required proposition and exact source/consumer bindings.",
            "Candidate ready for the named scenarios, with its supported scope recorded. Leave this "
            "task open while a required theorem, fixture, consumer action or earlier change is unresolved.",
            (f"{key}-CHANGE-01",), minutes=15, sources=catalog)

        run_ids = []
        scenarios = check.get("acceptance_tests", [])
        for index, scenario in enumerate(scenarios, start=1):
            ident = scenario.get("id", f"{key}-T{index:02d}")
            files = ", ".join(check.get("planned_test_files", [])) or "the check's existing consumer suite"
            add(f"{ident}-FIXTURE", owner,
                f"Prepare one {scenario['kind']} input in {files}. Use the scenario below with "
                "original fixture bytes and compute its expected result independently where required. "
                f"Scenario: {scenario['scenario']}",
                f"One reproducible fixture with expected result: {scenario['expected']}",
                (f"{key}-SCOPE",), minutes=25, sources=catalog)
            add(f"{ident}-RUN", owner,
                f"Invoke only the installed API/CLI entry point or test selected by {ident}-FIXTURE. "
                "Record toolchain/environment and candidate identities, the command, observed "
                f"result, and reference agreement. Compare with: {scenario['expected']}",
                "Actual result and candidate-bound proof or explicit unsuccessful outcome. "
                "A missing fixture, unexpected result, or skipped native replay leaves acceptance open.",
                (f"{ident}-FIXTURE", f"{key}-READY"), minutes=20, sources=catalog)
            run_ids.append(f"{ident}-RUN")
        if not run_ids:
            ident = f"{key}-RUN"
            add(ident, owner,
                f"Select one executable control that distinguishes {key} from false acceptance. "
                f"Check requirement: {requirement} "
                f"Start from this ledger command and narrow to the relevant fixture: {row['verification_command']}",
                "Command plus observed result and evidence for the stated control. Create further "
                "numbered runs when multiple independent controls are required.",
                (f"{key}-READY",), minutes=25, sources=catalog)
            run_ids.append(ident)
        add(f"{key}-AUDIT", owner,
            "Inspect the produced proof objects, named axiom reports, original input identities and "
            "approved dependency manifest. For evidence supplied by a SciCert owner, verify that "
            "the installed consumer reports the accurate formal, empirical or qualification scope.",
            "Named soundness, scope and exact-runtime records tied to the tested candidate, "
            "with any unresolved obligations retained.",
            run_ids, minutes=20, sources=catalog)
        requirements = [
            f"{dependency}-HANDOFF" if dependency in checks else f"{dependency}-CLOSE"
            for dependency in check.get("depends_on", [])
        ]
        add(f"{key}-HANDOFF", owner,
            "Transfer the source, exact request and theorem, remaining premises, evidence digests, "
            "commands and observed outcomes to the named SciCert consumer. Compare every cited "
            "prerequisite's candidate and supported scope with this result.",
            "The formal evidence, mismatch or outstanding obligation is recorded. The consumer "
            "can rerun the check or identify precisely why it remains open.",
            (f"{key}-AUDIT", *requirements), minutes=15, sources=catalog)

    for ident, row in work.items():
        package = row["parallel_package"]
        assignment = f"provenance/scicert-plan/docs/work-packages/{package[-2:]}.md"
        add(f"{ident}-SCOPE", package,
            f"Open {ident} ({row['title']}) in the pinned ledger and its package. Map its inputs, "
            "named checks and remaining work to the GeoLean source paths in that package plan. "
            "Identify which results are formal proofs and which require a SciCert or external owner.",
            "A one-item inventory that names the input/reference, first editable file and "
            "consumer for each obligation. Open a continuation for unresolved items.",
            minutes=20, sources=(assignment, "docs/work-plan/packages.md"))
        entries = row.get("acceptance_checks") or [{
            "id": f"{ident}-BASE",
            "requirement": row["acceptance"],
        }]
        for check in entries:
            proof_check(check["id"], row, check)
        step_results = []
        plan_sources = (assignment, "docs/work-plan/packages.md",
                        "provenance/scicert-plan/release/work-items.json")
        for number, step in enumerate(row.get("execution_steps", []), start=1):
            key = f"{ident}-STEP-{number:02d}-EXECUTE"
            add(key, package,
                f"Advance one exact input, proof or consumer artifact from this ledger step. {step} "
                "Name the check, file, command and one expected observation before starting.",
                "Exact observed output and remaining scope. Record each unresolved part "
                "as a continuation or explicit external dependency.",
                (f"{ident}-SCOPE",), minutes=25, sources=plan_sources)
            step_results.append(key)
        for number, negative in enumerate(row.get("negative_cases", []), start=1):
            key = f"{ident}-NEG-{number:02d}"
            add(f"{key}-FIXTURE", package,
                f"Prepare one work-level adverse input for {ident}: {negative} "
                "Record which check implementation and editable file it exercises.",
                "Original positive input, isolated change, and exact expected rejection or retained scope.",
                (f"{ident}-SCOPE",), minutes=25, sources=plan_sources)
            add(f"{key}-RUN", package,
                "Retrieve the selected check's READY evidence and invoke its recorded command on "
                "this adverse input. Compare observed outcome with the fixture expectation.",
                "One observable adverse result under the correct candidate, or the named blocked dependency.",
                (f"{key}-FIXTURE",), minutes=25, sources=plan_sources)
            step_results.append(f"{key}-RUN")
        add(f"{ident}-CLOSE", package,
            f"Read all {ident} handoffs and compare them with the work-level acceptance and "
            "follow-through in the ledger. Verify uncovered work and external scientific "
            "dependencies are explicitly recorded.",
            "One status for the GeoLean contribution to this item. Record the exact consumer "
            "and evidence. SciCert retains its own qualification decision.",
            (*(f"{entry['id']}-HANDOFF" for entry in entries), *step_results,
             *(f"{dependency}-CLOSE" for dependency in row["depends_on"])),
            minutes=20, sources=(assignment, "provenance/scicert-plan/release/work-items.json"))

    pilots = load("contracts/pilot-support.json")
    pilot_graphs = []
    pilot_capacity = []
    pilot_fresh_runs = []
    extra_delivery_checks = {
        "WILDFIRE": "W52-PIL03", "HAB": "W52-PIL04",
        "RIVER_FORMATION": "W52-PIL05", "RESERVOIR_FORMATION": "W52-PIL06",
    }
    for case in pilots["cases"]:
        case_id = case["id"]
        path = ("docs/work-plan/pilots.md", "provenance/scicert-plan/contracts/pilot-support.json")
        charter = case["capability_delivery"]["planned_support_charter"]
        adoption = f"PILOT-{case_id}-CHARTER"
        data = f"CASE-{case_id}-DATA"
        producer = f"CASE-{case_id}-PRODUCER"
        delivery = f"CASE-{case_id}-DELIVERY"
        add(adoption, f"{data}/PP07/PP08",
            f"Obtain the current domain and registry decisions for {charter}. Record the adopted signed "
            "scope, useful thresholds, supported input envelope and independent partition plan.",
            "Exact charter identity and adoption record, or the named pending domain/registry decision.",
            (f"DISPATCH-{data}-START",), minutes=20, sources=path)
        attach("W52-PIL01-HANDOFF", (adoption,))
        attach("W40-PIL02-HANDOFF", (adoption,))
        case_handoffs = []
        for index, regime in enumerate(case["required_regimes"], start=1):
            key = f"PILOT-{case_id}-R{index:02d}"
            add(f"{key}-MAP", data,
                f"In the {case_id} section of the pilot plan, select the cell {regime}. "
                f"Record the adopted target, declared model family, support, risk and error limits "
                f"from the case contract and {charter}. Identify the smallest unchecked theorem.",
                "One regime row with exact model/input and candidate obligation or an explicitly "
                "missing external adoption decision.", sources=path)
            add(f"{key}-INPUT", data,
                f"Locate one independently prepared, permitted {regime} input and its reference. "
                "Record source and calibration digests, partition and measurement support.",
                "One verifiable input/reference pair or a named data-owner blocker.",
                (f"{key}-MAP",), sources=path)
            add(f"{key}-WITNESS", producer,
                f"Run a single selected producer step for {regime} on that input. Record executable, "
                "command, input, raw output and witness digests.",
                "One original output/witness pair or pending execution record with exact run command.",
                (f"{key}-INPUT",), minutes=25, sources=path)
            add(f"{key}-PERTURB", producer,
                "Change one declared producer input and rerun the same scoped command. "
                "Retain the changed input and output for the stale-witness and source-binding controls.",
                "One changed output/witness or exact pending command.",
                (f"{key}-WITNESS",), minutes=25, sources=path)
            add(f"{key}-BIND", delivery,
                "Connect one regime proof node to the exact source, model, witness, requested "
                "target and upstream proof roots using the regime action in the pilot plan. "
                "Open a numbered continuation for each remaining node or composition check.",
                "One bound, audited node and the list of still-open nodes. All required "
                "continuations must be accounted for before the scenario runs.",
                (f"{key}-WITNESS", "W48-PIL01-SCOPE"), minutes=25, sources=path)
            add(f"{key}-READY", delivery,
                "Reconcile the proof-node continuations with the adopted regime and its native closure. "
                "Check that every required node and edge has audited original-input evidence.",
                "Exact regime graph and scope ready to replay. Record the unmet obligation if closure is open.",
                (f"{key}-BIND", adoption), minutes=20, sources=path)
            add(f"{key}-NATIVE", delivery,
                "Replay the closed native proof graph through the installed candidate for this regime.",
                "Observed graph result with input, environment, node and edge identities.",
                (f"{key}-READY", INSTALLED), minutes=25, sources=path)
            pilot_graphs.append(f"{key}-NATIVE")
            add(f"{key}-COLD", f"{delivery}/PP09",
                "Measure one cold replay on the adopted representative workload under its resource limits.",
                "Run identity and observed time/memory, proof outcomes and applicable limits.",
                (f"{key}-NATIVE",), minutes=25, sources=path)
            add(f"{key}-WARM", f"{delivery}/PP09",
                "Measure the same representative workload with the eligible warm cache. "
                "Verify a fresh per-input kernel check and record differences.",
                "Comparable measured warm run tied to the cold result and the same candidate.",
                (f"{key}-COLD",), minutes=25, sources=path)
            pilot_capacity.append(f"{key}-WARM")
            controls = {
                "POSITIVE": case["positive_acceptance"],
                "NEGATIVE": case["negative_acceptance"],
                "REFERENCE": case["independent_reference"],
            }
            for kind, requirement in controls.items():
                add(f"{key}-{kind}", delivery,
                    f"Execute one {kind.lower()} control on the installed {regime} graph. "
                    f"Use the case-specific requirement: {requirement}",
                    "One command and observed verdict against the independent expectation "
                    "on the exact candidate, with untested nodes still named.",
                    (f"{key}-NATIVE", f"{key}-PERTURB") if kind == "NEGATIVE" else (f"{key}-NATIVE",),
                    minutes=25, sources=path)
            add(f"{key}-HANDOFF", delivery,
                f"Attach the {regime} executions and limits to the case suite "
                f"{case['planned_acceptance_suite']} and give PP10 the consumer input. "
                "Check the same candidate and source dependencies across all controls.",
                "One candid regime ledger row. Missing successful reproduction, fresh input "
                "or mandatory evidence keeps the applicable requirement open.",
                tuple(f"{key}-{kind}" for kind in controls), minutes=15, sources=path)

            case_handoffs.append(f"{key}-HANDOFF")
        if case_id in extra_delivery_checks:
            attach(f"{extra_delivery_checks[case_id]}-HANDOFF", case_handoffs)

        fresh = f"PILOT-{case_id}-FRESH"
        add(f"{fresh}-INPUT", data,
            f"Select one permitted unused independent input for a required {case_id} regime. "
            "Record the exact selected regime handoff ID, fresh-input provenance, and comparison target.",
            "Independent fresh input and its selected regime binding under the frozen charter.",
            (adoption,), minutes=20, sources=path)
        add(f"{fresh}-RUN", delivery,
            "Retrieve the selected regime handoff recorded by the input task. Run the full installed "
            "workflow from the fresh original input under frozen criteria and the approved host.",
            "One current fresh-input trial with actual producer, formal, statistical and empirical "
            "results. An absent regime handoff or missing layer leaves the fresh-input result open.",
            (f"{fresh}-INPUT", INSTALLED, "W48-PIL02-READY"), minutes=25, sources=path)
        pilot_fresh_runs.append(f"{fresh}-RUN")

    link_runs = []
    for link in pilots["cross_pilot_links"]:
        key = link["id"]
        path = ("docs/work-plan/pilots.md",)
        add(f"{key}-MAP", "PP01/PP04",
            f"Select the relevant cells in {', '.join(link['from'])} and {', '.join(link['to'])}. "
            f"Declare both endpoint identities and the shared support/error terms: {link['interface']}",
            "Named upstream and downstream cell IDs and a transfer proof obligation.",
            sources=path)
        add(f"{key}-INPUTS", "PP01/PP04",
            "List the exact selected upstream and downstream regime NATIVE task IDs, their root "
            "digests and support as recorded by MAP. Retrieve those run records before binding the edge.",
            "One endpoint evidence inventory. Any selected but unavailable native result remains a blocker.",
            (f"{key}-MAP", *(f"PILOT-{case}-CHARTER" for case in dict.fromkeys([*link["from"], *link["to"]]))),
            minutes=20, sources=path)
        add(f"{key}-BIND", "PP02/PP04",
            "Use the selected cells' witness and proof handoffs recorded by INPUTS. Connect one "
            "actual transfer edge with checked version, scale, mass/error and shared uncertainty. "
            "Record a continuation for each remaining edge.",
            "Edge root and source/target identities, or the exact upstream cell that still blocks it.",
            (f"{key}-INPUTS",), minutes=25, sources=path)
        add(f"{key}-RUN", "PP02/PP10",
            f"Run the installed graph once with a changed upstream input. {link['test']}",
            "Observed downstream change and stale-edge rejection, with exact proof identities.",
            (f"{key}-BIND", INSTALLED), minutes=25, sources=path)
        link_runs.append(f"{key}-RUN")
    attach("W48-PIL01-HANDOFF", (*pilot_graphs, *link_runs))
    attach("W50-PIL01-HANDOFF", pilot_capacity)
    attach("W53-PIL02-HANDOFF", pilot_fresh_runs)

    e2e = load("contracts/e2e-demonstration.json")
    for branch in e2e["native_closure_requirements"]["required_branches"]:
        check, upstream = E2E_BRANCHES[branch]
        owner = work[check[:3]]["parallel_package"]
        key = branch_key(branch)
        run_dependencies = [f"{key}-MAP", f"{check}-READY", INSTALLED, "W52-E2E01-HANDOFF",
                            "W51-E2E01-HANDOFF", *(f"{branch_key(name)}-RUN" for name in upstream)]
        if branch == "statistical_coverage":
            run_dependencies.append("W49-E2E01-HANDOFF")
        path = ("docs/work-plan/tracks.md",)
        add(f"{key}-MAP", owner,
            f"Read the {branch} row in the controlled study plan. Pick one actual "
            "source request and identify upstream receipt digests and the required theorem root.",
            "One branch evidence row ready for candidate-bound replay.",
            (f"{check}-SCOPE",), sources=path)
        add(f"{key}-RUN", owner,
            f"Run the {branch} proof from the exact candidate on one original request.",
            "Branch proof/environment/root digests, command, observed result, limits and installed consumer fixture.",
            run_dependencies, minutes=25, sources=path)
        add(f"{key}-MUTATE", owner,
            "Use one changed original input or stale upstream root from the study track's control "
            "column and run the installed consumer on the same candidate.",
            "Observed rejection or scoped partial result with both original and changed identities.",
            (f"{key}-RUN",), minutes=25, sources=path)
    repair_sources = ("docs/work-plan/tracks.md", "provenance/scicert-plan/contracts/pilot-support.json")
    repair = pilots["capability_acceptance"]["completion_engine"]["repair_plan"]
    for stage in repair["stages"]:
        key = stage["id"]
        add(f"{key}-SCOPE", "PP10/PP02", f"Read the exact {key} assignment and select one declared "
            f"input, owned source file and acceptance fixture. Deliverable: {stage['deliverable']}",
            "A named file, typed evidence or regression input, and one implementable change.",
            ("W55-PIL02-SCOPE",), sources=repair_sources)
        add(f"{key}-CHANGE-01", "PP10/PP02",
            "Implement one scoped change in the existing semantic acceptance suite. Keep its "
            "validator/candidate boundary visible. Record the next change if the whole stage is open.",
            "A focused source or regression change and local test result.",
            (f"{key}-SCOPE", *(f"{dep}-HANDOFF" for dep in stage["consumes"])),
            minutes=25, sources=repair_sources)
        add(f"{key}-RUN", "PP10/PP02",
            f"Execute the scheduled control after the required changes. Canonical exit: {stage['exit']}",
            "One observed acceptance result with its exact fixture and candidate. Add separate "
            "runs for remaining required cases and attach them to the stage handoff.",
            (f"{key}-CHANGE-01",), minutes=25, sources=repair_sources)
        add(f"{key}-HANDOFF", "PP10",
            "Verify all stage outputs and required controls in the existing handoff and transfer "
            "the exact result to the next stage.",
            "Stage result with candidate, consumed evidence and explicit remaining blockers.",
            (f"{key}-RUN",), minutes=15, sources=repair_sources)
    repair_runs = []
    for test in repair["regression_matrix"]:
        ident = test["id"]
        add(f"{ident}-FIXTURE", "PP10/PP02",
            f"Prepare this semantic acceptance control in the pinned planned suite. {test['scenario']}",
            f"Input fixture and expected outcome. {test['expected']}",
            ("W55-PIL02-SCOPE",), minutes=20, sources=repair_sources)
        add(f"{ident}-RUN", "PP10",
            f"Run the installed public acceptance entry point for {ident}. Check the exact expected result: "
            f"{test['expected']}",
            "Recorded invocation and exact candidate, result, exit and on-disk report state.",
            (f"{ident}-FIXTURE", "AR05-HANDOFF", INSTALLED), minutes=25, sources=repair_sources)
        repair_runs.append(f"{ident}-RUN")
    attach("W55-PIL02-HANDOFF", repair_runs)

    dispatch_path = "release/parallel-work-packages.json"
    dispatch = load(dispatch_path)
    for group in ("pilot_task_dispatch", "language_task_dispatch"):
        for record in dispatch[group]["tasks"]:
            name = record["id"]
            add(f"DISPATCH-{name}-START", record["owner_package"],
                f"Read {name} and select one original obligation in its reserved files. "
                f"Original assignment: {record['task']} "
                f"Consume when ready: {', '.join(record['consumes_when_available']) or 'none'}.",
                "One owned input, write path, consumer and next narrow task, or a named missing asset.",
                sources=(f"provenance/scicert-plan/{dispatch_path}", "docs/work-plan/execution.md"))

    dispatch_sources = ("docs/work-plan/execution.md", f"provenance/scicert-plan/{dispatch_path}")
    add("INT-G00", "PP08/PP09/PP10",
        "Record the clean tracked source and authorized proof baseline. Retain the existing "
        "R01 mutation controls, R02 measured evidence and exact unresolved results.",
        "Common checkpoint identity, available evidence, and recorded open outcomes.",
        minutes=20, sources=dispatch_sources)
    for interface in dispatch["interfaces"]:
        ident = interface["id"]
        add(f"{ident}-DRAFT", interface["owner"],
            f"Write an exact version and a small independently checkable input/output example "
            f"to {interface['handoff']}. Interface requirement: {interface['contract']}",
            "Pinned draft contract and consumer fixture, with unresolved choices named.",
            minutes=25, sources=dispatch_sources)
    for package in dispatch["packages"]:
        owner = package["id"]
        ident = package["publishes_interface"]
        inputs = package["input_interfaces"]
        add(f"{ident}-AGREE", owner,
            f"Review {ident} against the input-interface drafts {', '.join(inputs) or 'for this package'}. "
            "Replay one canonical consumer fixture and agree exact versions with the affected owners.",
            "Owned and consumed interface versions and fixture replay, or one explicit open compatibility decision.",
            ("INT-G00", f"{ident}-DRAFT", *(f"{item}-DRAFT" for item in inputs)),
            minutes=25, sources=dispatch_sources)
    add("INT-G01", "PP10",
        "Review agreement on the ten versioned claim, proof and runtime interfaces. "
        "Record any incompatible or provisional result against the pinned G01 definition.",
        "Resolved interface inventory and exact consumer fixtures for installed integration.",
        ("INT-G00", *(f"{entry['id']}-AGREE" for entry in dispatch["interfaces"])),
        minutes=20, sources=dispatch_sources)
    add("INT-G02", "PP02/PP10",
        "Compare the installed composed PDE/integral, numerical bound, continuous-law mean, "
        "unit reading and report with the independent reference. Use the pinned G02 exit conditions.",
        "One composed proof path with exact inputs, claims, premises and negative controls.",
        ("INT-G01", INSTALLED, "W38-A05-HANDOFF", "W41-A01-HANDOFF", "W42-A03-HANDOFF",
         "W44-A01-HANDOFF", "W48-A05-HANDOFF"),
        minutes=25, sources=dispatch_sources)
    add("INT-G03", "PP10",
        "Reconcile the G03 profile and conformance matrix with the exact installed candidate. "
        "Inspect Dynamics/UQ/validation, runtime and actual producer handoffs for missing scope.",
        "All required profile and conformance outcomes or their specific remaining blockers.",
        ("INT-G02", *(f"W{number:02d}-CLOSE" for number in range(38, 52))),
        minutes=25, sources=dispatch_sources)

    procedure = ("docs/work-plan/execution.md", "docs/proof-environment.md")
    approved_hosts = []
    for platform in ("LINUX", "MACOS"):
        key = f"BUILD-{platform}"
        add(f"{key}-LOCK", "PP09",
            f"On a fresh {platform} checkout run git rev-parse HEAD, git status --short, "
            "lake --version and lean --version. Compare compiler and lake-manifest pins.",
            "Recorded clean source, runtime versions and exact dependency identities.", sources=procedure)
        add(f"{key}-CACHE", "PP09", "Run lake exe cache get with the pinned dependency graph. Record "
            "dependency and ProofWidgets output. If a dependency fails, isolate that single failure.",
            "Pinned dependency install log or exact blocked dependency.",
            (f"{key}-LOCK",), minutes=25, sources=procedure)
        add(f"{key}-COMPILE", "PP09", "Start lake build. Record command, dependency tree, and the "
            "first failing module if there is one. Schedule a continuation to retrieve a long run.",
            "Supported build succeeds or has a single logged failure to triage.",
            (f"{key}-CACHE",), minutes=25, sources=procedure)
        add(f"{key}-FIXTURES", "PP09", "Run python3 tools/check_lean.py using the successful build "
            "and inspect the expected accepted, rejected and named audit results.",
            "Proof fixtures and named audit output tied to the source/environment identity.",
            (f"{key}-COMPILE",), minutes=25, sources=procedure)
        add(f"{key}-PYTHON", "PP09", "Run python3 -m pytest -q in the same pinned project checkout.",
            "Observed process/cache/environment test results.",
            (f"{key}-LOCK",), sources=procedure)
        add(f"{key}-EXPORT", "PP09", "Run tools/proof_environment.py export with the actual compiler "
            "path and a bundle destination outside the dependency project.",
            "Exact proof-environment bundle and manifest digest.",
            (f"{key}-COMPILE",), minutes=25, sources=procedure)
        add(f"{key}-APPROVAL", "PP09",
            "Have the independent host owner inspect the manifest, select the approved digest "
            "and record it in host configuration under the existing protocol.",
            "Independently recorded approval or the named approving owner and unresolved condition.",
            (f"{key}-EXPORT",), sources=procedure)
        add(f"{key}-VERIFY", "PP09",
            "Use tools/proof_environment.py verify with the approved digest on an independent host "
            "whose OS and architecture match the exported manifest.",
            "Observed verification with candidate, platform and independent manifest digest.",
            (f"{key}-APPROVAL",), sources=procedure)
        add(f"{key}-RESTORE", "PP09",
            "Use tools/proof_environment.py restore with the same host-pinned digest and a fresh destination.",
            "Restored project and exact manifest identity.",
            (f"{key}-VERIFY",), minutes=25, sources=procedure)
        add(f"{key}-REPLAY", "PP09",
            "Replay one scoped proof with the restored environment, network denied, and the "
            "second host's independent approval selected.",
            "Installed native result with source, toolchain and approved environment identities.",
            (f"{key}-RESTORE", f"{key}-FIXTURES", f"{key}-PYTHON"), minutes=25, sources=procedure)
        approved_hosts.append(f"{key}-REPLAY")
    attach("W50-A02-HANDOFF", approved_hosts)

    compatibility = ("docs/work-plan/execution.md",
                     "provenance/scicert-plan/release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json")
    add("COMPAT-SCOPE", "PP02/PP09",
        "Compare the pinned SciCert import and receipt identities to the standalone GeoLean "
        "module layout. Record how the first shipped root will be resolved and audited.",
        "A reviewed mapping for the selected proof route and its original receipt format.",
        ("W48-A01-SCOPE",), sources=compatibility)
    add("COMPAT-BUILD", "PP02/PP10",
        "Build one clean SciCert wheel from exact source with the selected GeoLean proof path. "
        "Record both revisions and use the isolated installed location for replay.",
        "Wheel digest, clean environment and selected proof-library identity.",
        ("COMPAT-SCOPE",), minutes=25, sources=compatibility)
    baseline = load("release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json")
    add("COMPAT-HOST", "PP09",
        "Record the current host-selected Lean executable, manifest, runtime root and independent digest. "
        "Verify the selected environment with its format-matching verifier.",
        "Approved environment record for the installed candidate, or a named missing host decision.",
        ("COMPAT-SCOPE",), sources=compatibility)
    add(INSTALLED, "PP02/PP09/PP10",
        "Install the exact wheel in an isolated environment. Record wheel and source digests, "
        "verify the selected host binding, and invoke the installed checker version entry point.",
        "One candidate/install/approved-host record for downstream tests. Repeat this task "
        "for a changed candidate instead of combining results across builds.",
        ("COMPAT-BUILD", "COMPAT-HOST"), minutes=25, sources=compatibility)
    compatibility_runs = []
    for number, case in enumerate(baseline["cases"], start=1):
        ident = f"COMPAT-BOUNDED-{number:02d}"
        add(ident, "PP02",
            f"Replay {case['case']} with its original source digest {case['source_sha256']} "
            "using the installed consumer and independently recorded expected execution and trace.",
            "Exact installed proof receipt or explicit observed scope/failure for the original case.",
            (INSTALLED,), minutes=25, sources=compatibility)
        compatibility_runs.append(ident)
    add("COMPAT-LEGACY", "PP02",
        "Replay one frozen historical receipt through the intended supported legacy route and "
        "compare the resolved assumptions, namespace, wire meaning and source identity.",
        "One approved historical replay result and exact compatibility scope.",
        (INSTALLED,), minutes=25, sources=compatibility)
    attach("W48-A01-HANDOFF", (*compatibility_runs, "COMPAT-LEGACY"))

    def coverage_controls(key, item, owner, paths, label):
        add(f"{key}-SCOPE", owner,
            f"Locate {item['id']} in {label}. Record its request and proof scope, independent "
            "reference and exact artifact endpoints before preparing the controls.",
            "One scoped assertion and original/adopted source binding.", sources=paths)
        run_ids = []
        for suffix, field in (("POSITIVE", "positive"), ("NEGATIVE", "negative"),
                              ("REFERENCE", "independent_reference")):
            if field not in item:
                continue
            add(f"{key}-{suffix}-FIXTURE", owner,
                f"Prepare one {suffix.lower()} fixture for this binding. {item[field]}",
                "One original input and expected result, or an exact missing reference.",
                (f"{key}-SCOPE",), minutes=25, sources=paths)
            add(f"{key}-{suffix}-RUN", owner,
                f"Run the prepared {suffix.lower()} fixture through the installed consumer "
                "and compare its output with the expectation.",
                "One source-bound installed result or a precise failure/blocked input.",
                (f"{key}-{suffix}-FIXTURE", INSTALLED), minutes=25, sources=paths)
            run_ids.append(f"{key}-{suffix}-RUN")
        return run_ids

    language_path = "specification/scientific-language-conformance.json"
    contract_sources = ("docs/work-plan/tracks.md", f"provenance/scicert-plan/{language_path}")
    language = load(language_path)
    scl_runs = []
    for record in language["requirements"]:
        referents = ", ".join(record["acceptance_checks"])
        add(f"{record['id']}-MAP", "/".join(record["owner_packages"]),
            f"Map the exact language requirement to one typed interface, Lean obligation "
            f"or consumer control. Read {record['opening_requirement']} "
            f"Reconcile the mapping with {referents} and its conformance cases.",
            "One contract-to-proof or contract-to-consumer entry with an exact target and claim scope.",
            (f"{check}-SCOPE" for check in record["acceptance_checks"]), sources=contract_sources)
    for case in language["conformance_cases"]:
        owner = "/".join(case["owner_packages"])
        scl_runs.extend(coverage_controls(case["id"], case, owner, contract_sources, "language conformance"))
        attach(f"{case['id']}-SCOPE", (f"{ident}-MAP" for ident in case["requirements"]))

    solution_path = "specification/scientific-solution-coverage.json"
    solution_sources = ("docs/work-plan/tracks.md", f"provenance/scicert-plan/{solution_path}")
    solution = load(solution_path)
    for aspect in solution["verification_aspects"]:
        add(f"ASPECT-{aspect['id']}-MAP", aspect["owner_package"],
            f"Define the exact applicability test for {aspect['title']}. "
            f"Canonical trigger: {aspect['applicability_trigger']} "
            "Map one admitted claim to required evidence and record how an open premise is represented.",
            "A claim-specific applicability example or a missing owner decision.", sources=solution_sources)
    for group in ("routes", "mechanism_controls", "cross_route_controls",
                  "application_controls", "frontier_controls"):
        for case in solution[group]:
            key = f"SOLUTION-{case['id']}"
            scl_runs.extend(coverage_controls(key, case, case.get("owner_package", "PP10"),
                                              solution_sources, group))
            attach(f"{key}-SCOPE", (
                *(f"{ident}-MAP" for ident in dict.fromkeys(case.get("requirements", case.get("specification_requirements", [])))),
                *(f"ASPECT-{aspect}-MAP" for aspect in case.get("aspect_matrix", {})),
            ))

    cross_path = "specification/scientific-language-cross-science.json"
    cross_sources = ("docs/work-plan/tracks.md", f"provenance/scicert-plan/{cross_path}")
    for case in load(cross_path)["cases"]:
        key = f"CROSS-{case['id']}"
        add(f"{key}-SCOPE", "PP10",
            f"Read the case for {case['id']}. Establish the adopted target and required independent "
            f"input and proof scope. Target: {case['target']}",
            "Domain-adopted study or authority control, with original inputs and premise inventory.",
            sources=cross_sources)
        for suffix, action in (
            ("POSITIVE", "Replay one positive case through the installed exact-source workflow."),
            ("NEGATIVE", "Replay one valid-format scientific negative or authority-boundary control."),
            ("REFERENCE", "Compare one complete outcome with the independent domain reference."),
        ):
            ident = f"{key}-{suffix}"
            add(ident, "PP10", f"{action} Use the contract case for {case['id']}.",
                "Candidate, exact request, proof or explicit unresolved premise, and result.",
                (f"{key}-SCOPE", INSTALLED), minutes=25, sources=cross_sources)
            scl_runs.append(ident)

    earth_path = "specification/scientific-language-earth-coverage.json"
    earth_sources = ("docs/work-plan/tracks.md", f"provenance/scicert-plan/{earth_path}",
                     "provenance/scicert-plan/corpus/requirements.json")
    earth_results = []
    for case in load(earth_path)["tasks"]:
        key = f"EARTH-{case['task_id']}"
        owner = case["owner_package"]
        add(f"{key}-SCOPE", owner,
            f"Read corpus pointer {case['source_pointer']} and check task digest "
            f"{case['task_content_digest']}. Record target, capability and independent reference "
            f"for {case['title']}. Use {case['required_source_path']} for its authored source.",
            "Exact adopted task content, source binding and proof/consumer obligations.",
            sources=earth_sources)
        add(f"{key}-ADOPT", f"{owner}/Earth owner",
            "Obtain the responsible domain decision and record its exact adopted task, regime, "
            "meaning and independent scientific evidence requirements.",
            "Dated domain decision for the exact content, or a named unresolved owner dependency.",
            (f"{key}-SCOPE",), sources=earth_sources)
        add(f"{key}-AUTHOR-01", owner,
            f"Create or revise one scoped fragment of {case['required_source_path']}. Keep original "
            "task meaning and the explicit typed model/claim/route. Record remaining source fragments.",
            "One executable source fragment with mapped obligation and reference input.",
            (f"{key}-SCOPE",), minutes=25, sources=earth_sources)
        add(f"{key}-ORACLE", "Independent reference owner",
            f"Prepare one independently derived expected result in {case['independent_reference_artifacts']}. "
            "Record its assumptions, original input and independence from the candidate.",
            "Versioned independent fixture and the expected outcome or blocker.",
            (f"{key}-SCOPE",), minutes=25, sources=earth_sources)
        component_ids = []
        for component in (*case["required_components"], *case["required_subtests"]):
            ident = f"EARTH-{component['id'].replace('/', '-')}-BIND"
            add(ident, owner,
                f"Read corpus pointer {component['source_pointer']} and check digest "
                f"{component['content_digest']}. Bind the precise component or subtest to a source "
                "fragment, declared obligation and reference. Record where it occurs in the installed run.",
                "One exact-content mapping and reference fixture. Missing admitted semantics remain open.",
                (f"{key}-SCOPE",), minutes=25, sources=earth_sources)
            component_ids.append(ident)
        add(f"{key}-COMPILE", owner,
            f"Run the installed source compiler on {case['required_source_path']} and collect "
            "the verified lowering/root identity and the component/subtest bindings.",
            "Actual installed compile evidence with every unresolved source encoding reported.",
            (f"{key}-AUTHOR-01", "W39-LANG03-READY", INSTALLED, *component_ids), minutes=25, sources=earth_sources)
        add(f"{key}-REFERENCE", owner,
            f"Use {case['independent_reference_artifacts']} and compare one compiled execution "
            "with the independently identified expected result.",
            "Executable reference outcome and exact task/component identities.",
            (f"{key}-COMPILE", f"{key}-ORACLE"), minutes=25, sources=earth_sources)
        add(f"{key}-ADVERSE", owner,
            "Run one adverse candidate preserving the source format and original task meaning. "
            "Compare the result with the expected rejection or scoped scientific failure.",
            "One adverse result with exact input and proof or rejection identity.",
            (f"{key}-COMPILE",), minutes=25, sources=earth_sources)
        add(f"{key}-REVIEW", "Independent domain reviewer",
            "Review the installed source, named proof scope, component/subtest bindings and "
            "independent positive/reference and adverse evidence against the adopted task content.",
            "Recorded scoped domain review or exact unresolved scientific evidence.",
            (f"{key}-ADOPT", f"{key}-REFERENCE", f"{key}-ADVERSE"), minutes=25, sources=earth_sources)
        earth_results.append(f"{key}-REVIEW")

    attach("W52-LANG01-HANDOFF", (*earth_results, *scl_runs))
    study_sources = ("docs/work-plan/tracks.md", "provenance/scicert-plan/contracts/e2e-demonstration.json")
    add("E2E-COMPOSE", "PP02/PP10",
        "Replay the composed source-to-report graph through the installed SciCert consumer. "
        "Verify all eight native roots and the exact shared inputs across edges.",
        "One exact-candidate graph receipt, with all required branch roots and unresolved scope.",
        (f"{branch_key(branch)}-MUTATE" for branch in e2e["native_closure_requirements"]["required_branches"]),
        minutes=25, sources=study_sources)
    add("E2E-HOST-CONTROL", "PP02/PP09",
        "Repeat the composition with one required native edge omitted or replaced by host-only evidence. "
        "Record each further host-bypass case as a separate continuation.",
        "Installed graph rejects the altered proof closure or reports the required explicit partial result.",
        ("E2E-COMPOSE",), minutes=25, sources=study_sources)
    attach("W48-E2E01-HANDOFF", ("E2E-HOST-CONTROL",))
    attach("W52-PIL02-HANDOFF", (
        *(f"PILOT-{case['id']}-R{index:02d}-HANDOFF"
          for case in pilots["cases"] for index, _ in enumerate(case["required_regimes"], start=1)),
        *(f"{link['id']}-RUN" for link in pilots["cross_pilot_links"]),
    ))
    project_path = "contracts/project-completion.json"
    project = load(project_path)
    project_sources = ("docs/work-plan/tracks.md", f"provenance/scicert-plan/{project_path}",
                       "provenance/scicert-plan/specification/normative-spec.txt")
    for key, title, check in (
        ("USE-PRIMARY", "adopted chronology or narrow measurement case", "W52-USE02"),
        ("USE-SECONDARY", "distinct dated fossil/proxy and reduced history case", "W52-USE03"),
    ):
        add(f"{key}-INPUT", "PP07/PP10/domain owner",
            f"Freeze the source, independent reference, acceptance thresholds and adopted {title}. "
            "Bind the original case input and report any required unavailable acquisition.",
            "One permitted exact-content case and independently identified expected result.",
            (f"{check}-SCOPE",), sources=study_sources)
        add(f"{key}-REPLAY", "PP02/PP10",
            f"Run the {title} from original input through the installed consumer. "
            "Use the scoped report and native completeness criteria from the USE contract.",
            "Actual installed case report with applicable proof nodes and open empirical limitations.",
            (f"{key}-INPUT", f"{check}-READY", INSTALLED), minutes=25, sources=study_sources)
        attach(f"{check}-HANDOFF", (f"{key}-REPLAY",))

    scientific = project["scientific_implementation_track"]
    sci_cases = [*scientific["required_cases"], {
        "id": "INTEGRATED",
        "title": scientific["integrated_target"],
        "required_checks": ["W48-SCI01", "W50-SCI01", "W51-SCI01", "W53-SCI01"],
    }]
    sci_results = []
    for case in sci_cases:
        key = f"SCI-{case['id']}"
        add(f"{key}-INPUT", "PP07/PP10/domain owner",
            f"Freeze one original input, independent reference and adopted endpoint for {case['title']}. "
            "Record the exact scientific scope and useful bound required by the contract.",
            "Exact original input, reference, scope and domain decision or specific blocked asset.",
            ("W52-SCI01-SCOPE",), sources=project_sources)
        add(f"{key}-RUN", "PP10",
            "Execute one installed source-bound scientific replay for the selected endpoint. "
            "Assign a numbered continuation for each additional required branch or mutation.",
            "Actual installed result, theorem/branch identities and established versus open scope.",
            (f"{key}-INPUT", INSTALLED, *(f"{check}-HANDOFF" for check in case["required_checks"])),
            minutes=25, sources=project_sources)
        add(f"{key}-CONTROL", "Independent reference owner",
            "Compare the completed endpoint with its independent reference. Exercise a relevant "
            "scientific negative and retain the original and changed request identities.",
            "Independent comparison and scoped adverse result on the exact candidate.",
            (f"{key}-RUN",), minutes=25, sources=project_sources)
        sci_results.append(f"{key}-CONTROL")
    attach("W52-SCI02-HANDOFF", sci_results)

    for asset in project["external_inputs"]:
        ident = f"{asset['id']}-EVIDENCE"
        add(ident, asset["owner_role"],
            f"Obtain or locate the existing external evidence for this candidate. {asset['requirement']}",
            "Exact candidate and evidence/control identity, or the named supplying owner and missing asset.",
            sources=project_sources)
        for work_id in asset["required_for"]:
            attach(f"{work_id}-CLOSE", (ident,))

    follow_through = []
    for section in ("research_gate_follow_through", "discovered_work_coverage"):
        for key, consumers in project[section].items():
            ident = f"{key}-REVIEW"
            add(ident, "PP10 with canonical consumers",
                f"Locate {key} in {section}. Inspect its required work outputs "
                f"({', '.join(consumers)}) and record the chosen scientific result or unresolved branch.",
                "Traceable scoped disposition and any failed or unsupported required outcome.",
                (f"{consumer}-CLOSE" for consumer in consumers), minutes=20, sources=project_sources)
            follow_through.append(ident)
    for work_id, consumers in project["original_work_follow_through"].items():
        ident = f"{work_id}-FOLLOW-THROUGH"
        add(ident, work[work_id]["parallel_package"],
            f"Trace the original {work_id} obligation to its later consumers "
            f"({', '.join(consumers)}). Compare source and claim identities and record remaining limitations.",
            "One original-work lineage record and explicit missing consumer evidence.",
            dict.fromkeys(f"{item}-CLOSE" for item in [work_id, *consumers]),
            minutes=20, sources=project_sources)
        follow_through.append(ident)

    for gate in project["completion_gates"]:
        ident = f"RELEASE-{gate['id']}"
        deps = [f"{work_id}-CLOSE" for work_id in gate["work_items"]]
        if gate["id"] == "G07":
            deps.extend(f"RELEASE-{entry['id']}" for entry in project["completion_gates"] if entry["id"] != "G07")
            deps.extend(follow_through)
        add(ident, "PP10/assigned reviewers",
            f"Check {gate['title']} against the listed work-item results for one exact candidate. "
            "Record current authority, replay and independent evidence or explicit blockers.",
            "Scoped decision input and exact evidence inventory for this gate.",
            deps, minutes=25, sources=project_sources)
    add("INT-G04", "PP10",
        "Collect the current release gate and independent review results for the integrated candidate. "
        "Verify the exact source, build, trust, scoped producer and native evidence across gates.",
        "Reproducible final candidate packet with explicit acceptance or named blockers.",
        ("INT-G03", "RELEASE-G07"), minutes=25, sources=dispatch_sources)
    return tasks


def continuation(identifier, tasks):
    match = re.fullmatch(r"(.+)-([0-9]{2})", identifier)
    if match is None:
        return None
    base, count = match[1], int(match[2])
    original = tasks.get(f"{base}-01") if base.endswith("-CHANGE") else tasks.get(base)
    if original is None or count < 2:
        return None
    previous = f"{base}-{count - 1:02d}" if count > 2 or original.identifier.endswith("-01") else base
    return Task(identifier, original.owner, 25, (previous,),
                "Read the previous task's recorded next file, subgoal or run and exact command. "
                "Execute only that recorded action. If blocked, name the missing input or dependency "
                "and write the next continuation with a single expected observation.",
                "One observed result and updated residual scope. Link this result and every "
                "required continuation in the parent handoff before its acceptance review.",
                original.sources)


def source_hashes():
    manifest = load("snapshot.json")
    if manifest["source_commit"] != json.loads((ROOT / "provenance/source.json").read_text())["upstream_commit"]:
        raise ValueError("Planning reference commit differs from the extracted source baseline")
    files = manifest["files"]
    actual = {file.relative_to(SNAPSHOT).as_posix() for file in SNAPSHOT.rglob("*") if file.is_file()}
    if actual != set(files) | {"snapshot.json", "README.md"}:
        raise ValueError("Pinned reference file set changed")
    for relative, expected in files.items():
        if hashlib.sha256((SNAPSHOT / relative).read_bytes()).hexdigest() != expected:
            raise ValueError(f"Planning reference has changed: {relative}")
    return len(files)


def validate_contract_coverage(tasks):
    """Check required graph edges against the pinned contracts, beyond sorting the graph."""
    def needs(consumer, *prerequisites):
        if consumer not in tasks:
            raise ValueError(f"Missing contract task: {consumer}")
        missing = set(prerequisites) - set(tasks[consumer].depends)
        if missing:
            raise ValueError(f"{consumer} lacks contract dependencies: {', '.join(sorted(missing))}")

    rows = load("release/work-items.json")
    checks = {check["id"] for row in rows for check in row.get("acceptance_checks", [])}
    for row in rows:
        item = row["id"]
        named = row.get("acceptance_checks", [])
        needs(f"{item}-CLOSE",
              *(f"{dep}-CLOSE" for dep in row["depends_on"]),
              *(f"{check['id']}-HANDOFF" for check in named),
              *(f"{item}-STEP-{i:02d}-EXECUTE" for i in range(1, len(row.get("execution_steps", [])) + 1)),
              *(f"{item}-NEG-{i:02d}-RUN" for i in range(1, len(row.get("negative_cases", [])) + 1)))
        if not named:
            needs(f"{item}-CLOSE", f"{item}-BASE-HANDOFF")
        for check in named:
            key = check["id"]
            needs(f"{key}-HANDOFF", f"{key}-AUDIT", *(
                f"{dep}-HANDOFF" if dep in checks else f"{dep}-CLOSE"
                for dep in check.get("depends_on", [])))
            scenarios = check.get("acceptance_tests", [])
            if not scenarios:
                needs(f"{key}-AUDIT", f"{key}-RUN")
                if check["requirement"] not in tasks[f"{key}-RUN"].action:
                    raise ValueError(f"{key}-RUN omits the exact check requirement")
            for index, scenario in enumerate(scenarios, start=1):
                ident = scenario.get("id", f"{key}-T{index:02d}")
                needs(f"{key}-AUDIT", f"{ident}-RUN")
                needs(f"{ident}-RUN", f"{ident}-FIXTURE", f"{key}-READY")

    dispatch = load("release/parallel-work-packages.json")
    for group in ("pilot_task_dispatch", "language_task_dispatch"):
        for entry in dispatch[group]["tasks"]:
            needs(f"DISPATCH-{entry['id']}-START")
    for package in dispatch["packages"]:
        needs(f"{package['publishes_interface']}-AGREE",
              *(f"{ident}-DRAFT" for ident in package["input_interfaces"]))
    for stage in dispatch["integration_stages"]:
        needs(f"INT-{stage['id']}", *(f"INT-{dep}" for dep in stage["after"]))

    project = load("contracts/project-completion.json")
    for dep in project["external_inputs"]:
        for consumer in dep["required_for"]:
            needs(f"{consumer}-CLOSE", f"{dep['id']}-EVIDENCE")
    release_prerequisites = []
    for stage in project["completion_gates"]:
        needs(f"RELEASE-{stage['id']}", *(f"{item}-CLOSE" for item in stage["work_items"]))
        if stage["id"] != "G07":
            release_prerequisites.append(f"RELEASE-{stage['id']}")
    for section in ("research_gate_follow_through", "discovered_work_coverage"):
        for key, consumers in project[section].items():
            needs(f"{key}-REVIEW", *(f"{consumer}-CLOSE" for consumer in consumers))
            release_prerequisites.append(f"{key}-REVIEW")
    for src, consumers in project["original_work_follow_through"].items():
        needs(f"{src}-FOLLOW-THROUGH", *(f"{item}-CLOSE" for item in [src, *consumers]))
        release_prerequisites.append(f"{src}-FOLLOW-THROUGH")
    needs("RELEASE-G07", *release_prerequisites)
    needs("INT-G04", "RELEASE-G07")

    needs(INSTALLED, "COMPAT-BUILD", "COMPAT-HOST")
    compatibility = load("release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json")
    for index in range(1, len(compatibility["cases"]) + 1):
        needs(f"COMPAT-BOUNDED-{index:02d}", INSTALLED)

    e2e = load("contracts/e2e-demonstration.json")["native_closure_requirements"]["required_branches"]
    needs("E2E-COMPOSE", *(f"{branch_key(name)}-MUTATE" for name in e2e))
    needs("W48-E2E01-HANDOFF", "E2E-HOST-CONTROL")
    for branch in e2e:
        _, upstream = E2E_BRANCHES[branch]
        needs(f"{branch_key(branch)}-RUN", INSTALLED, "W52-E2E01-HANDOFF", "W51-E2E01-HANDOFF",
              *(f"{branch_key(name)}-RUN" for name in upstream))

    pilots = load("contracts/pilot-support.json")
    for case in pilots["cases"]:
        ident = case["id"]
        needs("W53-PIL02-HANDOFF", f"PILOT-{ident}-FRESH-RUN")
        needs(f"PILOT-{ident}-FRESH-RUN", INSTALLED, f"PILOT-{ident}-FRESH-INPUT")
        for index, _ in enumerate(case["required_regimes"], start=1):
            key = f"PILOT-{ident}-R{index:02d}"
            needs(f"{key}-NATIVE", INSTALLED, f"{key}-READY")
            needs(f"{key}-READY", f"PILOT-{ident}-CHARTER", f"{key}-BIND")
            needs(f"{key}-NEGATIVE", f"{key}-NATIVE", f"{key}-PERTURB")
            needs("W48-PIL01-HANDOFF", f"{key}-NATIVE")
            needs("W50-PIL01-HANDOFF", f"{key}-WARM")
            needs("W52-PIL02-HANDOFF", f"{key}-HANDOFF")
    for link in pilots["cross_pilot_links"]:
        ident = link["id"]
        needs(f"{ident}-BIND", f"{ident}-INPUTS")
        needs(f"{ident}-RUN", INSTALLED)
        needs("W48-PIL01-HANDOFF", f"{ident}-RUN")
    repair = pilots["capability_acceptance"]["completion_engine"]["repair_plan"]
    for stage in repair["stages"]:
        needs(f"{stage['id']}-CHANGE-01", *(f"{item}-HANDOFF" for item in stage["consumes"]))
    for test in repair["regression_matrix"]:
        ident = test["id"]
        needs("W55-PIL02-HANDOFF", f"{ident}-RUN")
        needs(f"{ident}-RUN", f"{ident}-FIXTURE", INSTALLED, "AR05-HANDOFF")

    education = load("specification/scientific-language-earth-coverage.json")
    for case in education["tasks"]:
        key = f"EARTH-{case['task_id']}"
        needs(f"{key}-COMPILE", INSTALLED, f"{key}-AUTHOR-01", "W39-LANG03-READY",
              *(f"EARTH-{part['id'].replace('/', '-')}-BIND"
                for part in (*case["required_components"], *case["required_subtests"])))
        needs(f"{key}-REVIEW", f"{key}-ADOPT", f"{key}-REFERENCE", f"{key}-ADVERSE")
        needs("W52-LANG01-HANDOFF", f"{key}-REVIEW")


def validate(tasks):
    missing = {dep for task in tasks.values() for dep in task.depends if dep not in tasks}
    if missing:
        raise ValueError(f"Unknown task prerequisites: {sorted(missing)}")
    invalid = [task.identifier for task in tasks.values() if not 0 < task.minutes < 30]
    if invalid:
        raise ValueError(f"Invalid work budgets: {invalid}")
    for task in tasks.values():
        if not all((ROOT / path).is_file() for path in task.sources):
            raise ValueError(f"Missing source reference for {task.identifier}")
    tuple(TopologicalSorter({task.identifier: task.depends for task in tasks.values()}).static_order())
    verified_sources = source_hashes()
    validate_contract_coverage(tasks)
    print(f"Verified {verified_sources} pinned reference files and {len(tasks)} tasks with acyclic prerequisites.")
    print("Verified canonical work, check, scenario, pilot, Earth and release dependency edges.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    listing = commands.add_parser("list", help="List task IDs, owners, minutes and dependencies")
    listing.add_argument("prefix", nargs="?", default="")
    show = commands.add_parser("show", help="Show instructions and expected evidence")
    show.add_argument("identifier")
    commands.add_parser("check", help="Validate task prerequisites and reference checksums")
    args = parser.parse_args()
    tasks = build_register()
    if args.command == "check":
        validate(tasks)
    elif args.command == "list":
        order = TopologicalSorter({task.identifier: task.depends for task in tasks.values()}).static_order()
        print("TASK\tOWNER\tMINUTES\tDEPENDS ON")
        for identifier in order:
            if identifier.startswith(args.prefix.upper()):
                task = tasks[identifier]
                print(f"{identifier}\t{task.owner}\t{task.minutes}\t{', '.join(task.depends) or '—'}")
    else:
        identifier = args.identifier.upper()
        task = tasks.get(identifier) or continuation(identifier, tasks)
        if task is None:
            parser.error(f"Unknown task {identifier}. Use list to find the exact task ID.")
        print(f"{task.identifier} | {task.owner} | {task.minutes} minutes")
        print(f"Depends on\n{', '.join(task.depends) or 'None'}")
        print(f"Execute\n{task.action}")
        print(f"Exit evidence\n{task.done}")
        print("Read\n" + "\n".join(task.sources))


if __name__ == "__main__":
    main()
