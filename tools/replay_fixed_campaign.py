#!/usr/bin/env python3
"""Measure the retained fixed-count ledger and replay its typed GeoLean projection."""

import argparse
from collections import Counter
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import sqlite3
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.lean_audit import audit


ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "tests/fixtures/fixed_campaign_lineage/retained-ledger.tar.xz"
ORIGINAL_COMMIT = "70bedd863f9854d7c922280b2efc7a35a4ca5fca"
PINNED_INPUTS = {
    "sample_and_exposure_ledger.sqlite": "sha256:a8823be15636a0c9f18da24586c99f86bad60cb7cc4be00721cd1e708aeb0c53",
    "sample_and_exposure_ledger.json": "sha256:6c1a69fc9f19522e9456f015f492278a87b6142b8f5da4e9f0a62be7bb84ae95",
}
AUDIT_DOMAIN = b"scicert-core/0.2\0"
MODULE = "GeoLean.RecordedRun.FixedCampaign"
CHECKER = "lean/GeoLean/RecordedRun/FixedCampaign.lean"
FIXTURE = "tests/lean/accept/FixedCampaignLineage.lean"
HARNESS = "tests/lean/support/FixedCampaignReplay.lean"
DECLARATIONS = tuple(f"{MODULE}.{name}" for name in (
    "declared_slot", "audit_slots_complete", "bound_and_ordered", "exact_reward_identity",
    "replay_no_new_samples", "replay_no_new_credit", "withdrawn_excludes_credit", "noncompleted_excludes_credit", "replay_sound",
))
FIXTURE_DECLARATIONS = tuple(f"GeoLean.FixedCampaignFixture.{name}" for name in (
    "complete_with_failed_and_aborted", "one_credit", "source_withdrawal", "missing_failure_refused",
    "repeated_reward_refused", "derived_source_refused", "reused_observation_refused", "premature_feedback_refused",
))
PARTITIONS = ("fit", "calibration", "confirmation")
AUDIT_ROLES = {
    "training-generation-activated": "generation",
    "fixed-n-protocol-frozen": "protocol_record",
    "e2e-lifecycle-activated": "activation",
    "fixed-n-run-registered": "run",
    "training-exposure-recorded": "exposure",
    "fixed-n-run-exposed": "exposure",
    "training-feedback-recorded": "feedback",
    "fixed-n-outcome-recorded": "feedback",
    "fixed-n-campaign-sealed": "protocol_record",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def originals():
    inputs = {}
    with tarfile.open(ARCHIVE, "r|xz") as archive:
        for member in archive:
            require(member.name in PINNED_INPUTS and member.name not in inputs
                    and member.isfile() and member.size <= 12 * 1024 * 1024,
                    "Invalid ledger archive member")
            inputs[member.name] = archive.extractfile(member).read()
    require({name: raw_digest(data) for name, data in inputs.items()} == PINNED_INPUTS,
            "Archived ledger or report differs from the pinned original")
    return inputs


def audit_events(database, expected_head):
    previous = None
    events = {}
    for expected, (sequence, parent, kind, raw, digest) in enumerate(database.execute(
        "SELECT seq, previous, kind, payload, digest FROM audit ORDER BY seq"
    )):
        require(sequence == expected and parent == previous, f"Audit chain link at {expected}")
        payload = decode(raw)
        event = {"seq": sequence, "previous": parent, "kind": kind, "payload": payload}
        require(digest == "sha256:" + sha256(AUDIT_DOMAIN + canonical(event)).hexdigest(),
                f"Audit chain payload at {expected}")
        require(kind in AUDIT_ROLES, f"Out-of-scope audit event at {expected}")
        key = kind, payload[AUDIT_ROLES[kind]]
        require(key not in events, f"Repeated audit event at {expected}")
        events[key] = sequence, payload
        previous = digest
    require({"events": len(events), "head": previous} == expected_head, "Archived report has a different audit head")
    return events


def declaration(raw, identity):
    value = decode(raw)
    require(canonical(value) == raw and raw_digest(raw) == identity, "Declaration bytes or identity changed")
    return value


def event_position(events, kind, payload):
    key = kind, payload[AUDIT_ROLES[kind]]
    require(key in events, f"Missing original {kind} event")
    position, actual = events.pop(key)
    require(actual == payload, f"Different declaration bound to {kind} at {position}")
    return position


def campaign_header(database, report, events):
    stored = database.execute("SELECT protocol, declaration, sealed FROM fixed_n_protocol").fetchall()
    require(len(stored) == 1 and stored[0][2] == 1, "Missing sealed fixed-count declaration")
    protocol, raw, _ = stored[0]
    frozen = declaration(raw, protocol)
    require(report["campaign_protocol"] == frozen and report["campaign_protocol_digest"] == protocol
            and frozen["format"] == "scicert-controlled-fixed-n-protocol/0.1",
            "Original report binds a different campaign declaration")
    size = frozen["stopping"]["sample_size"]
    require(frozen["stopping"] == {"rule": "fixed-n", "sample_size": size} and size == len(frozen["samples"]),
            "Original campaign design is not fixed-count")
    generation = frozen["generation"]
    declared_generation = report["generation_declaration"]
    require(raw_digest(canonical(declared_generation)) == generation and declared_generation["proposal"] == frozen["protocol"],
            "Different generation or study proposal")
    key = "training-generation-activated", generation
    require(key in events and events[key][1]["evaluator"] == declared_generation["evaluator"], "Missing generation activation")
    generation_position, _ = events.pop(key)
    frozen_position = event_position(events, "fixed-n-protocol-frozen", {
        "protocol_record": protocol, "campaign": frozen["campaign"], "protocol": frozen["protocol"],
        "generation": generation, "sample_size": size,
    })
    activation = report["lifecycle_declaration"]
    activation_id = raw_digest(canonical(activation))
    require(activation_id == report["lifecycle_activation"]["activation"]
            and activation["fixed_n_campaign"] == protocol and activation["generation"] == generation,
            "Different activation or campaign")
    activated_position = event_position(events, "e2e-lifecycle-activated", {
        "activation": activation_id, "fixed_n_campaign": protocol,
        "method_profile": activation["method_profile"], "generation": generation, "recorder": activation["recorder"],
    })
    sealed_position = event_position(events, "fixed-n-campaign-sealed", {
        "protocol_record": protocol, "sample_size": size,
        "declared_scope_complete": True, "global_completeness_established": False,
    })
    first_feedback = min(position for (kind, _), (position, _) in events.items() if kind == "training-feedback-recorded")
    return frozen, [protocol, generation, *(frozen[name] for name in PARTITIONS), size, generation_position,
                    frozen_position, activated_position, first_feedback, sealed_position]


CAMPAIGN_ROWS = """
SELECT r.run_id, r.run, r.protocol, r.generation, r.sample_index, r.specimen,
       r.status AS run_status, r.declaration AS run_declaration,
       e.exposure, e.specimen AS exposed_specimen, e.protocol AS exposure_protocol,
       e.sample_index AS exposure_index, le.event_id AS exposure_event, le.generation AS exposure_generation,
       le.source, le.declaration AS exposure_declaration, s.parents,
       o.feedback, o.reward_id, o.status, o.outcome_digest,
       lf.event_id AS feedback_event, lf.exposure AS feedback_exposure, lf.declaration AS feedback_declaration
FROM fixed_n_runs r
JOIN fixed_n_exposures e ON e.run = r.run
JOIN fixed_n_outcomes o ON o.run = r.run
JOIN lineage_exposures le ON le.exposure = e.exposure
JOIN lineage_sources s ON s.source = le.source
JOIN lineage_feedback lf ON lf.feedback = o.feedback
ORDER BY r.sample_index
"""


def campaign_row(row, sample, events):
    run, run_id, index, specimen = (row[name] for name in ("run", "run_id", "sample_index", "specimen"))
    protocol, generation, exposure, feedback = (row[name] for name in ("protocol", "generation", "exposure", "feedback"))
    run_fields = {"run_id": run_id, "protocol": protocol, "generation": generation,
                  "sample_index": index, "specimen": specimen}
    registered = declaration(row["run_declaration"], run)
    acquired = declaration(row["exposure_declaration"], exposure)
    observed = declaration(row["feedback_declaration"], feedback)
    parents = decode(row["parents"])
    require(all(registered[key] == value for key, value in run_fields.items())
            and registered["format"] == "scicert-controlled-fixed-n-run/0.1",
            f"Run table and declaration differ at slot {index}")
    require((row["exposed_specimen"], row["exposure_protocol"], row["exposure_index"]) == (specimen, protocol, index)
            and acquired == {"format": "scicert-training-exposure/0.1", "event_id": row["exposure_event"],
                             "generation": row["exposure_generation"], "source": row["source"], "parents": parents,
                             "agent": registered["agent"], "exposed_at": acquired["exposed_at"]},
            f"Exposure tables and declaration differ at slot {index}")
    outcome = observed["feedback"]
    require((observed["event_id"], row["feedback_event"]) == (run_id + ":feedback", run_id + ":feedback")
            and observed["format"] == "scicert-training-feedback/0.1"
            and observed["exposure"] == row["feedback_exposure"]
            and outcome["status"] == row["status"] == row["run_status"] and outcome["reward_id"] == row["reward_id"]
            and raw_digest(canonical(outcome)) == row["outcome_digest"], f"Outcome tables and declaration differ at slot {index}")
    r = event_position(events, "fixed-n-run-registered", {"run": run, **run_fields})
    le = event_position(events, "training-exposure-recorded", {
        "exposure": exposure, "event_id": acquired["event_id"], "generation": acquired["generation"],
        "source": acquired["source"], "parents": parents,
    })
    e = event_position(events, "fixed-n-run-exposed", {
        "exposure": exposure, "run": run, "run_id": run_id, "specimen": specimen, "partition": sample["partition"],
    })
    lf = event_position(events, "training-feedback-recorded", {
        "feedback": feedback, "event_id": observed["event_id"], "exposure": observed["exposure"], "generation": generation,
    })
    f = event_position(events, "fixed-n-outcome-recorded", {
        "feedback": feedback, "run": run, "run_id": run_id, "reward_id": row["reward_id"], "status": row["status"],
    })
    return [sample, [run, run_id, protocol, generation, index, specimen, r, registered["registered_at"]],
            [exposure, run, acquired["event_id"], acquired["generation"], acquired["source"], parents, le, e, acquired["exposed_at"]],
            [feedback, run, observed["exposure"], row["reward_id"], row["status"], lf, f, observed["feedback_at"]]]


def projection(path, report):
    require(report["format"] == "scicert-e2e-controlled-fixed-n-ledger-report/0.1", "Unsupported archived report profile")
    summary = report["summary"]
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro&immutable=1", uri=True)) as database:
        database.row_factory = sqlite3.Row
        events = audit_events(database, summary["audit"])
        frozen, header = campaign_header(database, report, events)
        size = header[5]
        tables = ("fixed_n_runs", "fixed_n_exposures", "fixed_n_outcomes", "lineage_exposures", "lineage_feedback", "lineage_sources")
        for name in tables:
            require(database.execute(f"SELECT count(*) FROM {name}").fetchone()[0] == size,
                    f"Incomplete or extra records in {name}")
        rows = [campaign_row(row, sample, events)
                for row, sample in zip(database.execute(CAMPAIGN_ROWS), frozen["samples"], strict=True)]
    require(not events, "Some original audit events were unaccounted for")
    stats = {
        "protocol_record": header[0], "campaign": frozen["campaign"], "sample_size": size,
        "registered_runs": len(rows), "exposed_specimens": len(rows),
        "partition_exposures": dict(Counter(row[0]["partition"] for row in rows)),
        "outcomes": dict(Counter(row[3][4] for row in rows)), "declared_scope_complete": True, "sealed": True,
    }
    require(stats == summary["fixed_n"] and summary["exposures"] == summary["feedback"] == size,
            "Archived summary disagrees with measured rows")
    return ["geolean-fixed-campaign-projection/1", header, rows], stats


def replay(lake, seconds):
    deadline = monotonic() + seconds

    def run(*args):
        proc = subprocess.run([lake, *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, timeout=max(0, deadline - monotonic()))
        if proc.returncode:
            raise RuntimeError(proc.stdout)
        return proc.stdout

    source = originals()
    database = "sample_and_exposure_ledger.sqlite"
    report = decode(source["sample_and_exposure_ledger.json"])
    require(report["ledger_sha256"] == PINNED_INPUTS[database], "Archived report selects another database")
    lean = ("env", "lean", "-j", "1", "--tstack=65536")
    run("build", "+" + MODULE)
    compiler = run("env", "lean", "--githash").strip()
    declarations = audit(run(*lean, CHECKER), DECLARATIONS)
    with TemporaryDirectory(prefix="geolean-fixed-campaign-") as scratch:
        proof = Path(scratch) / "FixedCampaignFixture.olean"
        declarations.update(audit(run(*lean, "-o", str(proof), FIXTURE), FIXTURE_DECLARATIONS))
        require(all(item["passed"] for item in declarations.values()), "Fixed campaign theorem axiom audit failed")
        proof_digest = raw_digest(proof.read_bytes())
        ledger = Path(scratch) / database
        ledger.write_bytes(source[database])
        projected, stats = projection(ledger, report)
        packet = canonical(projected)
        entry = Path(scratch) / "projection.json"
        entry.write_bytes(packet)
        expected = [len(projected[2]), *(stats["partition_exposures"][name] for name in PARTITIONS),
                    stats["outcomes"].get("COMPLETED", 0), report["summary"]["audit"]["events"]]
        require(run(*lean, "--run", HARNESS, str(entry)).strip() == ",".join(map(str, expected)),
                "Lean replay disagrees with the archived campaign projection")
    return {
        "format": "geolean-local-fixed-campaign-lineage/1", "original_commit": ORIGINAL_COMMIT,
        "original_bytes": PINNED_INPUTS, "lean_commit": compiler,
        "lake_manifest_sha256": raw_digest((ROOT / "lake-manifest.json").read_bytes()),
        "source_sha256": {name: raw_digest((ROOT / name).read_bytes()) for name in (CHECKER, FIXTURE, HARNESS)},
        "proof_object_sha256": proof_digest,
        "projection_sha256": raw_digest(packet), "audit": declarations, "audit_head": report["summary"]["audit"],
        "fixed_count": stats, "completed_reward_identities": expected[4],
        "remaining_obligations": ["independent recorder/signature and chronology approval", "external completeness and RNG provenance",
                                  "current shared-FEM candidate record"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--seconds", default=180, type=int)
    args = parser.parse_args()
    print(json.dumps(replay(args.lake, args.seconds), sort_keys=True, indent=2))
