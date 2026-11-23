#!/usr/bin/env python3
"""Measure the retained fixed-count ledger and replay its typed GeoLean projection."""

import argparse
from collections import Counter
from contextlib import closing
from copy import deepcopy
from dataclasses import dataclass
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
ATTESTATION_DOMAIN = b"scicert-attestation/0.2\0"
LOCAL_TRUST_PIN = "sha256:a7fd00438f163a89f5dd72b494d00cc8156642ec65d8bc1343e681c760b0ac4d"
MODULE = "GeoLean.RecordedRun.FixedCampaign"
CHECKER = "lean/GeoLean/RecordedRun/FixedCampaign.lean"
FIXTURE = "tests/lean/accept/FixedCampaignLineage.lean"
HARNESS = "tests/lean/support/FixedCampaignReplay.lean"
DECLARATIONS = tuple(f"{MODULE}.{name}" for name in (
    "declared_slot", "audit_slots_complete", "bound_and_ordered", "exact_reward_identity",
    "replay_no_new_samples", "replay_no_new_credit", "withdrawn_excludes_credit", "noncompleted_excludes_credit", "replay_sound",
    "replayProtected_sound", "protected_feedback_follows_every_exposure",
    "replayWitnessed_sound", "witnessed_event_scope",
))
FIXTURE_DECLARATIONS = tuple(f"GeoLean.FixedCampaignFixture.{name}" for name in (
    "complete_with_failed_and_aborted", "one_credit", "source_withdrawal", "missing_failure_refused",
    "repeated_reward_refused", "derived_source_refused", "reused_observation_refused", "premature_feedback_refused",
    "retained_boundary_accepted", "interleaved_feedback_refused",
    "witnessed_profile_accepted", "witness_alias_refused", "late_witness_refused",
))
PARTITIONS = ("fit", "calibration", "confirmation")
WITNESS_EVENT = "fixed-n-confirmation-words-witnessed"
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


@dataclass(frozen=True)
class WitnessEvent:
    position: int
    previous: str
    identity: str
    payload: dict


def audit_events(database, expected_head, *, witnessed=False):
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
        if witnessed and kind == WITNESS_EVENT:
            require(canonical(payload) == raw, "Noncanonical witness event payload")
            key = kind, None
            selected = WitnessEvent(sequence, parent, digest, payload)
        else:
            require(kind in AUDIT_ROLES, f"Out-of-scope audit event at {expected}")
            key = kind, payload[AUDIT_ROLES[kind]]
            selected = sequence, payload
        require(key not in events, f"Repeated audit event at {expected}")
        events[key] = selected
        previous = digest
    require({"events": len(events), "head": previous} == expected_head, "Archived report has a different audit head")
    return events


def declaration(raw, identity):
    value = decode(raw)
    require(canonical(value) == raw and raw_digest(raw) == identity, "Declaration bytes or identity changed")
    return value


def verify_signature(stored, *, subject, purpose, signer, issuer, latest, label):
    try:
        from cryptography.exceptions import InvalidSignature
        from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PublicKey
    except ImportError as exc:
        raise RuntimeError("The signed campaign replay requires the cryptography package") from exc

    raw, payload, signature = stored
    attestation = decode(raw)
    require(type(attestation) is dict and canonical(attestation) == raw and set(attestation) == {
        "subject", "purpose", "signer_id", "issued_at", "payload", "signature",
    } and (attestation["subject"], attestation["purpose"], attestation["signer_id"]) == (subject, purpose, signer),
        f"Different {label} attestation role for {subject}")
    time = attestation["issued_at"]
    require(issuer is not None and purpose in issuer["purposes"] and type(time) is int
            and issuer["valid_from"] <= time <= min(issuer["valid_until"], latest),
            f"Invalid {label} signer or time for {subject}")
    for field, original, media_type in (("payload", payload, "application/json"),
                                        ("signature", signature, "application/octet-stream")):
        require(canonical(attestation[field]) == canonical({
            "sha256": raw_digest(original), "bytes": len(original), "media_type": media_type,
        }), f"Different {label} attestation {field} bytes for {subject}")
    message = {key: attestation[key] for key in ("subject", "purpose", "signer_id", "issued_at")}
    message["payload_sha256"] = attestation["payload"]["sha256"]
    key = Ed25519PublicKey.from_public_bytes(bytes.fromhex(issuer["public_key"]))
    try:
        key.verify(signature, ATTESTATION_DOMAIN + canonical(message))
    except InvalidSignature as exc:
        raise ValueError(f"Invalid {label} signature for {subject}") from exc


class ArchivedTrust:
    """Verify the retained statements under their pinned historical trust only."""

    def __init__(self, report, expected_snapshot=LOCAL_TRUST_PIN):
        trust = report["declared_local_trust"]
        snapshot = {key: trust[key] for key in ("as_of", "expires_at", "issuers")}
        snapshot.update(withdrawn=[], advisories=[])
        require(raw_digest(AUDIT_DOMAIN + canonical(snapshot)) == trust["snapshot_identity"] == expected_snapshot,
                "Different archived local trust snapshot")
        self.as_of = trust["as_of"]
        self.issuers = trust["issuers"]

    def verify(self, stored, subject, purpose, signer, statement, statement_format, decision):
        expected = statement | {"format": statement_format, "declaration": subject, "decision": decision}
        require(canonical(expected) == stored[1], f"Different archived signing statement for {subject}")
        verify_signature(stored, subject=subject, purpose=purpose, signer=signer, issuer=self.issuers.get(signer),
                         latest=self.as_of, label="archived")


def event_position(events, kind, payload):
    key = kind, payload[AUDIT_ROLES[kind]]
    require(key in events, f"Missing original {kind} event")
    position, actual = events.pop(key)
    require(actual == payload, f"Different declaration bound to {kind} at {position}")
    return position


def campaign_header(database, report, events, trust):
    stored = database.execute("SELECT protocol, declaration, sealed, attestation, review_payload, review_signature "
                              "FROM fixed_n_protocol").fetchall()
    require(len(stored) == 1 and stored[0][2] == 1, "Missing sealed fixed-count declaration")
    protocol, raw, _, *protocol_proof = stored[0]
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
    if trust is not None:
        generation_rows = database.execute("SELECT generation, declaration, attestation, review_payload, review_signature "
                                           "FROM lineage_generations").fetchall()
        activation_rows = database.execute("SELECT activation, declaration, attestation, review_payload, review_signature "
                                           "FROM e2e_lifecycle_activations").fetchall()
        require(len(generation_rows) == len(activation_rows) == 1, "Incomplete or extra archived campaign authorities")
        gen_id, gen_raw, *generation_proof = generation_rows[0]
        act_id, act_raw, *activation_proof = activation_rows[0]
        require(gen_id == generation and gen_raw == canonical(declared_generation)
                and act_id == activation_id and act_raw == canonical(activation), "Different signed campaign authorities")
        trust.verify(generation_proof, generation, "review", "local:generation-review", declared_generation,
                     "scicert-training-generation-review/0.1", "ADMIT")
        trust.verify(protocol_proof, protocol, "protocol-commitment", "local:protocol-review", frozen,
                     "scicert-controlled-fixed-n-protocol-commitment/0.1", "FREEZE")
        trust.verify(activation_proof, activation_id, "review", "local:lifecycle-review", activation,
                     "scicert-e2e-lifecycle-review/0.1", "ACTIVATE")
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
       r.attestation AS run_attestation, r.origin_payload AS run_payload, r.origin_signature AS run_signature,
       e.exposure, e.specimen AS exposed_specimen, e.protocol AS exposure_protocol,
       e.sample_index AS exposure_index, le.event_id AS exposure_event, le.generation AS exposure_generation,
       le.source, le.declaration AS exposure_declaration, s.parents,
       le.attestation AS exposure_attestation, le.origin_payload AS exposure_payload,
       le.origin_signature AS exposure_signature,
       o.feedback, o.reward_id, o.status, o.outcome_digest,
       lf.event_id AS feedback_event, lf.exposure AS feedback_exposure, lf.declaration AS feedback_declaration,
       lf.attestation AS feedback_attestation, lf.review_payload AS feedback_payload,
       lf.review_signature AS feedback_signature
FROM fixed_n_runs r
JOIN fixed_n_exposures e ON e.run = r.run
JOIN fixed_n_outcomes o ON o.run = r.run
JOIN lineage_exposures le ON le.exposure = e.exposure
JOIN lineage_sources s ON s.source = le.source
JOIN lineage_feedback lf ON lf.feedback = o.feedback
ORDER BY r.sample_index
"""


def campaign_row(row, sample, events, trust, evaluator):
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
    if trust is not None:
        for role, identity, purpose, signer, signed, statement_format, decision in (
            ("run", run, "origin", registered["agent"], registered,
             "scicert-controlled-fixed-n-run-registration/0.1", "REGISTER"),
            ("exposure", exposure, "origin", acquired["agent"], acquired,
             "scicert-training-exposure-record/0.1", "RECORD"),
            ("feedback", feedback, "review", evaluator, observed,
             "scicert-training-feedback-record/0.1", "RECORD"),
        ):
            stored = tuple(row[f"{role}_{field}"] for field in ("attestation", "payload", "signature"))
            trust.verify(stored, identity, purpose, signer, signed, statement_format, decision)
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


def projection(path, report, *, trust=None):
    campaign, stats, _ = campaign_projection(path, report, trust)
    return campaign, stats


def campaign_projection(path, report, trust, *, witnessed=False):
    require(report["format"] == "scicert-e2e-controlled-fixed-n-ledger-report/0.1", "Unsupported archived report profile")
    summary = report["summary"]
    with closing(sqlite3.connect(path.as_uri() + "?mode=ro&immutable=1", uri=True)) as database:
        database.row_factory = sqlite3.Row
        events = audit_events(database, summary["audit"], witnessed=witnessed)
        event = events.pop((WITNESS_EVENT, None), None)
        require(not witnessed or (event is not None and trust is not None), "Missing witnessed campaign or local trust")
        frozen, header = campaign_header(database, report, events, trust)
        size = header[5]
        tables = ("fixed_n_runs", "fixed_n_exposures", "fixed_n_outcomes", "lineage_exposures", "lineage_feedback", "lineage_sources")
        for name in tables:
            require(database.execute(f"SELECT count(*) FROM {name}").fetchone()[0] == size,
                    f"Incomplete or extra records in {name}")
        evaluator = report["generation_declaration"]["evaluator"]
        rows = [campaign_row(row, sample, events, trust, evaluator)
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
    return ["geolean-fixed-campaign-projection/1", header, rows], stats, event


def witnessed_controls(projected, expected, entry, review):
    campaign = deepcopy(projected)
    header, rows = campaign[1:]
    first = min(rows, key=lambda row: row[2][6])
    position = first[2][6]
    require(max(row[1][6] for row in rows) + 1 == position, "Unexpected archived registration prefix")
    # Insert a synthetic witness at the boundary in the historical projection.
    header[9] += 1
    header[10] += 1
    for _, _, exposure, feedback in rows:
        exposure[6] += 1
        exposure[7] += 1
        feedback[5] += 1
        feedback[6] += 1
    packet = ["geolean-witnessed-fixed-campaign-projection/1", position, campaign]
    entry.write_bytes(canonical(packet))
    witnessed = expected[:-1] + [expected[-1] + 1, position]
    require(review(entry).strip() == ",".join(map(str, witnessed)), "Synthetic witnessed projection changed the roster")
    packet[1] = position - 1
    entry.write_bytes(canonical(packet))
    review(entry, reject="Witnessed fixed-count projection rejected")
    # Move the witness past the first exposure while keeping every audit position.
    packet[1] = position + 2
    first[2][6:8] = [position, position + 1]
    entry.write_bytes(canonical(packet))
    review(entry, reject="Witnessed fixed-count projection rejected")
    return {"synthetic_witness_position": position, "slots": expected[0], "audit_events": witnessed[-2],
            "aliased_position_refused": True, "late_witness_refused": True}


def replay(lake, seconds):
    deadline = monotonic() + seconds

    def run(*args, reject=None):
        proc = subprocess.run([lake, *args], cwd=ROOT, text=True, capture_output=True,
                              timeout=max(0, deadline - monotonic()))
        diagnostic = proc.stdout + proc.stderr
        if reject is not None:
            require(proc.returncode == 1 and reject in diagnostic, diagnostic)
        elif proc.returncode:
            raise RuntimeError(diagnostic)
        return proc.stdout

    source = originals()
    database = "sample_and_exposure_ledger.sqlite"
    report = decode(source["sample_and_exposure_ledger.json"])
    require(report["ledger_sha256"] == PINNED_INPUTS[database], "Archived report selects another database")
    trust = ArchivedTrust(report)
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
        projected, stats = projection(ledger, report, trust=trust)
        packet = canonical(projected)
        entry = Path(scratch) / "projection.json"
        entry.write_bytes(packet)
        expected = [len(projected[2]), *(stats["partition_exposures"][name] for name in PARTITIONS),
                    stats["outcomes"].get("COMPLETED", 0), report["summary"]["audit"]["events"]]
        require(run(*lean, "--run", HARNESS, str(entry)).strip() == ",".join(map(str, expected)),
                "Lean replay disagrees with the archived campaign projection")
        def review_witness(path, *, reject=None):
            return run(*lean, "--run", HARNESS, "--witnessed", str(path), reject=reject)

        witness_controls = witnessed_controls(projected, expected, Path(scratch) / "witnessed.json", review_witness)
        header, rows = projected[1:]
        first = min(rows, key=lambda row: row[3][5])
        last = max(rows, key=lambda row: row[2][7])
        exposure, feedback = last[2], first[3]
        boundary = {"last_exposure": exposure[7], "first_feedback": feedback[5]}
        require(first[0]["partition"] == "fit" and last[0]["partition"] == "confirmation"
                and exposure[7] + 1 == feedback[5] == header[9], "Unexpected archived feedback boundary")
        # Exchange complete audit pairs while preserving the order within both rows.
        exposure[6:8], feedback[5:7] = feedback[5:7], exposure[6:8]
        header[9] = feedback[5]
        control = Path(scratch) / "interleaved.json"
        control.write_bytes(canonical(projected))
        run(*lean, "--run", HARNESS, str(control), reject="Protected feedback boundary rejected")
    return {
        "format": "geolean-local-fixed-campaign-lineage/1", "original_commit": ORIGINAL_COMMIT,
        "original_bytes": PINNED_INPUTS, "lean_commit": compiler,
        "lake_manifest_sha256": raw_digest((ROOT / "lake-manifest.json").read_bytes()),
        "source_sha256": {name: raw_digest((ROOT / name).read_bytes()) for name in (CHECKER, FIXTURE, HARNESS)},
        "proof_object_sha256": proof_digest,
        "projection_sha256": raw_digest(packet), "audit": declarations, "audit_head": report["summary"]["audit"],
        "fixed_count": stats, "completed_reward_identities": expected[4],
        "protected_feedback_boundary": boundary | {"interleaved_projection_refused": True},
        "witnessed_projection_controls": witness_controls,
        "archived_attestations": {"trust_snapshot": LOCAL_TRUST_PIN, "scope": "historical local trust",
                                  "generation": 1, "protocol": 1, "activation": 1,
                                  "registrations": stats["registered_runs"], "exposures": stats["exposed_specimens"],
                                  "feedback": sum(stats["outcomes"].values())},
        "remaining_obligations": ["independent recorder, signer trust and chronology approval", "external completeness and RNG provenance",
                                  "current shared-FEM candidate record"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--seconds", default=180, type=int)
    args = parser.parse_args()
    print(json.dumps(replay(args.lake, args.seconds), sort_keys=True, indent=2))
