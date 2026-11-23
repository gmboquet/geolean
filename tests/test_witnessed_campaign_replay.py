from collections import Counter
from contextlib import closing
from hashlib import sha256
import sqlite3

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN, AUDIT_DOMAIN, PARTITIONS, WITNESS_EVENT
from tools.replay_witnessed_campaign import FILES, identity, replay, word_plan


SCHEMA = {
    "audit": "seq, previous, kind, payload, digest",
    "lineage_generations": "generation, declaration, attestation, review_payload, review_signature",
    "fixed_n_protocol": "protocol, declaration, sealed, attestation, review_payload, review_signature",
    "e2e_lifecycle_activations": "activation, declaration, attestation, review_payload, review_signature",
    "fixed_n_runs": "run_id, run, protocol, generation, sample_index, specimen, status, declaration, "
                    "attestation, origin_payload, origin_signature",
    "fixed_n_exposures": "exposure, run, specimen, protocol, sample_index",
    "lineage_exposures": "exposure, event_id, generation, source, declaration, attestation, origin_payload, origin_signature",
    "lineage_sources": "source, parents",
    "lineage_feedback": "feedback, event_id, exposure, declaration, attestation, review_payload, review_signature",
    "fixed_n_outcomes": "feedback, run, reward_id, status, outcome_digest",
}


def make_inputs(folder, *, tamper=None):
    """Make GeoLean's four-slot signed fixture in the SciCert ledger wire format."""
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    gen_signer, policy_signer, lifecycle_signer, agent, evaluator, witness = (
        "local:generation-review", "local:protocol-review", "local:lifecycle-review", "local:agent", "local:evaluator",
        "fixture:independent-words",
    )
    signers = {gen_signer: "review", policy_signer: "protocol-commitment", lifecycle_signer: "review",
               agent: "origin", evaluator: "review", witness: "origin"}
    keys = {name: Ed25519PrivateKey.from_private_bytes(sha256(name.encode()).digest()) for name in signers}
    issuers = {name: {"public_key": keys[name].public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex(),
                     "purposes": [purpose], "valid_from": 0, "valid_until": 1000} for name, purpose in signers.items()}
    external = issuers.pop(witness)
    approval = {"format": "scicert-confirmation-word-approval/1", "issuer": witness, "source_sha256": identity("source"),
                "trust_snapshot": {"as_of": 100, "expires_at": 1000, "issuers": {witness: external}},
                "now": 100, "max_age": 300}
    local = {"as_of": 100, "expires_at": 1000, "issuers": issuers}
    local_pin = raw_digest(AUDIT_DOMAIN + canonical(local | {"withdrawn": [], "advisories": []}))
    plan, _, _ = word_plan(approval, issuers)

    def attestation(signer, subject, body):
        raw = canonical(body)
        signing = {"subject": subject, "purpose": signers[signer], "signer_id": signer, "issued_at": 100}
        signature = keys[signer].sign(ATTESTATION_DOMAIN + canonical(signing | {"payload_sha256": raw_digest(raw)}))
        if signer == witness and tamper == "signature":
            signature = bytes([signature[0] ^ 1]) + signature[1:]
        envelope = signing | {"payload": {"sha256": raw_digest(raw), "bytes": len(raw), "media_type": "application/json"},
                              "signature": {"sha256": raw_digest(signature), "bytes": len(signature),
                                            "media_type": "application/octet-stream"}}
        return canonical(envelope), raw, signature

    def proof(signer, document, profile, decision):
        subject = identity(document)
        signed = document | {"format": profile, "declaration": subject, "decision": decision}
        return attestation(signer, subject, signed)

    indices = {"fit": [0], "calibration": [1], "confirmation": [2, 3]}
    samples = {part: [{"record_id": f"run:{i}", "specimen_identity": f"specimen:{i}", "archive_identity": f"archive:{i}",
                       "exposure_id": f"exposure:{i}", "source_observation_id": f"source:{i}",
                       "campaign_id": "fixture", "origin": "controlled-fixed-n-draw"} for i in numbers]
               for part, numbers in indices.items()}
    procedure = {"format": "scicert-e2e-controlled-statistical-procedure/0.5", "sample_identities": samples}
    proposal = identity("fixture-proposal")
    generation = {"format": "scicert-training-generation/0.1", "evaluator": evaluator, "proposal": proposal,
                  "task_policy": identity("policy"), "reward_policy": identity({
                      "format": "scicert-e2e-local-controlled-reward-policy/0.2", "procedure": identity(procedure),
                      "confirmation_word_plan": plan})}
    generation_id = identity(generation)
    roster = [dict(index=i, specimen=sample["specimen_identity"], partition=part, observation=identity({
        "format": "scicert-e2e-controlled-sample-observation/0.1", "sample": sample}))
        for i, (part, sample) in enumerate((part, sample) for part in PARTITIONS for sample in samples[part])]
    campaign = {"format": "scicert-controlled-fixed-n-protocol/0.1", "campaign": "fixture", "protocol": proposal,
                "generation": generation_id, "stopping": {"rule": "fixed-n", "sample_size": len(roster)}, "samples": roster,
                "model": identity("model"), "source": identity("source")} | {p: identity(samples[p]) for p in PARTITIONS}
    protocol = identity(campaign)
    activation = {"format": "scicert-e2e-lifecycle-activation/0.1", "fixed_n_campaign": protocol, "generation": generation_id,
                  "recorder": agent, "method_profile": identity("method-profile")}
    activation_id = identity(activation)

    observed_word = "0123456789abcdef"
    words = ["1123456789abcdef" if tamper == "word" else observed_word, None]
    outcomes = {p: [] for p in PARTITIONS}
    for part in PARTITIONS:
        for sample in samples[part]:
            available = sample["record_id"] != "run:3"
            outcome = sample | {"partition": part, "status": "COMPLETED" if available else "FAILED",
                                "diagnostic": None if available else "CONTROLLED_RANDOM_WORD_UNAVAILABLE",
                                "values": {"diffusion_qoi": "1/2"} if available else None,
                                "history_draw": {"uniform_u64_be": observed_word, "history_id": "gradual"} if available else None}
            outcomes[part].append(outcome | {"encoding_digest": identity(outcome)})
    flat = [row for part in PARTITIONS for row in outcomes[part]]

    folder.mkdir(parents=True, exist_ok=True)
    ledger = folder / FILES["ledger"]
    previous, sequence = None, 0
    with closing(sqlite3.connect(ledger)) as database:
        for table, columns in SCHEMA.items():
            database.execute(f"CREATE TABLE {table} ({columns})")

        def insert(table, *values):
            database.execute(f"INSERT INTO {table} VALUES ({','.join('?' for _ in values)})", values)

        def event(kind, payload):
            nonlocal previous, sequence
            original = canonical({"seq": sequence, "previous": previous, "kind": kind, "payload": payload})
            node = raw_digest(AUDIT_DOMAIN + original)
            insert("audit", sequence, previous, kind, canonical(payload), node)
            sequence += 1
            previous = node
            return node

        insert("lineage_generations", generation_id, canonical(generation),
               *proof(gen_signer, generation, "scicert-training-generation-review/0.1", "ADMIT"))
        event("training-generation-activated", {"generation": generation_id, "evaluator": evaluator})
        insert("fixed_n_protocol", protocol, canonical(campaign), 1,
               *proof(policy_signer, campaign, "scicert-controlled-fixed-n-protocol-commitment/0.1", "FREEZE"))
        event("fixed-n-protocol-frozen", {"protocol_record": protocol, "campaign": "fixture", "protocol": proposal,
                                         "generation": generation_id, "sample_size": len(roster)})
        insert("e2e_lifecycle_activations", activation_id, canonical(activation),
               *proof(lifecycle_signer, activation, "scicert-e2e-lifecycle-review/0.1", "ACTIVATE"))
        event("e2e-lifecycle-activated", {"activation": activation_id, "fixed_n_campaign": protocol,
                                         "method_profile": activation["method_profile"], "generation": generation_id,
                                         "recorder": agent})
        registered = []
        for sample, outcome in zip(roster, flat, strict=True):
            run_values = {"run_id": outcome["record_id"], "protocol": protocol, "generation": generation_id,
                          "sample_index": sample["index"], "specimen": sample["specimen"]}
            declaration = run_values | {"format": "scicert-controlled-fixed-n-run/0.1", "agent": agent, "registered_at": 10}
            run = identity(declaration)
            insert("fixed_n_runs", run_values["run_id"], run, protocol, generation_id, sample["index"], sample["specimen"],
                   outcome["status"], canonical(declaration),
                   *proof(agent, declaration, "scicert-controlled-fixed-n-run-registration/0.1", "REGISTER"))
            event("fixed-n-run-registered", {"run": run} | run_values)
            registered.append((run, run_values["run_id"]))

        request = {"format": "scicert-confirmation-word-origin-request/1", "campaign_sha256": protocol,
                   "procedure_sha256": identity(procedure), "generation_sha256": generation_id, "word_origin_plan": plan,
                   "registration_head": identity("stale") if tamper == "stale" else previous,
                   "confirmation_sample_sha256": campaign["confirmation"], "word_count": len(words)}
        subject = identity(request)
        body = {"format": "scicert-confirmation-word-origin-transcript/1", "request_sha256": subject, "words": words}
        envelope_raw, _, signature = attestation(witness, subject, body)
        envelope = decode(envelope_raw)
        witness_event = event(WITNESS_EVENT, {"envelope": envelope, "body": body, "registered_at": 100,
                                             "signature": signature.hex()})
        exposed = []
        for (run, run_id), sample in zip(registered, roster, strict=True):
            source = sample["observation"]
            lineage = {"event_id": run_id, "generation": generation_id, "source": source, "parents": []}
            declaration = lineage | {"format": "scicert-training-exposure/0.1", "agent": agent, "exposed_at": 20}
            exposure = identity(declaration)
            insert("lineage_sources", source, canonical([]))
            insert("lineage_exposures", exposure, run_id, generation_id, source, canonical(declaration),
                   *proof(agent, declaration, "scicert-training-exposure-record/0.1", "RECORD"))
            insert("fixed_n_exposures", exposure, run, sample["specimen"], protocol, sample["index"])
            event("training-exposure-recorded", {"exposure": exposure} | lineage)
            event("fixed-n-run-exposed", {"exposure": exposure, "run": run, "run_id": run_id,
                                         "specimen": sample["specimen"], "partition": sample["partition"]})
            exposed.append(exposure)
        for (run, run_id), exposure, outcome in zip(registered, exposed, flat, strict=True):
            outcome_summary = {"status": outcome["status"], "reward_id": outcome["encoding_digest"],
                               "diagnostic": outcome["diagnostic"]}
            declaration = {"format": "scicert-training-feedback/0.1", "event_id": run_id + ":feedback", "exposure": exposure,
                           "feedback": outcome_summary, "feedback_at": 30}
            feedback = identity(declaration)
            insert("lineage_feedback", feedback, declaration["event_id"], exposure, canonical(declaration),
                   *proof(evaluator, declaration, "scicert-training-feedback-record/0.1", "RECORD"))
            insert("fixed_n_outcomes", feedback, run, outcome_summary["reward_id"], outcome_summary["status"], identity(outcome_summary))
            event("training-feedback-recorded", {"feedback": feedback, "event_id": declaration["event_id"],
                                                 "exposure": exposure, "generation": generation_id})
            event("fixed-n-outcome-recorded", {"feedback": feedback, "run": run, "run_id": run_id,
                                              "reward_id": outcome_summary["reward_id"], "status": outcome_summary["status"]})
        event("fixed-n-campaign-sealed", {"protocol_record": protocol, "sample_size": len(roster),
                                         "declared_scope_complete": True, "global_completeness_established": False})
        database.commit()

    stats = {"protocol_record": protocol, "campaign": "fixture", "sample_size": len(roster), "registered_runs": len(roster),
             "exposed_specimens": len(roster), "partition_exposures": {p: len(samples[p]) for p in PARTITIONS},
             "outcomes": dict(Counter(row["status"] for row in flat)), "declared_scope_complete": True, "sealed": True}
    report = {"format": "scicert-e2e-controlled-fixed-n-ledger-report/0.1", "ledger_path": FILES["ledger"],
              "ledger_sha256": raw_digest(ledger.read_bytes()), "campaign_protocol": campaign, "campaign_protocol_digest": protocol,
              "generation_declaration": generation, "procedure_digest": identity(procedure), "confirmation_word_plan": plan,
              "lifecycle_declaration": activation, "lifecycle_activation": {"activation": activation_id},
              "declared_local_trust": local | {"snapshot_identity": local_pin},
              "summary": {"audit": {"events": sequence, "head": previous}, "fixed_n": stats,
                          "exposures": len(roster), "feedback": len(roster)},
              "confirmation_word_origin": {"format": "scicert-confirmation-word-origin-receipt/1", "event": witness_event,
                  "request_sha256": subject, "transcript_sha256": identity(body), "attestation_sha256": identity(envelope),
                  "issuer": witness, "source_sha256": plan["source_sha256"], "issued_at": 100, "confirmation_slots": 2,
                  "unavailable_slots": 1, "independent_issuer_verified": True, "uniform_word_independence_established": False}}
    if tamper == "outcome":
        outcomes["confirmation"][0]["values"] = {"diffusion_qoi": "1/3"}
    for role, document in (("report", report), ("procedure", procedure), ("outcomes", outcomes)):
        (folder / FILES[role]).write_bytes(canonical(document))
    chosen = folder / "word-approval.json"
    chosen.write_bytes(canonical(approval))
    pins = {role: raw_digest((folder / name).read_bytes()) for role, name in FILES.items()}
    return pins, chosen, raw_digest(chosen.read_bytes()), local_pin


@pytest.mark.parametrize("case,reason", [
    ("signature", "Invalid word origin signature"),
    ("stale", "Word transcript differs from the registered request"),
    ("outcome", "Original outcome does not match the registered reward"),
])
def test_witnessed_replay_rejects_changed_originals_before_lean(tmp_path, case, reason):
    pytest.importorskip("cryptography")
    inputs = make_inputs(tmp_path, tamper=case)
    if case != "outcome":
        (tmp_path / FILES["outcomes"]).unlink()
    with pytest.raises(ValueError, match=reason):
        replay(tmp_path, *inputs, "/missing/lean", 30)
