from collections import Counter
from contextlib import closing
from fractions import Fraction
from hashlib import sha256
import sqlite3

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN, AUDIT_DOMAIN, PARTITIONS, WITNESS_EVENT
from tools.replay_witnessed_campaign import (
    FILES, STATISTICS_FILE, execution_identity, identity, prepare_originals, replay, word_plan,
)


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

TARGETS = ("diffusion_qoi", "reservoir_slow", "reservoir_fast", "history_posterior_probability")
HISTORIES = ("gradual", "pulsed")
MIDPOINTS = {h: dict(zip(TARGETS, values, strict=True)) for h, values in zip(
    HISTORIES, (("1/2", "3/4", "2/3", "1/1"), ("1/2", "1/4", "1/3", "0/1")), strict=True)}


def frozen_statistics(samples, n, *, tamper):
    execution = {
        "candidates": [{"history_id": history} for history in HISTORIES],
        "partitions": {"confirmation": {"campaign_ids": ["fixture"], "observation_ids": [
            sample["source_observation_id"] for sample in samples["confirmation"]]}},
        "statistics": {
            "sample_size": {"N": n, "policy": "FIXED_N", "derived_before_outcomes": True},
            "stopping": {
                "optional_stopping": "UNSUPPORTED_WITHOUT_SEPARATE_PROTOCOL_AND_RISK_ALLOCATION",
                "changes_after_confirmation": "INVALIDATE_CONFIRMATION",
                "rule": f"Execute all predeclared candidates, all N={n} draws per target and all 20 diagnostic campaigns; "
                        "no early success, early failure, retries for new credit or outcome-based selection.",
            },
            "statistical_failure_budget": "1/16" if tamper == "coverage" else "1/20",
        },
    }
    if tamper == "roster":
        execution["partitions"]["confirmation"]["observation_ids"].pop(0)
    proposal = execution_identity(execution)
    execution["identity"] = {"digest": proposal}
    packet = {"format": "scicert-bounded-iid/0.1", "witness": {"degree": 10}, "claim": {
        "format": "scicert-bounded-iid-claim/0.1", "count": n, "support": {"lower": "0/1", "upper": "1/1"},
        "numerical_error": "0/1", "sampling_radius": "1/10", "total_radius": "1/10",
        "risk": "1/64" if tamper == "coverage" else "1/80",
        "target": "common-expectation/v1",
    }}
    projection = {
        "history_order": list(HISTORIES), "posterior_probability_enclosures": {
            h: {"lower": "1/2", "upper": "1/2"} for h in HISTORIES},
        "sampler": {"law": "independent-uniform-u64-per-registered-record/v1", "encoding": "eight-byte-big-endian-lowercase-hex",
                    "first_history_bucket_count": str(2**63), "first_history_probability": "1/2"},
        "absolute_expectation_transport_limit": "0/1", "absolute_expectation_transport_upper": "0/1",
        "per_draw_reservoir_error_limit": "0/1",
        "terminal_enclosures": {h: {t: {"lower": values[t], "upper": values[t]}
                                   for t in TARGETS[1:3]} for h, values in MIDPOINTS.items()},
    }
    if tamper == "posterior":
        projection["posterior_probability_enclosures"]["pulsed"]["upper"] = "3/4"
    procedure = {
        "format": "scicert-e2e-controlled-statistical-procedure/0.5", "protocol_sha256": proposal,
        "fixed_N": n, "targets": list(TARGETS), "sample_identities": samples, "exposure_identities": [], "exposure": {},
        "bounded_iid": {target: packet for target in TARGETS},
        "law": {"format": "scicert-e2e-controlled-statistical-law/0.5", "protocol_sha256": proposal,
                "kind": "fitted-two-history-uniform-grid-pushforward/v1",
                "diffusion_projection": {"exact_mean_at_all_times": "1/2"}, "posterior_projection": projection},
        "premises": {"selection": {"scope": "all-predeclared-candidates-and-targets-no-outcome-selection/v1", "allocated_risk": "0/1"}},
    }
    return execution, procedure


def publish_statistics(execution, procedure, outcomes, *, tamper):
    confirmation = outcomes["confirmation"]
    n = len(confirmation)
    completed = [row for row in confirmation if row["status"] == "COMPLETED"]
    unavailable = n - len(completed)
    rows = {}
    radius = Fraction(1, 10)
    target_risk = procedure["bounded_iid"][TARGETS[0]]["claim"]["risk"]
    risk = 4 * Fraction(target_risk)
    for target in TARGETS:
        lo = sum(Fraction(row["values"][target]) for row in completed) / n
        hi = lo + Fraction(unavailable, n)
        rows[target] = {"count": n, "completed": len(completed), "failed_or_aborted": unavailable,
                        "record_id_first": confirmation[0]["record_id"], "record_id_last": confirmation[-1]["record_id"],
                        "mean_lower": str(lo), "mean_upper": str(hi), "lower": str(lo - radius), "upper": str(hi + radius),
                        "radius": str(radius), "width": str(hi - lo + 2 * radius), "center": None if unavailable else str(lo)}
    report = {
        "format": "scicert-e2e-controlled-statistical-result/0.1", "status": "OPEN",
        "coverage_scope": "all-four-frozen-confirmation-targets-on-one-controlled-law/v1",
        "protocol_sha256": execution["identity"]["digest"], "procedure_sha256": identity(procedure),
        "fixed_N": n, "targets": list(TARGETS), "success_conditioning": False, "independence_assumed": False,
        "failure_outcomes_retained": True, "risk_accounting": {"rule": "four-target-union-bound/v1"},
        "target_risks": {target: target_risk for target in TARGETS},
        "risk_channels": {"calibration": "0/1", "selection": "0/1", "numerical_failure": "0/1", "execution_failure": "0/1",
                          "sampling": str(risk), "numerical_deterministic_error": "0/1", "total": str(risk)},
        "simultaneous_model_conditional_coverage_lower_bound": str(1 - risk), "statistics": {"confirmation": rows},
    }
    if tamper == "interval":
        rows["reservoir_slow"]["upper"] = "2/1"
    if tamper == "risk":
        report["risk_channels"]["execution_failure"] = "1/80"
    if tamper == "endpoint":
        rows["reservoir_fast"]["record_id_last"] = confirmation[-2]["record_id"]
    return report


def make_inputs(folder, *, tamper=None, statistics=False, study_execution=None):
    """Make a GeoLean signed fixture in the SciCert ledger wire format."""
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

    n = 256
    indices = ({part: range(i*n, (i+1)*n) for i, part in enumerate(PARTITIONS)} if statistics
               else {"fit": [0], "calibration": [1], "confirmation": [2, 3]})
    samples = {part: [{"record_id": f"run:{i}", "specimen_identity": f"specimen:{i}", "archive_identity": f"archive:{i}",
                       "exposure_id": f"exposure:{i}", "source_observation_id": f"source:{i}",
                       "campaign_id": "fixture" if part == "confirmation" or not statistics else None,
                       "origin": "controlled-fixed-n-draw"} for i in numbers]
               for part, numbers in indices.items()}
    procedure = {"format": "scicert-e2e-controlled-statistical-procedure/0.5", "sample_identities": samples}
    proposal = identity("fixture-proposal")
    if statistics:
        execution, procedure = frozen_statistics(samples, n, tamper=tamper)
        if study_execution is not None:
            execution = decode(study_execution)
            source = execution["identity"]["digest"]
            procedure["protocol_sha256"] = source
            procedure["law"]["protocol_sha256"] = source
            proposal_pin = identity(procedure["law"]["posterior_projection"])
            procedure["law"]["shared_age_target_projection"] = {"proposal_sha256": proposal_pin}
        proposal = execution["identity"]["digest"]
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
    original_words = (["0000000000000000"] * 128 + ["ffffffffffffffff"] * 127 + [None]
                      if statistics else [observed_word, None])
    words = list(original_words)
    if tamper == "word":
        words[0] = "1123456789abcdef"
    outcomes = {p: [] for p in PARTITIONS}
    for part in PARTITIONS:
        for index, sample in enumerate(samples[part]):
            word = original_words[index] if part == "confirmation" else observed_word
            available = word is not None
            history = "gradual" if available and int(word, 16) < 2**63 else "pulsed"
            values = MIDPOINTS[history].copy() if statistics else {"diffusion_qoi": "1/2"}
            if tamper == "branch" and part == "confirmation" and index == 0:
                values["reservoir_slow"] = "2/3"
            outcome = sample | {"partition": part, "status": "COMPLETED" if available else "FAILED",
                                "diagnostic": None if available else "CONTROLLED_RANDOM_WORD_UNAVAILABLE",
                                "values": values if available else None,
                                "history_draw": {"uniform_u64_be": word, "history_id": history} if available else None}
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
                  "issuer": witness, "source_sha256": plan["source_sha256"], "issued_at": 100, "confirmation_slots": len(words),
                  "unavailable_slots": words.count(None), "independent_issuer_verified": True, "uniform_word_independence_established": False}}
    if tamper == "outcome":
        outcomes["confirmation"][0]["values"] = {"diffusion_qoi": "1/3"}
    for role, document in (("report", report), ("procedure", procedure), ("outcomes", outcomes)):
        (folder / FILES[role]).write_bytes(canonical(document))
    if statistics:
        (folder / "execution-protocol.json").write_bytes(study_execution if study_execution is not None else canonical(execution))
        (folder / STATISTICS_FILE).write_bytes(canonical(publish_statistics(execution, procedure, outcomes, tamper=tamper)))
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


def test_witnessed_statistics_rejects_foreign_execution_before_opening_outcomes(tmp_path):
    pytest.importorskip("cryptography")
    inputs = make_inputs(tmp_path)
    (tmp_path / FILES["outcomes"]).unlink()
    execution = {"statistics": {"statistical_failure_budget": "1/20"}}
    execution["identity"] = {"digest": execution_identity(execution)}
    selected = tmp_path / "execution-protocol.json"
    selected.write_bytes(canonical(execution))
    with pytest.raises(ValueError, match="Execution protocol differs from the signed campaign proposal"):
        replay(tmp_path, *inputs, "/missing/lean", 30, execution_path=selected,
               execution_pin=raw_digest(selected.read_bytes()), statistics_pin=identity("absent"))


def test_signed_campaign_preflight_precedes_both_result_reads(tmp_path):
    pytest.importorskip("cryptography")
    inputs = make_inputs(tmp_path, statistics=True)
    execution = (tmp_path / "execution-protocol.json").read_bytes()
    procedure = (tmp_path / FILES["procedure"]).read_bytes()
    statistics = tmp_path / STATISTICS_FILE
    statistics_pin = raw_digest(statistics.read_bytes())
    statistics.unlink()
    (tmp_path / FILES["outcomes"]).unlink()
    calls = []

    def refuse(checked_execution, checked_procedure):
        calls.append((checked_execution, checked_procedure))
        return False

    with pytest.raises(ValueError, match="preflight refused the authenticated procedure"):
        prepare_originals(tmp_path, *inputs, execution=execution, statistics_pin=statistics_pin,
                          before_outcomes=refuse)
    assert calls == [(execution, procedure)]


def test_accepted_preflight_preserves_exact_witnessed_originals(tmp_path):
    pytest.importorskip("cryptography")
    inputs = make_inputs(tmp_path, statistics=True)
    execution = (tmp_path / "execution-protocol.json").read_bytes()
    procedure = (tmp_path / FILES["procedure"]).read_bytes()
    statistics = (tmp_path / STATISTICS_FILE).read_bytes()
    outcomes = (tmp_path / FILES["outcomes"]).read_bytes()

    def accept(checked_execution, checked_procedure):
        assert (checked_execution, checked_procedure) == (execution, procedure)
        return True

    documents, _, receipt = prepare_originals(
        tmp_path, *inputs, execution=execution, statistics_pin=raw_digest(statistics), before_outcomes=accept,
    )
    assert (documents["execution"], documents["procedure"]) == (execution, procedure)
    assert (documents["statistics"], documents["outcomes"]) == (statistics, outcomes)
    assert receipt["witness"]["confirmation_slots"] == 256
