#!/usr/bin/env python3
"""Authenticate selected SciCert campaign originals and replay the witnessed words in Lean."""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.codec import canonical, decode, raw_digest
from tools.replay_fixed_campaign import AUDIT_DOMAIN, ArchivedTrust, PARTITIONS, ROOT, campaign_projection, require, verify_signature


FILES = {
    "ledger": "sample_and_exposure_ledger.sqlite",
    "report": "sample_and_exposure_ledger.json",
    "procedure": "controlled_procedure.json",
    "outcomes": "controlled_outcomes.json",
}
PROCEDURE_FORMATS = {f"scicert-e2e-controlled-statistical-procedure/0.{version}" for version in (3, 4, 5)}
APPROVAL_FORMAT = "scicert-confirmation-word-approval/1"
SAMPLE_FIELDS = {"record_id", "archive_identity", "specimen_identity", "exposure_id", "source_observation_id",
                 "campaign_id", "origin"}
OUTCOME_FIELDS = SAMPLE_FIELDS | {"partition", "status", "diagnostic", "values", "encoding_digest", "history_draw"}
DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
KEY = re.compile(r"[0-9a-f]{64}")
WORD = re.compile(r"[0-9a-f]{16}")
SIGNATURE = re.compile(r"[0-9a-f]{128}")
MODULE = "GeoLean.RecordedRun.ConfirmationWords"
HARNESS = "tests/lean/support/ConfirmationWordsReplay.lean"
STATISTICS_FILE = "risk_allocation_and_native_coverage.json"
STATISTICS_MODULE = "GeoLean.Statistics.SharedHistoryCoverage"
STATISTICS_HARNESS = "tests/lean/support/WitnessedStatisticsReplay.lean"


def identity(value):
    return raw_digest(canonical(value))


def execution_identity(execution):
    body = {key: value for key, value in execution.items() if key != "identity"}
    preimage = {"format": "scicert-e2e-geoscience-protocol-identity/0.1", "protocol": body}
    return raw_digest(AUDIT_DOMAIN + canonical(preimage))


def fields(value, expected, detail):
    require(type(value) is dict and set(value) == expected, f"Unexpected {detail} fields")
    return value


def _file_identity(path):
    try:
        details = path.stat()
    except FileNotFoundError:
        return None
    return details.st_dev, details.st_ino


def _protected_originals(paths, pins, statistics_pin):
    """Remember result paths and inodes, including statistics without a selected digest."""
    results = [(paths["outcomes"], pins["outcomes"]), (paths["statistics"], statistics_pin)]
    return [(path, pin, _file_identity(path)) for path, pin in results]


def _campaign_paths(directory):
    return {role: directory / name for role, name in {**FILES, "statistics": STATISTICS_FILE}.items()}


def _require_early_original(path, pin, protected, stream=None):
    if stream is None:
        identity = _file_identity(path)
    else:
        details = os.fstat(stream.fileno())
        identity = details.st_dev, details.st_ino
    for result_path, result_pin, original_identity in protected:
        require((result_pin is None or pin != result_pin) and path.resolve() != result_path.resolve()
                and (identity is None or identity not in (original_identity, _file_identity(result_path))),
                f"Early campaign input {path.name} aliases a protected result")


def measured(path, pin, maximum, *, protected=()):
    require(type(pin) is str and DIGEST.fullmatch(pin), f"Missing independently selected digest for {path.name}")
    if protected:
        _require_early_original(path, pin, protected)
    with path.open("rb") as stream:
        if protected:
            _require_early_original(path, pin, protected, stream)
        raw = stream.read(maximum + 1)
    require(len(raw) <= maximum and raw_digest(raw) == pin, f"Original {path.name} differs from the selected bytes")
    return raw


def word_plan(approval, local_issuers):
    fields(approval, {"format", "issuer", "source_sha256", "trust_snapshot", "now", "max_age"}, "word approval")
    signer, source, now, max_age = (approval[key] for key in ("issuer", "source_sha256", "now", "max_age"))
    require(approval["format"] == APPROVAL_FORMAT and type(signer) is str and bool(signer)
            and type(source) is str and DIGEST.fullmatch(source) and type(now) is int
            and type(max_age) is int and max_age >= 0, "Invalid word authority approval")
    snapshot = approval["trust_snapshot"]
    required = {"as_of", "expires_at", "issuers"}
    require(type(snapshot) is dict and required <= snapshot.keys() <= required | {"withdrawn", "advisories"},
            "Invalid word trust snapshot")
    as_of, expires, issuers = (snapshot[key] for key in ("as_of", "expires_at", "issuers"))
    require(type(as_of) is int and type(expires) is int and 0 <= as_of <= now <= expires
            and now - as_of <= max_age and type(issuers) is dict, "Word trust snapshot is outside its selected clock")
    issuer = fields(issuers.get(signer), {"public_key", "purposes", "valid_from", "valid_until"}, "word issuer")
    require(type(issuer["public_key"]) is str and KEY.fullmatch(issuer["public_key"])
            and type(issuer["purposes"]) is list and "origin" in issuer["purposes"]
            and type(issuer["valid_from"]) is int and type(issuer["valid_until"]) is int
            and 0 <= issuer["valid_from"] <= issuer["valid_until"], "Invalid word origin issuer")
    public_key = bytes.fromhex(issuer["public_key"])
    require(signer not in local_issuers and all(bytes.fromhex(row["public_key"]) != public_key
                                               for row in local_issuers.values()), "Word issuer overlaps local campaign authority")
    restricted = set()
    for key in ("withdrawn", "advisories"):
        identities = snapshot.get(key, [])
        require(type(identities) is list and all(type(item) is str for item in identities), "Invalid word trust restrictions")
        restricted.update(identities)
    fingerprint = raw_digest(public_key)
    require({signer, source, fingerprint}.isdisjoint(restricted), "Restricted word authority")
    plan = {"format": "scicert-confirmation-word-origin-plan/1", "issuer": signer, "source_sha256": source,
            "key_sha256": fingerprint, "encoding": "one-u64-big-endian-or-unavailable-per-registered-confirmation-slot"}
    return plan, issuer, restricted


def bind_roster(procedure, report, plan, campaign, witness):
    require(type(procedure) is dict and procedure.get("format") in PROCEDURE_FORMATS,
            "Witnessed campaign requires the fitted procedure original")
    procedure_id = identity(procedure)
    frozen = report["campaign_protocol"]
    policy = {"format": "scicert-e2e-local-controlled-reward-policy/0.2", "procedure": procedure_id,
              "confirmation_word_plan": plan}
    require(report["procedure_digest"] == procedure_id and report.get("confirmation_word_plan") == plan
            and report["generation_declaration"]["reward_policy"] == identity(policy),
            "Witness plan is outside the frozen generation or procedure")
    samples = fields(procedure["sample_identities"], set(PARTITIONS), "frozen sample roster")
    header, rows = campaign[1:]
    registered = []
    for partition in PARTITIONS:
        require(type(samples[partition]) is list and samples[partition]
                and identity(samples[partition]) == frozen[partition], "Different frozen sample partition")
        for sample in samples[partition]:
            fields(sample, SAMPLE_FIELDS, "frozen sample")
            registered.append((partition, sample))
    require(len(registered) == len(rows) == header[5] and header[8] < witness.position < header[9] < header[10],
            "Unexpected witnessed roster size or lifecycle position")
    for index, ((partition, sample), (declared, run, exposure, _)) in enumerate(zip(registered, rows, strict=True)):
        original_observation = identity({"format": "scicert-e2e-controlled-sample-observation/0.1", "sample": sample})
        require(declared == {"index": index, "partition": partition, "specimen": sample["specimen_identity"],
                             "observation": original_observation}
                and run[1] == sample["record_id"] and run[4] == index and run[5] == declared["specimen"]
                and exposure[4] == original_observation, f"Different registered original at slot {index}")
        require(run[6] == header[8] + 1 + index and run[6] < witness.position < exposure[6],
                f"Witness does not precede opening for registered slot {index}")
    return {"format": "scicert-confirmation-word-origin-request/1", "campaign_sha256": header[0],
            "procedure_sha256": procedure_id, "generation_sha256": header[1], "word_origin_plan": plan,
            "registration_head": witness.previous, "confirmation_sample_sha256": header[4],
            "word_count": len(samples["confirmation"])}


def authenticate_witness(approval, local_issuers, report, procedure, campaign, event):
    plan, issuer, restricted = word_plan(approval, local_issuers)
    request = bind_roster(procedure, report, plan, campaign, event)
    selected = fields(event.payload, {"envelope", "body", "signature", "registered_at"}, "retained word witness")
    envelope, body, signature_hex, registered_at = (selected[key] for key in ("envelope", "body", "signature", "registered_at"))
    subject = identity(request)
    fields(envelope, {"subject", "purpose", "signer_id", "issued_at", "payload", "signature"}, "word attestation")
    fields(body, {"format", "request_sha256", "words"}, "word transcript")
    words = body["words"]
    require(type(registered_at) is int and 0 <= registered_at <= approval["now"]
            and type(signature_hex) is str and SIGNATURE.fullmatch(signature_hex), "Invalid retained word clock or signature")
    require(body["format"] == "scicert-confirmation-word-origin-transcript/1" and body["request_sha256"] == subject
            and type(words) is list and len(words) == request["word_count"]
            and all(word is None or (type(word) is str and WORD.fullmatch(word)) for word in words),
            "Word transcript differs from the registered request")
    signature = bytes.fromhex(signature_hex)
    identifiers = {event.identity, identity(envelope), subject, identity(body), raw_digest(signature),
                   request["campaign_sha256"], request["procedure_sha256"], request["registration_head"],
                   request["generation_sha256"], request["confirmation_sample_sha256"]}
    require(identifiers.isdisjoint(restricted), "Restricted witnessed campaign original")
    verify_signature((canonical(envelope), canonical(body), signature), subject=subject, purpose="origin",
                     signer=plan["issuer"], issuer=issuer, latest=registered_at, label="word origin")
    receipt = {"format": "scicert-confirmation-word-origin-receipt/1", "event": event.identity,
               "request_sha256": subject, "transcript_sha256": identity(body), "attestation_sha256": identity(envelope),
               "issuer": plan["issuer"], "source_sha256": plan["source_sha256"], "issued_at": envelope["issued_at"],
               "confirmation_slots": len(words), "unavailable_slots": sum(word is None for word in words),
               "independent_issuer_verified": True, "uniform_word_independence_established": False}
    require(canonical(report.get("confirmation_word_origin")) == canonical(receipt), "Witness receipt differs from original ledger")
    return request, body, receipt


def bind_outcomes(outcomes, procedure, campaign):
    fields(outcomes, set(PARTITIONS), "outcome partitions")
    rows = iter(campaign[2])
    for partition in PARTITIONS:
        require(type(outcomes[partition]) is list, f"Malformed {partition} outcomes")
        for outcome, sample in zip(outcomes[partition], procedure["sample_identities"][partition], strict=True):
            fields(outcome, OUTCOME_FIELDS, "original outcome")
            _, _, _, feedback = next(rows)
            encoding = identity({key: value for key, value in outcome.items() if key != "encoding_digest"})
            require(all(outcome[key] == sample[key] for key in SAMPLE_FIELDS) and outcome["partition"] == partition
                    and outcome["status"] == feedback[4] and outcome["encoding_digest"] == encoding == feedback[3],
                    f"Original outcome does not match the registered reward for {sample['record_id']}")


def prepare_originals(directory, pins, approval_path, approval_pin, local_trust_pin,
                      *, execution=None, statistics_pin=None, before_outcomes=None, before_release=None,
                      original_paths=None):
    """Authenticate the campaign and run any selected scientific preflight before opening results."""
    selected = execution is not None
    require(selected == (statistics_pin is not None), "Select the execution and statistical originals together")
    require(before_outcomes is None or (selected and callable(before_outcomes)),
            "A publication preflight requires selected statistical originals")
    require(before_release is None or (selected and callable(before_release) and before_outcomes is None),
            "Select at most one preflight for the statistical originals")
    pins = dict(pins)
    if original_paths is None:
        paths = _campaign_paths(directory)
    else:
        require(type(original_paths) is dict and set(original_paths) == {*FILES, "statistics"},
                "Unexpected original campaign paths")
        paths = {role: Path(path) for role, path in original_paths.items()}
    protected = _protected_originals(paths, pins, statistics_pin)
    early_roles = ("report", "procedure", "ledger")
    early = [(paths[role], pins[role]) for role in early_roles]
    for path, pin in [(approval_path, approval_pin), *early]:
        _require_early_original(path, pin, protected)
    if selected:
        provided_execution_pin = raw_digest(execution)
        require(all(provided_execution_pin != pin for _, pin, _ in protected),
                "Early campaign execution aliases a protected result")
    approval = decode(measured(approval_path, approval_pin, 65_536, protected=protected))
    originals = {role: measured(paths[role], pins[role], 64 * 1024 * 1024, protected=protected)
                 for role in early_roles}
    report, procedure = (decode(originals[role]) for role in ("report", "procedure"))
    require(report["ledger_path"] == FILES["ledger"] and report["ledger_sha256"] == pins["ledger"],
            "Report does not select the original ledger")
    trust = ArchivedTrust(report, local_trust_pin)
    with TemporaryDirectory(prefix="geolean-witnessed-campaign-") as scratch:
        folder = Path(scratch)
        ledger = folder / FILES["ledger"]
        ledger.write_bytes(originals["ledger"])
        campaign, stats, event = campaign_projection(ledger, report, trust, witnessed=True)
        request, transcript, receipt = authenticate_witness(approval, trust.issuers, report, procedure, campaign, event)
    packet = canonical(["geolean-witnessed-fixed-campaign-projection/1", event.position, campaign])
    measured_campaign = {"original_sha256": pins, "approval_sha256": approval_pin, "local_trust_sha256": local_trust_pin,
                         "witness": receipt, "witness_position": event.position, "projection_sha256": raw_digest(packet),
                         "fixed_count": stats}
    documents = {}
    if selected:
        execution_doc = decode(execution)
        require(execution_identity(execution_doc) == execution_doc["identity"]["digest"] == report["campaign_protocol"]["protocol"],
                "Execution protocol differs from the signed campaign proposal")
        if before_outcomes is not None:
            require(before_outcomes(execution, originals["procedure"]) is True,
                    "The selected publication preflight refused the authenticated procedure")
        if before_release is not None:
            selection = {"campaign": deepcopy(measured_campaign), "statistics_sha256": statistics_pin}
            require(before_release(execution, originals["procedure"], selection) is True,
                    "The selected publication preflight refused the authenticated campaign")
        documents = {"execution": execution, "procedure": originals["procedure"],
                     "statistics": measured(paths["statistics"], statistics_pin, 4 * 1024 * 1024)}
    outcomes = measured(paths["outcomes"], pins["outcomes"], 4 * 1024 * 1024)
    bind_outcomes(decode(outcomes), procedure, campaign)
    documents.update(projection=packet, request=canonical(request), transcript=canonical(transcript), outcomes=outcomes)
    plan = request["word_origin_plan"]
    witness_pins = (receipt["request_sha256"], request["procedure_sha256"], request["registration_head"],
                    plan["issuer"], plan["source_sha256"], plan["key_sha256"])
    return documents, witness_pins, measured_campaign


def replay(directory, pins, approval_path, approval_pin, local_trust_pin, lake, seconds,
           *, execution_path=None, execution_pin=None, statistics_pin=None, before_outcomes=None):
    selected = execution_path is not None
    require(selected == (execution_pin is not None) == (statistics_pin is not None),
            "Select the execution protocol and both statistical original digests together")
    deadline = monotonic() + seconds

    def run(*args):
        proc = subprocess.run([lake, *args], cwd=ROOT, text=True, capture_output=True,
                              timeout=max(0, deadline - monotonic()))
        if proc.returncode:
            raise RuntimeError(proc.stdout + proc.stderr)
        return proc.stdout.strip()

    execution = None
    if selected:
        protected = _protected_originals(_campaign_paths(directory), pins, statistics_pin)
        execution = measured(execution_path, execution_pin, 4 * 1024 * 1024, protected=protected)
    documents, witness_pins, result = prepare_originals(directory, pins, approval_path, approval_pin, local_trust_pin,
                                                        execution=execution, statistics_pin=statistics_pin,
                                                        before_outcomes=before_outcomes)
    receipt = result["witness"]
    with TemporaryDirectory(prefix="geolean-witnessed-campaign-") as scratch:
        folder = Path(scratch)
        for name, raw in documents.items():
            (folder / f"{name}.json").write_bytes(raw)
        module, harness = (STATISTICS_MODULE, STATISTICS_HARNESS) if selected else (MODULE, HARNESS)
        run("build", "+" + module)
        compiler = run("env", "lean", "--githash")
        counts = run("env", "lean", "-j", "1", "--tstack=65536", "--run", harness, str(folder),
                     *witness_pins)
        expected = list(map(str, (receipt["confirmation_slots"], receipt["unavailable_slots"], result["witness_position"])))
        outputs = counts.split(",")
        require(len(outputs) == (6 if selected else 3) and outputs[:3] == expected,
                "Kernel word replay differs from the verified witness")
    result.update(format="geolean-witnessed-campaign-replay/1", lean_commit=compiler,
                  lake_manifest_sha256=raw_digest((ROOT / "lake-manifest.json").read_bytes()))
    if selected:
        result["statistics"] = {"execution_sha256": execution_pin, "publication_sha256": statistics_pin,
                                "hits": int(outputs[3]), "misses": int(outputs[4]),
                                "unavailable": receipt["unavailable_slots"],
                                "model_conditional_coverage_lower_bound": outputs[5]}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input-directory", type=Path, required=True)
    for role in FILES:
        parser.add_argument(f"--{role}-sha256", required=True)
    parser.add_argument("--approval", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True)
    parser.add_argument("--local-trust-sha256", required=True)
    parser.add_argument("--execution-protocol", type=Path)
    parser.add_argument("--execution-protocol-sha256")
    parser.add_argument("--statistics-sha256")
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    pins = {role: getattr(args, f"{role}_sha256") for role in FILES}
    print(json.dumps(replay(args.input_directory, pins, args.approval, args.approval_sha256,
                            args.local_trust_sha256, args.lake, args.seconds, execution_path=args.execution_protocol,
                            execution_pin=args.execution_protocol_sha256, statistics_pin=args.statistics_sha256),
                     indent=2, sort_keys=True))
