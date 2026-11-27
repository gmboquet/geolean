"""Original statistical publication custody tests with a signed local campaign fixture."""

from copy import deepcopy

import pytest

from geolean.core import owned_library
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import replay_scicert_statistical_publication as publication
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN
from tools.replay_witnessed_campaign import FILES, STATISTICS_FILE, prepare_originals

import test_witnessed_campaign_replay as campaign_fixture


def _role_refs(originals):
    return {role: {"bytes": len(raw), "sha256": raw_digest(raw)} for role, raw in originals.items()}


@pytest.mark.parametrize("control", ("exact", "changed_cohort", "changed_object", "changed_compiler"))
def test_statistical_return_retains_exact_owned_imports(tmp_path, control):
    module = "GeoLean.Statistics.Example"
    environment, compiler = tmp_path / "manifest.json", tmp_path / "lean"
    environment_raw, compiler_raw = b"selected environment manifest", b"selected compiler bytes"
    environment.write_bytes(environment_raw)
    compiler.write_bytes(compiler_raw)
    store = ContentStore(tmp_path / "store")
    source = store.put_attachment(b"namespace Example")
    object_bytes = b"same-run object"
    obj = store.put_attachment(object_bytes)
    binding = {
        "checker_build": raw_digest(b"checker"), "registry": raw_digest(b"registry"),
        "base_environment": raw_digest(environment_raw), "compiler_sha256": raw_digest(compiler_raw),
        "modules": [module], "sources": {module: source},
        "process_command": ["--threads=1"], "method_audits": [],
    }
    cohort = {
        "format": owned_library.FORMAT, "binding": binding,
        "objects": {module: {"bytes": len(object_bytes), "sha256": obj}},
        "compilations": [{
            "module": module, "compiler": "fixture compiler", "source_sha256": source,
            "object_sha256": obj, "accepted": True, "exit_code": 0, "diagnostics_b64": "",
        }],
    }
    manifest = store.put_attachment(canonical(cohort, owned_library.METADATA_LIMITS))
    proof = {
        "checker_build": binding["checker_build"], "registry": binding["registry"],
        "proof_environment": {"manifest_sha256": binding["base_environment"]},
        "input_command": {"compiler_sha256": binding["compiler_sha256"]},
        "owned_library": {"requested_binding_sha256": raw_digest(canonical(binding)), "manifest_sha256": manifest},
        "method_sources": {"GeoLean/Statistics/Example.lean": source},
    }
    receipt = {"preflight": {"kernel_evidence": proof}, "kernel_evidence": deepcopy(proof)}
    if control == "changed_cohort":
        receipt["kernel_evidence"]["owned_library"]["manifest_sha256"] = raw_digest(b"alternate cohort")
    if control == "changed_object":
        key = obj.removeprefix("sha256:")
        (store.root / "attachment" / key[:2] / key[2:]).write_bytes(b"wrong bytes")
    if control == "changed_compiler":
        compiler.write_bytes(b"wrong compiler bytes")

    if control != "exact":
        expected = {
            "changed_cohort": "SCICERT_STATISTICAL_PUBLICATION_RETAINED_IMPORTS",
            "changed_object": "STORE_CORRUPTION",
            "changed_compiler": "differs from the selected bytes",
        }
        error_type = ValueError if control == "changed_compiler" else VerificationError
        with pytest.raises(error_type, match=expected[control]):
            publication.retain_return_imports(receipt, store, environment, compiler)
        return

    raw = publication.retain_return_imports(receipt, store, environment, compiler)
    assert decode(raw) == {
        "format": "scicert-e2e-statistical-coverage-geolean-imports/2",
        "proof_environment_sha256": binding["base_environment"],
        "compiler_sha256": binding["compiler_sha256"],
        "owned_library_manifest_sha256": manifest,
        "modules": {module: {"source_sha256": source, "object_sha256": obj}},
    }
    assert store.get_attachment(binding["base_environment"]) == environment_raw
    assert store.get_attachment(binding["compiler_sha256"]) == compiler_raw


def _archive(tmp_path, monkeypatch, *, corrupt_review):
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
    from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

    frozen_statistics = campaign_fixture.frozen_statistics

    def bind_law(*args, **kwargs):
        execution, procedure = frozen_statistics(*args, **kwargs)
        law = procedure["law"]
        law["identity"] = raw_digest(canonical(law))
        return execution, procedure

    monkeypatch.setattr(campaign_fixture, "frozen_statistics", bind_law)
    source = tmp_path / "signed-campaign"
    pins, approval_path, _, local_pin = campaign_fixture.make_inputs(source, statistics=True)
    approval = decode(approval_path.read_bytes())
    reviewer = "fixture:separate-acquisition-reviewer"
    key = Ed25519PrivateKey.from_private_bytes(bytes([71]) * 32)
    approval["trust_snapshot"]["issuers"][reviewer] = {
        "public_key": key.public_key().public_bytes(Encoding.Raw, PublicFormat.Raw).hex(),
        "valid_from": 0, "valid_until": 1000, "purposes": ["review"],
    }
    approval_raw = canonical(approval)
    approval_path.write_bytes(approval_raw)
    execution = (source / "execution-protocol.json").read_bytes()
    protocol = decode(execution)["identity"]["digest"]
    statistics = (source / STATISTICS_FILE).read_bytes()
    originals, _, campaign = prepare_originals(
        source, pins, approval_path, raw_digest(approval_raw), local_pin, execution=execution,
        statistics_pin=raw_digest(statistics), before_release=lambda *_: True,
    )
    report_raw = (source / FILES["report"]).read_bytes()
    report = decode(report_raw)
    local = {key: report["declared_local_trust"][key] for key in ("as_of", "expires_at", "issuers")}
    law = decode(originals["procedure"])["law"]
    meta = {"candidate": {name: raw_digest(name.encode()) for name in ("source_digest", "build_digest", "registry_digest")},
            "source_commit": "1" * 40, "protocol_identity": protocol}
    originals.update(approval=approval_raw, local_trust=canonical(local), law=canonical(law), report=report_raw,
                     ledger=(source / FILES["ledger"]).read_bytes())
    originals.update({role: canonical({"branch_fixture": role}) for role in publication._LINKS})
    preliminary = {
        "format": "scicert-e2e-statistical-coverage-preflight/1", "candidate": meta["candidate"],
        "protocol_identity": protocol, "outcomes_accessed": False, "law_identity": law.get("identity"),
        "roles": _role_refs({role: originals[role] for role in ("execution", "procedure", *publication._LINKS)}),
    }
    originals["preflight"] = canonical(preliminary)
    meta["preflight_sha256"] = raw_digest(originals["preflight"])
    statement = canonical({
        "format": "scicert-w49-witnessed-acquisition-law-review/1",
        "declared_law_correspondence": "product-uniform-u64-on-ordered-confirmation-slots/v1",
        "originals": {role: raw_digest(originals[original]) for role, original in publication._REVIEW_ROLES.items()},
    })
    subject = raw_digest(statement)
    signature_body = {"subject": subject, "purpose": "review", "signer_id": reviewer, "issued_at": 100}
    signature = key.sign(ATTESTATION_DOMAIN + canonical({**signature_body, "payload_sha256": subject}))
    envelope = {**signature_body,
                "payload": {"bytes": len(statement), "sha256": subject, "media_type": "application/json"},
                "signature": {"bytes": len(signature), "sha256": raw_digest(signature), "media_type": "application/octet-stream"}}
    if corrupt_review:
        signature = bytes([signature[0] ^ 1]) + signature[1:]
        envelope["signature"]["sha256"] = raw_digest(signature)
    originals.update(review_envelope=canonical(envelope), review_payload=statement, review_signature=signature,
                     selection=canonical({"reviewer": reviewer, "review_subject": subject}))
    released = {"campaign": campaign, "statistics_sha256": raw_digest(statistics)}
    originals["campaign_release"] = canonical({
        "format": publication.RELEASE_FORMAT, "status": "AUTHENTICATED_ORIGINALS_RELEASED", **meta,
        "law_identity": law.get("identity"), "campaign_release": released,
        "roles": _role_refs({role: raw for role, raw in originals.items() if role not in publication._LINKS}),
    })
    originals["proof_request"] = canonical({
        "format": "scicert-formal-proof-request/1", "task_id": publication.REQUEST_TASK,
        "requested_handoff": "GL-E2E-STATISTICAL-COVERAGE-HANDOFF",
        "proof_roots": {"preflight": "CoupledPublicationPreflightInput.checked",
                        "publication": "CoupledWitnessedCoverageInput.certified"},
    })
    marker = canonical({
        "format": publication.FORMAT, "status": "ORIGINALS_PREPARED_FOR_FORMAL_REPLAY", **meta,
        "release_sha256": raw_digest(originals["campaign_release"]), "roles": _role_refs(originals),
        "selection": {key: raw_digest(originals[role]) for role, key in publication._LINKS.items()},
        "statistical_documents_sha256": {role: raw_digest(originals[role]) for role in publication._DOCUMENTS},
        "campaign": campaign, "kernel_checked": False, "coverage_established": False,
    })
    path = tmp_path / "statistical-coverage-originals.json"
    path.write_bytes(marker)
    for raw in originals.values():
        hex_pin = raw_digest(raw)[7:]
        original = tmp_path / "store" / "attachment" / hex_pin[:2] / hex_pin[2:]
        original.parent.mkdir(parents=True, exist_ok=True)
        original.write_bytes(raw)
    selected = publication.read_publication(path, raw_digest(marker), raw_digest(originals["proof_request"]))
    return selected, originals, campaign


@pytest.mark.parametrize("case", ("accepted", "refused_preflight", "foreign_review", "foreign_publication"))
def test_statistical_publication_preserves_review_and_native_preflight_order(tmp_path, monkeypatch, case):
    pytest.importorskip("cryptography")
    selected, originals, campaign = _archive(tmp_path, monkeypatch, corrupt_review=case == "foreign_review")
    calls = []

    def authorize(execution, procedure, release):
        assert (execution, procedure) == (originals["execution"], originals["procedure"])
        assert release == {"campaign": campaign, "statistics_sha256": raw_digest(originals["statistics"])}
        calls.append(release)
        return case != "refused_preflight"

    if case in {"foreign_review", "refused_preflight"}:
        selected.path("outcomes").unlink()
        selected.path("statistics").unlink()
        reason = "Invalid acquisition-law review signature" if case == "foreign_review" else "preflight refused"
        with pytest.raises(ValueError, match=reason):
            publication.prepare_campaign(selected, originals["execution"], authorize)
        assert len(calls) == (case == "refused_preflight")
    elif case == "foreign_publication":
        with pytest.raises(ValueError, match="differs from the selected bytes"):
            publication.read_publication(tmp_path / "statistical-coverage-originals.json", raw_digest(b"foreign"),
                                         raw_digest(originals["proof_request"]))
        assert not calls
    else:
        documents, witness, observed = publication.prepare_campaign(selected, originals["execution"], authorize)
        assert observed == campaign and len(calls) == 1
        assert documents == {role: originals[role] for role in publication._DOCUMENTS}
        assert witness[0] == raw_digest(documents["request"])
