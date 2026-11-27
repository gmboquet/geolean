"""Exact original statements and detached signing preparation for the statistical return."""

from argparse import Namespace
import json

import pytest

from geolean.core import coupled_coverage_handoff, owned_library
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import prepare_scicert_statistical_return as signed_return
from tools import replay_scicert_statistical_publication as publication
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN


def _put(path, raw):
    path.write_bytes(raw)
    return raw_digest(raw)


@pytest.fixture
def replay(tmp_path):
    replay = tmp_path / "replay"
    store = ContentStore(replay / "store")
    publication_store = ContentStore(tmp_path / "store")
    request = {
        "format": "scicert-formal-proof-request/1", "task_id": "PROOF-REQUEST-E2E-STATISTICAL-COVERAGE",
        "requested_handoff": "GL-E2E-STATISTICAL-COVERAGE-HANDOFF",
        "proof_roots": {"preflight": "CoupledPublicationPreflightInput.checked",
                        "publication": "CoupledWitnessedCoverageInput.certified"},
        "open_premises": ["Conditional on the selected observation and sampling law."],
    }
    roles = {}
    for role in {*publication._EARLY, *publication._PROTECTED, *publication._DOCUMENTS, *publication._LINKS}:
        raw = canonical(request) if role == "proof_request" else role.encode()
        roles[role] = {"sha256": publication_store.put_attachment(raw), "bytes": len(raw)}
    protocol, source_commit = raw_digest(b"execution protocol"), "2" * 40
    selection = {key: roles[role]["sha256"] for role, key in publication._LINKS.items()}
    documents = {role: roles[role]["sha256"] for role in publication._DOCUMENTS}
    candidate = {name: raw_digest(name.encode()) for name in ("source_digest", "build_digest", "registry_digest")}
    campaign = {"sealed_identity": raw_digest(b"selected campaign")}
    marker = {
        "format": publication.FORMAT, "status": "ORIGINALS_PREPARED_FOR_FORMAL_REPLAY",
        "candidate": candidate, "source_commit": source_commit, "protocol_identity": protocol,
        "preflight_sha256": roles["preflight"]["sha256"], "release_sha256": roles["campaign_release"]["sha256"],
        "roles": roles, "selection": selection, "campaign": campaign, "statistical_documents_sha256": documents,
        "conditional_coverage_lower_if_warranted": "19/20", "kernel_checked": False, "coverage_established": False,
        "scientific_qualification_established": False,
    }
    publication_path = tmp_path / "statistical-coverage-originals.json"
    publication_pin = _put(publication_path, canonical(marker))
    request_pin = roles["proof_request"]["sha256"]
    (replay / "scicert-statistical-lineage.json").write_bytes(canonical({
        "format": "geolean-scicert-statistical-lineage/1", "publication_sha256": publication_pin,
        "proof_request_sha256": request_pin, "candidate": candidate, "source_commit": source_commit,
        "selection": selection,
    }))

    module = "GeoLean.Statistics.Fixture"
    source_pin = store.put_attachment(b"fixture source")
    object_pin = store.put_attachment(b"fixture object")
    binding = {"modules": [module], "sources": {module: source_pin}}
    cohort = {"format": owned_library.FORMAT, "binding": binding, "objects": {module: {"sha256": object_pin}}}
    cohort_pin = store.put_attachment(canonical(cohort))
    library = {"manifest_sha256": cohort_pin, "requested_binding_sha256": raw_digest(canonical(binding))}
    environment, compiler = raw_digest(b"environment"), raw_digest(b"compiler")
    imports = {
        "format": publication.IMPORTS_FORMAT, "proof_environment_sha256": environment,
        "compiler_sha256": compiler, "owned_library_manifest_sha256": cohort_pin,
        "modules": {module: {"source_sha256": source_pin, "object_sha256": object_pin}},
    }
    imports_pin = _put(replay / "imports.json", canonical(imports))
    evidence = {
        "accepted": True, "kernel_checked": True, "per_input_kernel_proof": True,
        "checker_build": raw_digest(b"checker"), "registry": raw_digest(b"registry"),
        "proof_environment": {"manifest_sha256": environment}, "input_command": {"compiler_sha256": compiler},
        "owned_library": library,
    }
    records = {}
    statements = {
        "preflight": ("Preflight", "CoupledPublicationPreflightInput", "checked",
                      "∃ preflight, checkpoint = some preflight"),
        "publication": ("Proof", "CoupledWitnessedCoverageInput", "certified",
                        "∃ published, result = some published ∧ ∀ retain, published.Coverage retain"),
    }
    for role, (label, namespace, name, proposition) in statements.items():
        theorem = f"{namespace}.{name}"
        source = f"import GeoLean\n\nnamespace {namespace}\n\ntheorem {name} : {proposition} := retained\nend {namespace}\n"
        records[role] = {"theorem": theorem, "kernel_evidence": {
            **evidence, "proof_source_sha256": _put(replay / f"{label}.lean", source.encode()),
            "proof_object_sha256": _put(replay / f"{label}.olean", label.encode()),
            "input_audits": {theorem: {"passed": True}},
        }}
    receipt = {
        **records["publication"], "format": "geolean-coupled-witnessed-coverage-replay/1", "selection": selection,
        "preflight": {**records["preflight"], "originals": {"procedure_sha256": documents["procedure"]}},
        "campaign": campaign, "statistical_documents_sha256": documents,
    }
    report = json.dumps(receipt).encode()
    _put(replay / "report.json", report)
    manifest = coupled_coverage_handoff.build_manifest(receipt, report)
    return Namespace(
        publication=publication_path, publication_sha256=publication_pin, request_sha256=request_pin, replay=replay,
        manifest_sha256=_put(replay / "handoff.json", canonical(manifest)), imports_sha256=imports_pin,
        geolean_revision="4" * 40, origin_issuer="test:operator", review_issuer="test:independent",
        started_at=10, finished_at=20, destination=tmp_path / "return",
    )


@pytest.mark.parametrize("control", (
    "exact", "changed_lineage", "changed_object", "changed_import_inventory", "repinned_statement",
))
def test_prepare_origin_preserves_original_claims_and_lineage(replay, control):
    if control == "changed_lineage":
        (replay.replay / "scicert-statistical-lineage.json").write_bytes(b"foreign lineage")
    if control == "changed_object":
        (replay.replay / "Proof.olean").write_bytes(b"foreign object")
    if control == "changed_import_inventory":
        path = replay.replay / "imports.json"
        imports = decode(path.read_bytes())
        imports["modules"] = {}
        replay.imports_sha256 = _put(path, canonical(imports))
    if control == "repinned_statement":
        path = replay.replay / "Proof.lean"
        source = path.read_text().replace(
            "theorem certified : ∃ published, result = some published ∧ ∀ retain, published.Coverage retain",
            "theorem certified : True",
        )
        report_path = replay.replay / "report.json"
        report = json.loads(report_path.read_bytes())
        report["kernel_evidence"]["proof_source_sha256"] = _put(path, source.encode())
        raw = json.dumps(report).encode()
        _put(report_path, raw)
        manifest = coupled_coverage_handoff.build_manifest(report, raw)
        replay.manifest_sha256 = _put(replay.replay / "handoff.json", canonical(manifest))
    if control != "exact":
        with pytest.raises(VerificationError, match="SCICERT_STATISTICAL_RETURN"):
            signed_return.prepare_origin(replay)
        assert not replay.destination.exists()
        return
    result = signed_return.prepare_origin(replay)
    raw = (replay.destination / "return.json").read_bytes()
    assert result == {"status": "AWAITING_ORIGIN_SIGNATURE", "handoff_sha256": raw_digest(raw)}
    handoff = decode(raw)
    assert handoff["remaining_premises"] == ["Conditional on the selected observation and sampling law."]
    assert handoff["conditional_coverage_lower_if_warranted"] == "19/20"
    for role in ("preflight", "publication"):
        statement = (replay.destination / f"{role}-statement.txt").read_bytes()
        assert handoff["claims"][role]["statement_sha256"] == raw_digest(statement)
    assert decode((replay.destination / "origin-payload.json").read_bytes()) == {
        "format": "scicert-e2e-statistical-coverage-geolean-origin/1", "handoff_sha256": raw_digest(raw),
        "publication_sha256": replay.publication_sha256, "manifest_sha256": replay.manifest_sha256,
    }


@pytest.mark.parametrize("control", ("exact", "foreign_key", "premature_origin"))
def test_prepare_review_requires_exact_origin_signature(tmp_path, replay, control):
    pytest.importorskip("cryptography")
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

    result = signed_return.prepare_origin(replay)
    handoff_pin = result["handoff_sha256"]
    body = (replay.destination / "origin-payload.json").read_bytes()
    envelope = {"subject": handoff_pin, "purpose": "origin", "signer_id": replay.origin_issuer,
                "issued_at": 19 if control == "premature_origin" else 21}
    key = Ed25519PrivateKey.generate()
    signature = key.sign(ATTESTATION_DOMAIN + canonical({**envelope, "payload_sha256": raw_digest(body)}))
    sig_file, origin_file = tmp_path / "origin.sig", tmp_path / "origin.json"
    _put(sig_file, signature)
    origin_pin = _put(origin_file, canonical({
        **envelope, "payload": {"sha256": raw_digest(body), "bytes": len(body), "media_type": "application/json"},
        "signature": {"sha256": raw_digest(signature), "bytes": len(signature), "media_type": "application/octet-stream"},
    }))
    selected = key if control != "foreign_key" else Ed25519PrivateKey.generate()
    args = Namespace(
        handoff=replay.destination / "return.json", handoff_sha256=handoff_pin, origin_attestation=origin_file,
        origin_attestation_sha256=origin_pin, origin_signature=sig_file,
        origin_public_key=selected.public_key().public_bytes_raw().hex(), evaluation_time=30,
        destination=tmp_path / "review.json",
    )
    if control != "exact":
        with pytest.raises(ValueError, match="Invalid .*statistical proof origin"):
            signed_return.prepare_review(args)
        assert not args.destination.exists()
        return
    result = signed_return.prepare_review(args)
    raw = args.destination.read_bytes()
    assert result == {"status": "AWAITING_REVIEW_SIGNATURE", "review_payload_sha256": raw_digest(raw)}
    assert decode(raw) == {
        "format": "scicert-e2e-statistical-coverage-geolean-review/1", "handoff_sha256": handoff_pin,
        "publication_sha256": replay.publication_sha256, "manifest_sha256": replay.manifest_sha256,
        "origin_attestation_sha256": origin_pin,
    }
