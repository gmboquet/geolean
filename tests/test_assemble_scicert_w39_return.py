"""Exercise the detached-signature boundary without using a live candidate or issuer."""

import base64
from types import SimpleNamespace

import pytest

from geolean.core import proof_environment
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.lean_audit import audit_declaration
from geolean.core.store import ContentStore
from tools import assemble_scicert_w39_return as assembly
from tools import prepare_scicert_w39_return as preparation
from tools.replay_fixed_campaign import ATTESTATION_DOMAIN


def _put_json(path, value):
    raw = canonical(value)
    path.write_bytes(raw)
    return raw_digest(raw)


def _signature(args, directory, key, role, body, handoff_pin, when):
    fields = {"subject": handoff_pin, "purpose": role, "signer_id": role, "issued_at": when}
    payload_pin = raw_digest(body)
    signature = key.sign(ATTESTATION_DOMAIN + canonical(fields | {"payload_sha256": payload_pin}))
    signature_path = directory / f"{role}-signature.bin"
    signature_path.write_bytes(signature)
    envelope = directory / f"{role}-attestation.json"
    pin = _put_json(envelope, fields | {
        "payload": {"sha256": payload_pin, "bytes": len(body), "media_type": "application/json"},
        "signature": {"sha256": raw_digest(signature), "bytes": len(signature), "media_type": "application/octet-stream"},
    })
    setattr(args, f"{role}_attestation", envelope)
    setattr(args, f"{role}_attestation_sha256", pin)
    setattr(args, f"{role}_signature", signature_path)


def _packet(tmp_path, check, *, same_key=False):
    pytest.importorskip("cryptography")
    from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey

    capture = tmp_path / "capture"
    store = ContentStore(capture / "store")

    def retain(value):
        return store.put_attachment(canonical(value))

    compiler_raw = b"Synthetic assembler test compiler"
    compiler_pin = store.put_attachment(compiler_raw)
    version = "Synthetic Lean fixture"
    environment = store.put_attachment(proof_environment.canonical({
        "format": proof_environment.FORMAT,
        "platform": {"machine": "test", "system": "test"},
        "compiler": {"version": version, "relative_path": "toolchain/bin/lean"},
        "trust": {"mode": "measured-binary-TCB", "source_rebuild_established": False,
                  "publisher_authentication_established": False, "limits": []},
        "inventory": {**dict.fromkeys(("toolchain", "project", "toolchain/bin", "project/.lake",
                                        "project/.lake/packages"), {"type": "directory"}),
                      "toolchain/bin/lean": {"type": "file", "bytes": len(compiler_raw), "sha256": compiler_pin,
                                             "executable": True}},
    }))
    claims = {role: {"declaration": name, "statement_sha256": store.put_attachment(name.encode())}
              for role, name in preparation.CLAIMS[check].items()}
    diagnostic = "".join(f"'{name}' depends on axioms: [propext]\n" for name in preparation.CLAIMS[check].values())
    diagnostic_pin = store.put_attachment(diagnostic.encode())
    module = "GeoLean.AssemblyFixture"
    axiom = f"{module}.method"
    statement = f"'{axiom}' does not depend on any axioms\n".encode()
    module_source = store.put_attachment(b"Synthetic owned module source")
    module_object = b"Synthetic owned module object"
    module_pin = store.put_attachment(module_object)
    library = {
        "checker_build": raw_digest(b"Checker build"), "registry": raw_digest(b"Checker registry"),
        "base_environment": environment, "compiler_sha256": compiler_pin, "process_command": ["-j1"],
        "modules": [module], "method_audits": [axiom], "sources": {module: module_source},
    }
    library_pin = retain({"format": "geolean-owned-library/0.1", "binding": library,
                          "objects": {module: {"bytes": len(module_object), "sha256": module_pin}},
                          "compilations": [{"module": module, "compiler": version, "source_sha256": module_source,
                                            "object_sha256": module_pin, "accepted": True, "exit_code": 0,
                                            "diagnostics_b64": base64.b64encode(statement).decode("ascii")}]})
    imports = retain({"format": f"{assembly.WIRE}-imports/2", "proof_environment_sha256": environment,
                      "compiler_sha256": compiler_pin, "owned_library_manifest_sha256": library_pin,
                      "modules": {module: {"source_sha256": module_source, "object_sha256": module_pin}}})
    context = {
        "check_id": check, "source_commit": "1" * 40, "geolean_revision": "2" * 40, "profile": "synthetic",
        **{f"{role}_sha256": raw_digest(role.encode())
           for role in ("publication", "proof_request", "original_inventory", "execution")},
        "candidate": {f"{key}_digest": raw_digest(key.encode()) for key in ("source", "build", "registry")},
        "proof_environment_sha256": environment, "claims": claims,
        "upstream": {task: {"handoff_sha256": store.put_attachment((task + " handoff").encode()),
                            "proof_root_sha256": store.put_attachment((task + " root").encode())}
                     for task in sorted(preparation.UPSTREAM)},
        "remaining_premises": ["Synthetic fixture has no empirical claim."],
        "owned_imports": {"manifest_sha256": library_pin, "library_binding_sha256": raw_digest(canonical(library)),
                          "checker_build": library["checker_build"], "registry": library["registry"]},
    }
    if check == "W39-LANG01":
        context["public_check_sha256"] = raw_digest(b"Synthetic original public check")
    proof = {"compiler_sha256": compiler_pin, "import_inventory_sha256": imports, "axiom_log_sha256": diagnostic_pin,
             "proof_source_sha256": store.put_attachment(b"Synthetic proof input source"),
             "proof_object_sha256": store.put_attachment(b"Synthetic proof input object"),
             "fixture_sha256": retain({"format": f"{assembly.WIRE}-fixture/2", **context})}
    command = {"argv": ["lean", "Proof.lean"], "format": f"{assembly.WIRE}-command/1",
               "proof_environment_sha256": environment, **{name: proof[name] for name in assembly.COMMAND_FIELDS[1:]}}
    proof["command_sha256"] = retain(command)
    clock = {"started_at": 100, "finished_at": 102}
    replay = retain({"format": f"{assembly.WIRE}-checked-replay/2", "status": "COMPLETED", **context, **proof,
                     "exit_code": 0, **clock, "named_axiom_audits": {
                         role: audit_declaration(diagnostic, row["declaration"]) for role, row in claims.items()}})
    measured = {"kind": "input", "argv": command["argv"], "returncode": 0, "timed_out": False,
                "compiler_sha256": compiler_pin, "source_sha256": proof["proof_source_sha256"],
                "object_sha256": proof["proof_object_sha256"], "environment_sha256": environment,
                "diagnostics_sha256": diagnostic_pin}
    measurement = retain({**measured, "execution_sha256": raw_digest(canonical(measured))})
    capture_pin = _put_json(capture / "capture.json", {
        "format": preparation.CAPTURE, "status": "AWAITING_INDEPENDENT_ATTESTATIONS", "task_id": f"GL-{check}-HANDOFF",
        "binding_sha256": raw_digest(b"Synthetic request binding"), "replay_sha256": replay,
        "compiler_measurement_sha256": measurement, "observed_utc": clock,
    })
    origin = tmp_path / "origin"
    original = preparation.prepare_origin(SimpleNamespace(capture=capture, capture_sha256=capture_pin,
                                          destination=origin, origin_issuer="origin", review_issuer="review"))
    origin_key = Ed25519PrivateKey.generate()
    review_key = origin_key if same_key else Ed25519PrivateKey.generate()
    trust = {"as_of": 101, "expires_at": 129, "issuers": {
        role: {"public_key": key.public_key().public_bytes_raw().hex(), "purposes": [role],
               "valid_from": 90, "valid_until": 129} for role, key in (("origin", origin_key), ("review", review_key))}}
    snapshot = tmp_path / "trust.json"
    args = SimpleNamespace(capture=capture, origin=origin, origin_context_sha256=original["origin_context_sha256"],
                           trust_snapshot=snapshot, trust_sha256=_put_json(snapshot, trust), evaluation_time=115,
                           max_age=30, destination=tmp_path / "review.json")
    _signature(args, tmp_path, origin_key, "origin", (origin / "origin-payload.json").read_bytes(),
               original["handoff_sha256"], 103)
    return args, review_key, original["handoff_sha256"], module_pin


@pytest.mark.parametrize("check", ("W39-LANG01", "W39-LANG02", "W39-LANG03"))
def test_emit_exact_case_return(tmp_path, check):
    args, review_key, handoff_pin, owned_object_pin = _packet(tmp_path, check)
    reviewed = assembly.prepare_review(args)
    body = args.destination.read_bytes()
    assert reviewed["review_payload_sha256"] == raw_digest(body)
    assert decode(body)["origin_attestation_sha256"] == args.origin_attestation_sha256
    _signature(args, tmp_path, review_key, "review", body, handoff_pin, 104)
    args.destination = tmp_path / "return"
    assembled = assembly.assemble(args)
    approval_raw = (args.destination / "approval.json").read_bytes()
    approval = decode(approval_raw)
    assert assembled["approval_sha256"] == raw_digest(approval_raw)
    assert approval["format"] == f"{assembly.WIRE}-approval/2" and approval["check_id"] == check
    assert ("public_check_sha256" in approval) == (check == "W39-LANG01")
    store = ContentStore(args.destination / "store")
    assert store.get_attachment(handoff_pin) == (args.origin / "handoff.json").read_bytes()
    assert store.get_attachment(owned_object_pin) == b"Synthetic owned module object"


def test_refuse_same_key_for_both_issuers(tmp_path):
    args, *_ = _packet(tmp_path, "W39-LANG02", same_key=True)
    with pytest.raises(VerificationError, match="INDEPENDENCE"):
        assembly.prepare_review(args)
    assert not args.destination.exists()


def test_refuse_review_before_origin(tmp_path):
    args, key, handoff_pin, _ = _packet(tmp_path, "W39-LANG01")
    assembly.prepare_review(args)
    _signature(args, tmp_path, key, "review", args.destination.read_bytes(), handoff_pin, 102)
    args.destination = tmp_path / "return"
    with pytest.raises(VerificationError, match="TIME"):
        assembly.assemble(args)
    assert not args.destination.exists()


def test_refuse_withdrawn_owned_proof(tmp_path):
    args, _, _, owned_object_pin = _packet(tmp_path, "W39-LANG03")
    trust = decode(args.trust_snapshot.read_bytes())
    args.trust_sha256 = _put_json(args.trust_snapshot, trust | {"advisories": [owned_object_pin]})
    with pytest.raises(VerificationError, match="RESTRICTED"):
        assembly.prepare_review(args)
    assert not args.destination.exists()


def test_emit_empirical_return_without_issuer_entries(tmp_path):
    signed, _, _, owned_object_pin = _packet(tmp_path, "W39-LANG01")
    capture_raw = (signed.capture / "capture.json").read_bytes()
    replay_pin = decode(capture_raw)["replay_sha256"]
    snapshot = tmp_path / "empty-trust.json"
    trust = {"as_of": 101, "expires_at": 129, "issuers": {}}
    args = SimpleNamespace(capture=signed.capture, capture_sha256=raw_digest(capture_raw),
                           trust_snapshot=snapshot, trust_sha256=_put_json(snapshot, trust), evaluation_time=115,
                           max_age=30, destination=tmp_path / "empirical")
    result = assembly.assemble_empirical(args)
    approval_raw = (args.destination / "approval.json").read_bytes()
    approval = decode(approval_raw)
    assert result["status"] == "EMPIRICAL_RETURN_ASSEMBLED"
    assert result["approval_sha256"] == raw_digest(approval_raw)
    assert approval["format"] == f"{assembly.WIRE}-empirical-approval/1"
    assert approval["replay_sha256"] == replay_pin
    assert "public_check_sha256" in approval
    assert not {"handoff_sha256", "origin_attestation_sha256", "review_attestation_sha256"} & approval.keys()
    store = ContentStore(args.destination / "store")
    assert store.get_attachment(owned_object_pin) == b"Synthetic owned module object"

    args.destination = tmp_path / "restricted"
    args.trust_sha256 = _put_json(snapshot, trust | {"advisories": [replay_pin]})
    with pytest.raises(VerificationError, match="RESTRICTED"):
        assembly.assemble_empirical(args)
    assert not args.destination.exists()
