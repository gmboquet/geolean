"""Original package controls for the scoped Oil R02 proof source."""

import os
from pathlib import Path

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_oil_r02_publication as oil


_FIXTURES = Path(__file__).parent / "fixtures" / "oil_r02_fracture_conductance"


def controlled_publication(*, proof_request=None, projection_source=None, projection=None):
    originals = {
        "registration": (_FIXTURES / "registration.json").read_bytes(),
        "trace": (_FIXTURES / "trace.json").read_bytes(),
        "projection": projection if projection is not None else (_FIXTURES / "result.json").read_bytes() + b"\n",
        "constitutive_model": b"controlled smooth parallel plate model",
        "observation_calibration": b"controlled pressure displacement and flow bands",
        "projection_source": projection_source if projection_source is not None else b"controlled projection source",
    }
    if proof_request is None:
        proof_request = canonical({
            "format": "scicert-formal-proof-request/1", "task_id": oil.REQUEST_TASK, "case": "OIL",
            "regime_cell": oil._REGIME, "interface": "PILOT-OIL-R02",
            "requested_handoff": oil.FORMAL_TASK, "scicert_intake_task": oil.INTAKE_TASK, "wire_formats": oil._WIRE,
            "scope": {"adopted_model_sha256": None, "adopted_target_sha256": None},
            "publication": {"task": oil.WITNESS_TASK},
            "upstream_receipts": [{"producer": task, "role": "controlled prerequisite"} for task in oil._UPSTREAM],
            "source_builder": {
                "declaration": "examples.pilots.oil.delivery.fracture_conductance_r02.evaluate_fracture_conductance",
                "source": {"path": "examples/pilots/oil/delivery/fracture_conductance_r02.py",
                           **oil._index(originals["projection_source"])},
            },
        })
    originals["proof_request"] = proof_request
    candidate = raw_digest(b"selected controlled fracture candidate")
    selection = {
        "format": oil.SELECTION, "candidate_sha256": candidate,
        "originals": {role: {"path": "selected/" + role, "sha256": raw_digest(originals[role])}
                      for role in oil._WITNESS_ROLES},
        "withheld_originals": [{"path": "reserved/independent-reference",
                                "sha256": raw_digest(b"absent held-out placeholder")}],
    }
    projected = decode(originals["projection"])
    manifest = {
        "format": oil.FORMAT, "status": "ORIGINALS_PREPARED", "case_id": "OIL", "regime": oil._REGIME,
        "task_id": oil.WITNESS_TASK, "proof_request_task": oil.REQUEST_TASK, "formal_handoff": oil.FORMAL_TASK,
        "formal_intake": oil.INTAKE_TASK, "required_upstream_handoffs": [task + "-HANDOFF" for task in oil._UPSTREAM],
        "candidate_sha256": candidate, "scope": projected["scope"], "stage_windows_s": projected["stage_windows_s"],
        "law": projected["law"], "decision": projected["decision"], "declared_target_sha256": None,
        **{flag: False for flag in oil._FLAGS},
    }
    return manifest, selection, originals


def rebind(manifest, selection, originals):
    originals["producer_selection"] = canonical(selection)
    manifest["selection_sha256"] = raw_digest(originals["producer_selection"])
    manifest["roles"] = {role: oil._index(raw) for role, raw in originals.items()}
    return canonical(manifest)


def args(raw, manifest):
    return {"expected_publication": raw_digest(raw), "expected_request": manifest["roles"]["proof_request"]["sha256"],
            "expected_candidate": manifest["candidate_sha256"], "expected_selection": manifest["selection_sha256"]}


def write_fixture(folder, *, publication=None):
    manifest, selection, originals = controlled_publication() if publication is None else publication
    raw = rebind(manifest, selection, originals)
    for role, payload in originals.items():
        path = folder / oil._object_path(manifest["roles"][role]["sha256"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(payload)
    marker = folder / oil.MANIFEST
    marker.write_bytes(raw)
    return marker, manifest, originals


def command(marker, manifest, output):
    return [
        "--publication", str(marker), "--publication-sha256", raw_digest(marker.read_bytes()),
        "--request-sha256", manifest["roles"]["proof_request"]["sha256"],
        "--candidate-sha256", manifest["candidate_sha256"], "--selection-sha256", manifest["selection_sha256"],
        "--output", str(output),
    ]


def test_stages_exact_raw_projection_and_audits(tmp_path):
    marker, manifest, originals = write_fixture(tmp_path / "publication")
    output = tmp_path / "prepared"
    assert oil.main(command(marker, manifest, output)) == 0
    report = decode((output / "preparation.json").read_bytes())
    proof = (output / oil.PROOF_SOURCE).read_bytes()
    assert (output / oil.MANIFEST).read_bytes() == marker.read_bytes()
    assert report["proof_source"] == {"path": oil.PROOF_SOURCE, **oil._index(proof)}
    assert report["publication_sha256"] == raw_digest(marker.read_bytes())
    assert report["request_sha256"] == raw_digest(originals["proof_request"])
    assert report["candidate_sha256"] == manifest["candidate_sha256"]
    assert report["selection_sha256"] == raw_digest(originals["producer_selection"])
    assert report["stage_decisions"] == {"reference": "WITHIN_TOLERANCE", "changed": "OUTSIDE_TOLERANCE"}
    assert report["decision"] == "OUTSIDE_TOLERANCE" and report["kernel_checked"] is False
    assert all(report[flag] is False for flag in oil._FLAGS if flag != "native_kernel_checked")
    assert report["audit_declarations"] == list(oil.DECLARATIONS)
    for name in oil.DECLARATIONS:
        assert f"#print axioms {name}".encode() in proof
    assert b"replay_eq_some checked" in proof and b"native_decide" not in proof
    for role, payload in originals.items():
        assert (output / oil._object_path(manifest["roles"][role]["sha256"])).read_bytes() == payload
    assert not (output / oil._object_path(raw_digest(b"absent held-out placeholder"))).exists()


@pytest.mark.parametrize("pin", ["publication", "candidate", "request", "selection"])
def test_wrong_independent_pin_refused_before_reading_objects(pin):
    manifest, selection, originals = controlled_publication()
    raw = rebind(manifest, selection, originals)
    expected = args(raw, manifest)
    expected["expected_" + pin] = raw_digest(b"wrong " + pin.encode())

    with pytest.raises(VerificationError, match="OIL_R02_SCICERT_ORIGINALS_MANIFEST"):
        oil.prepare(raw, **expected, original=lambda *_: pytest.fail("opened an unselected object"))


@pytest.mark.parametrize("change", ["held-out-alias", "source-builder", "foreign-datum"])
def test_rebound_package_rejects_invalid_custody_and_support(change):
    manifest, selection, originals = controlled_publication()
    if change == "held-out-alias":
        selection["withheld_originals"][0]["sha256"] = raw_digest(originals["projection"])
    elif change == "source-builder":
        request = decode(originals["proof_request"])
        request["source_builder"]["source"]["sha256"] = raw_digest(b"foreign registered source")
        originals["proof_request"] = canonical(request)
        selection["originals"]["proof_request"]["sha256"] = raw_digest(originals["proof_request"])
    else:
        originals["projection"] = originals["projection"].replace(b"same-elevation", b"foreign-datum")
        selection["originals"]["projection"]["sha256"] = raw_digest(originals["projection"])
    raw = rebind(manifest, selection, originals)
    by_pin = {raw_digest(payload): payload for payload in originals.values()}
    seen = []

    def read(pin, size):
        seen.append(pin)
        return by_pin[pin]

    with pytest.raises(VerificationError, match={
        "held-out-alias": "_SELECTION", "source-builder": "_REQUEST_SOURCE", "foreign-datum": "_PROJECTION",
    }[change]):
        oil.prepare(raw, **args(raw, manifest), original=read)
    metadata = [manifest["selection_sha256"], manifest["roles"]["proof_request"]["sha256"]]
    if change == "held-out-alias":
        assert seen == metadata[:1]
    elif change == "source-builder":
        assert seen == metadata
    else:
        assert seen == metadata + [manifest["roles"][role]["sha256"] for role in ("registration", "trace", "projection")]


@pytest.mark.parametrize("change", ["symlink", "hardlink", "extra"])
def test_package_refuses_links_and_extra_members(change, tmp_path, capsys):
    marker, manifest, originals = write_fixture(tmp_path / "publication")
    named = marker.parent / oil._object_path(manifest["roles"]["projection"]["sha256"])
    if change == "extra":
        (named.parent / "unused").write_bytes(b"unselected member")
    else:
        external = tmp_path / "outside"
        external.write_bytes(originals["projection"])
        named.unlink()
        if change == "symlink":
            named.symlink_to(external)
        else:
            os.link(external, named)
    output = tmp_path / "refused"
    with pytest.raises(SystemExit, match="2"):
        oil.main(command(marker, manifest, output))
    assert not output.exists() and capsys.readouterr().err
