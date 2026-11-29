import os
from pathlib import Path

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_oil_r01_publication as oil


def _point(value):
    return [f"{value}/1", f"{value}/1"]


def _mass(liquid, gas):
    return {phase: {component: _point(value) for component, value in zip(("a", "b"), amount, strict=True)}
            for phase, amount in (("liquid", liquid), ("gas", gas))}


def _fixture():
    candidate = raw_digest(b"selected installed fixture")
    scope = {"compartment_id": "reservoir", "geometry_id": "mesh", "frame": "local",
             "time_epoch": "origin", "energy_reference_id": "reference"}
    shared = {"scope": scope, "window_s": ["0/1", "60/1"],
              "transfer_convention": "OUTWARD_POSITIVE_INTERVAL_INTEGRALS"}
    files = {"model": b"controlled two-phase model", "well_controls": b"controlled single control interval",
             "balance_source": b"controlled registered host source"}
    files["trace"] = canonical({
        "format": oil._WIRE["original_trace"], **shared,
        "opening": {"phase_components_kg": _mass((8, 6), (2, 4)),
                    "rock_internal_energy_j": _point(200), "fluid_internal_energy_j": _point(100)},
        "closing": {"phase_components_kg": _mass((7, 4), (2, 3)),
                    "rock_internal_energy_j": _point(202), "fluid_internal_energy_j": _point(90)},
        "lane_transfers": {"production": {"outward_phase_components_kg": _mass((1, 2), (0, 1)),
                                         "outward_energy_j": _point(10)},
                           "heating": {"outward_energy_j": _point(-2)}},
    }) + b"\n"
    roots = {role: raw_digest(files[role]) for role in ("model", "well_controls", "trace")}
    files["registration"] = canonical({
        "format": oil._WIRE["selected_registration"], **shared,
        "phase_ids": ["liquid", "gas"], "component_ids": ["a", "b"],
        "lanes": {"production": {"kind": "well_enthalpy", "support_id": "well-1"},
                  "heating": {"kind": "boundary_heat", "support_id": "face-1"}},
        "component_tolerances_kg": {"a": "0/1", "b": "0/1"}, "energy_tolerance_j": "0/1",
        **{role + "_sha256": pin for role, pin in roots.items()},
    }) + b"\n"
    files["proof_request"] = canonical({
        "format": "scicert-formal-proof-request/1", "task_id": oil.REQUEST_TASK, "case": "OIL",
        "regime_cell": oil._REGIME, "interface": "PILOT-OIL-R01", "requested_handoff": oil.FORMAL_TASK,
        "scicert_intake_task": oil.INTAKE_TASK, "wire_formats": oil._WIRE,
        "scope": {"adopted_model_sha256": roots["model"], "adopted_target_sha256": None},
        "publication": {"task": oil.WITNESS_TASK},
        "upstream_receipts": [{"producer": task, "role": "controlled upstream requirement"} for task in oil._UPSTREAM],
        "source_builder": {"declaration": "examples.pilots.oil.delivery.compositional_thermal_r01.evaluate_compositional_thermal",
                           "source": {"path": "examples/pilots/oil/delivery/compositional_thermal_r01.py",
                                      **oil._index(files["balance_source"])}},
    })
    files["producer_selection"] = canonical({
        "format": oil.SELECTION, "candidate_sha256": candidate, "withheld_originals": [],
        "originals": {role: {"path": role + ".bin", "sha256": raw_digest(files[role])} for role in oil._WITNESS_INPUTS},
    })

    def channel(unit):
        return {"unit": unit, "residual": _point(0), "tolerance": "0/1", "absolute_residual_upper": "0/1",
                "decision": "WITHIN_TOLERANCE"}

    files["balance"] = canonical({
        "format": oil._WIRE["result"], **shared, "registration_sha256": raw_digest(files["registration"]),
        "originals": roots, "component_mass": {"a": channel("kg"), "b": channel("kg")},
        "total_energy": channel("J"), "decision": "WITHIN_TOLERANCE",
        "native_kernel_checked": False, "physical_qualification_established": False,
    })
    manifest = {
        "format": oil.FORMAT, "status": "ORIGINALS_PREPARED", "case_id": "OIL", "regime": oil._REGIME,
        "task_id": oil.WITNESS_TASK, "proof_request_task": oil.REQUEST_TASK, "formal_handoff": oil.FORMAL_TASK,
        "formal_intake": oil.INTAKE_TASK, "required_upstream_handoffs": [task + "-HANDOFF" for task in oil._UPSTREAM],
        "candidate_sha256": candidate, "selection_sha256": raw_digest(files["producer_selection"]),
        "scope": scope, "window_s": shared["window_s"], "decision": "WITHIN_TOLERANCE", "declared_target_sha256": None,
        "roles": {role: oil._index(raw) for role, raw in files.items()}, **{flag: False for flag in oil._EVIDENCE_FLAGS},
    }
    return manifest, files


def write_fixture(directory):
    """Create a fabricated original publication for the stager controls."""
    manifest, files = _fixture()
    for role, raw in files.items():
        path = directory / oil._object_path(manifest["roles"][role]["sha256"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    marker = directory / oil.MANIFEST
    marker.write_bytes(canonical(manifest))
    return marker, manifest, files


def _arguments(marker, manifest, output):
    return ["--publication", str(marker), "--publication-sha256", raw_digest(marker.read_bytes()),
            "--request-sha256", manifest["roles"]["proof_request"]["sha256"],
            "--candidate-sha256", manifest["candidate_sha256"], "--selection-sha256", manifest["selection_sha256"],
            "--output", str(output)]


def test_stages_the_exact_four_pins_and_host_report_without_replay(tmp_path):
    marker, manifest, originals = write_fixture(tmp_path / "publication")
    output = tmp_path / "prepared"
    assert oil.main(_arguments(marker, manifest, output)) == 0
    assert (output / oil.MANIFEST).read_bytes() == marker.read_bytes()
    prepared = decode((output / "preparation.json").read_bytes())
    source = (output / oil.PROOF_SOURCE).read_text()
    assert f"import {oil.METHOD}" in source and "decide +kernel" in source and "native_decide" not in source
    assert "matchesReport registrationBytes traceBytes reportBytes wireLimits selected = true" in source
    assert prepared["status"] == "PROOF_SOURCE_PREPARED" and prepared["kernel_checked"] is False
    assert prepared["proof_source"]["sha256"] == raw_digest(source.encode())
    assert prepared["audit_declarations"] == list(oil.DECLARATIONS)
    assert all(f"#print axioms {name}" in source for name in oil.DECLARATIONS)
    for role, field in (("registration", "registrationSha256"), ("model", "modelSha256"),
                        ("well_controls", "wellControlsSha256"), ("trace", "traceSha256")):
        assert f'{field} := "{manifest["roles"][role]["sha256"]}"' in source
    for role, raw in originals.items():
        assert (output / oil._object_path(manifest["roles"][role]["sha256"])).read_bytes() == raw


def test_wrong_request_and_candidate_stop_before_payload_open():
    manifest, originals = _fixture()
    calls = []

    def read(pin, size):
        calls.append(pin)
        return next(raw for raw in originals.values() if raw_digest(raw) == pin)

    def prepare(**changed):
        raw = canonical(manifest)
        provided = {"expected_publication": raw_digest(raw), "expected_candidate": manifest["candidate_sha256"],
                    "expected_request": manifest["roles"]["proof_request"]["sha256"],
                    "expected_selection": manifest["selection_sha256"], "original": read, **changed}
        return oil.prepare(raw, **provided)

    with pytest.raises(VerificationError, match="OIL_R01_SCICERT_ORIGINALS_MANIFEST"):
        prepare(expected_candidate=raw_digest(b"another candidate"))
    with pytest.raises(VerificationError, match="OIL_R01_SCICERT_ORIGINALS_MANIFEST_ROLES"):
        prepare(expected_request=raw_digest(b"another request"))
    assert calls == []

    request = decode(originals["proof_request"])
    request["upstream_receipts"].pop()
    originals["proof_request"] = canonical(request)
    manifest["roles"]["proof_request"] = oil._index(originals["proof_request"])
    with pytest.raises(VerificationError, match="OIL_R01_SCICERT_ORIGINALS_REQUEST"):
        prepare()
    assert calls == [manifest["roles"]["proof_request"]["sha256"], manifest["selection_sha256"]]


@pytest.mark.parametrize("defect", ("hardlink", "symlink", "unknown"))
def test_file_custody_refuses_links_and_extra_objects(defect, tmp_path, capsys):
    marker, manifest, originals = write_fixture(tmp_path / "publication")
    pin = manifest["roles"]["trace"]["sha256"]
    trace = marker.parent / oil._object_path(pin)
    if defect == "unknown":
        (trace.parent / "extra").write_bytes(b"unselected fixture")
    else:
        elsewhere = tmp_path / "external.bin"
        elsewhere.write_bytes(originals["trace"])
        trace.unlink()
        if defect == "hardlink":
            os.link(elsewhere, trace)
        else:
            trace.symlink_to(elsewhere)
    output = tmp_path / "refused"
    with pytest.raises(SystemExit, match="2"):
        oil.main(_arguments(marker, manifest, output))
    assert not output.exists()
    assert capsys.readouterr().err
