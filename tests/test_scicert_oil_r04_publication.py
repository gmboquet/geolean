"""Focused host and kernel controls for the selected Oil R04 publication."""

import json
import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from test_scicert_oil_r03_publication import cli_args
from tools import prepare_scicert_oil_r04_publication as oil


FIXTURE = Path(__file__).parent / "fixtures/oil_r04_produced_water"


def selected_archive(output, *, relabel=False, withheld_model=False):
    files = {"model": b"controlled matched vessel", "calibration": b"controlled same-window meter calibration",
             "projection_source": b"controlled selected vessel evaluator"}
    trace = json.loads((FIXTURE / "swapped-trace.json").read_bytes())
    trace.update({key + "_sha256": raw_digest(files[key]) for key in ("model", "calibration")})
    files["trace"] = canonical(trace)
    registration = json.loads((FIXTURE / "swapped-registration.json").read_bytes())
    registration["originals"] = {key: raw_digest(files[key]) for key in ("model", "calibration", "trace")}
    files["registration"] = canonical(registration)
    projection = json.loads((FIXTURE / "swapped-projection.json").read_bytes())
    projection.update(registration_sha256=raw_digest(files["registration"]), originals=registration["originals"])
    if relabel:
        projection["checks"]["vented"]["decision"] = "WITHIN_TOLERANCE"
        projection["decision"] = "WITHIN_TOLERANCE"
    files["projection"] = canonical(projection) + b"\n"
    files["proof_request"] = canonical({
        "format": "scicert-formal-proof-request/1", "task_id": oil.REQUEST_TASK, "case": "OIL",
        "interface": "PILOT-OIL-R04", "regime_cell": oil._REGIME, "requested_handoff": oil.FORMAL_TASK,
        "scicert_intake_task": oil.INTAKE_TASK, "wire_formats": oil._WIRE,
        "scope": {"adopted_model_sha256": raw_digest(files["model"]), "adopted_target_sha256": None},
        "publication": {"task": oil.WITNESS_TASK},
        "upstream_receipts": [{"producer": task, "role": "controlled premise"} for task in oil._UPSTREAM],
        "source_builder": {"declaration": oil._DECLARATION,
                           "source": {"path": oil._SOURCE, **oil._index(files["projection_source"])}},
    })
    candidate = raw_digest(b"controlled Oil R04 candidate")
    withheld = raw_digest(files["model"] if withheld_model else b"unopened field sensor original")
    files["producer_selection"] = canonical({
        "format": oil.SELECTION, "candidate_sha256": candidate,
        "originals": {role: {"path": f"{role}.bin", "sha256": raw_digest(files[role])} for role in oil._WITNESS},
        "withheld_originals": [{"path": "held-out.bin", "sha256": withheld}],
    })
    roles = {role: oil._index(raw) for role, raw in files.items()}
    for role, raw in files.items():
        path = output / oil._object_path(roles[role]["sha256"])
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
    raw = canonical({
        "format": oil.FORMAT, "status": "ORIGINALS_PREPARED", "case_id": "OIL", "regime": oil._REGIME,
        "task_id": oil.WITNESS_TASK, "proof_request_task": oil.REQUEST_TASK, "formal_handoff": oil.FORMAL_TASK,
        "formal_intake": oil.INTAKE_TASK, "required_upstream_handoffs": [task + "-HANDOFF" for task in oil._UPSTREAM],
        "candidate_sha256": candidate, "selection_sha256": roles["producer_selection"]["sha256"],
        **{key: projection[key] for key in (*oil._SUPPORT, "checks", "decision")},
        "declared_target_sha256": None, "roles": roles, **dict.fromkeys(oil._FLAGS, False),
    })
    path = output / oil.MANIFEST
    path.write_bytes(raw)
    return path, {"publication": raw_digest(raw), "request": roles["proof_request"]["sha256"],
                  "candidate": candidate, "selection": roles["producer_selection"]["sha256"]}, roles


def test_oil_r04_stages_exact_inputs_and_separate_vent_decision(tmp_path):
    source, pins, roles = selected_archive(tmp_path / "publication")
    output = tmp_path / "staged"
    assert oil.main(cli_args(source, pins, output)) == 0
    prepared = json.loads((output / "preparation.json").read_bytes())
    assert prepared["kernel_checked"] is prepared["independent_reference_established"] is False
    assert prepared["checks"]["balance"]["residual_kg_c"] == ["0/1", "0/1"]
    assert prepared["checks"]["discharged"]["decision"] == "WITHIN_TOLERANCE"
    assert prepared["checks"]["vented"]["decision"] == "OUTSIDE_TOLERANCE"
    assert prepared["originals"] == roles and prepared["audit_declarations"] == list(oil.DECLARATIONS)
    for entry in roles.values():
        name = oil._object_path(entry["sha256"])
        assert (output / name).read_bytes() == (source.parent / name).read_bytes()
    assert b"some (.outside, .within, .within, .outside)" in (output / oil.PROOF_SOURCE).read_bytes()


def test_oil_r04_rejects_withheld_alias_before_opening_vessel_originals(tmp_path):
    source, pins, roles = selected_archive(tmp_path / "publication", withheld_model=True)
    opened = []

    def original(pin, size):
        opened.append(pin)
        return (source.parent / oil._object_path(pin)).read_bytes()

    with pytest.raises(VerificationError, match="OIL_R04_SCICERT_ORIGINALS_SELECTION"):
        oil.prepare(source.read_bytes(), original=original, **{"expected_" + key: value for key, value in pins.items()})
    assert opened == [roles["producer_selection"]["sha256"]]


def test_oil_r04_staged_kernel_refuses_relabelled_vent_despite_closed_balance(tmp_path):
    lean = os.environ.get("GEOLEAN_TEST_OIL_R04_LEAN")
    if lean is None:
        pytest.skip("Select a Lean runner with the compiled GeoLean Oil R04 imports")
    for name, relabel in (("original", False), ("relabelled", True)):
        manifest, pins, _ = selected_archive(tmp_path / f"{name}-archive", relabel=relabel)
        staged = tmp_path / name
        assert oil.main(cli_args(manifest, pins, staged)) == 0
        proof_object = staged / "OilR04Original.olean"
        result = subprocess.run(
            [lean, f"--root={staged}", "-o", str(proof_object), str(staged / oil.PROOF_SOURCE)],
            capture_output=True, text=True, timeout=30,
        )
        output = result.stdout + result.stderr
        if relabel:
            assert result.returncode != 0 and not proof_object.exists(), output
            assert "Oil R04 original projection replay rejected" in output
        else:
            assert result.returncode == 0 and proof_object.is_file(), output
            assert all(f"'{declaration}' depends on axioms:" in output for declaration in oil.DECLARATIONS)
            assert "sorryAx" not in output and "warning:" not in output
