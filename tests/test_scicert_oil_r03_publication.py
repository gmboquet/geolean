"""Exercise the selected publisher archive without relying on SciCert runtime."""

import json
import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_oil_r03_publication as oil


FIXTURES = Path(__file__).parent / "fixtures/oil_r03_well_controls"


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def selected_archive(output, *, registered_source=None, reselect_projection=None, withhold_model=False):
    files = {
        role: (FIXTURES / f"{role}.json").read_bytes()
        for role in ("schedule", "baseline", "changed", "registration")
    }
    files.update(model=b"controlled fixed well model", calibration=b"controlled meter calibration",
                 projection_source=b"controlled selected evaluator source")
    for role in ("baseline", "changed"):
        document = json.loads(files[role])
        document["source_pins"] = {key: raw_digest(files[key]) for key in ("model", "calibration", "schedule")}
        files[role] = canonical(document)
    registration = json.loads(files["registration"])
    registration["originals"] = {key: raw_digest(files[key]) for key in oil._MODEL_ROLES}
    files["registration"] = canonical(registration)
    projection = json.loads((FIXTURES / "result.json").read_bytes())
    projection.update(registration_sha256=raw_digest(files["registration"]), originals=registration["originals"])
    if reselect_projection is not None:
        reselect_projection(projection)
    files["projection"] = canonical(projection)
    files["proof_request"] = canonical({
        "format": "scicert-formal-proof-request/1", "task_id": oil.REQUEST_TASK, "case": "OIL",
        "regime_cell": "changed_well_and_operating_controls", "interface": "PILOT-OIL-R03",
        "requested_handoff": oil.FORMAL_TASK, "scicert_intake_task": oil.INTAKE_TASK, "wire_formats": oil._WIRE,
        "scope": {"adopted_model_sha256": raw_digest(files["model"]), "adopted_target_sha256": None},
        "publication": {"task": oil.WITNESS_TASK},
        "upstream_receipts": [{"producer": task, "role": "controlled premise"} for task in oil._UPSTREAM],
        "source_builder": {
            "source": {"path": oil._SOURCE, **_index(registered_source or files["projection_source"])},
            "declaration": oil._ADOPTED_DECLARATION,
        },
    })
    candidate = raw_digest(b"controlled selected candidate")
    withheld = raw_digest(files["model"] if withhold_model else b"unopened observation asset")
    files["producer_selection"] = canonical({
        "format": oil.SELECTION, "candidate_sha256": candidate,
        "originals": {role: {"path": f"{role}.orig", "sha256": raw_digest(files[role])} for role in oil._WITNESS},
        "withheld_originals": [{"path": "withheld.orig", "sha256": withheld}],
    })
    roles = {role: _index(payload) for role, payload in files.items()}
    manifest = canonical({
        "format": oil.FORMAT, "status": "ORIGINALS_PREPARED", "case_id": "OIL",
        "regime": "changed_well_and_operating_controls", "task_id": oil.WITNESS_TASK,
        "proof_request_task": oil.REQUEST_TASK, "formal_handoff": oil.FORMAL_TASK, "formal_intake": oil.INTAKE_TASK,
        "required_upstream_handoffs": [task + "-HANDOFF" for task in oil._UPSTREAM],
        "candidate_sha256": candidate, "selection_sha256": roles["producer_selection"]["sha256"],
        **{key: projection[key] for key in ("scope", "issue_time_s", "window_s", "decision")},
        "declared_target_sha256": None, "roles": roles, **dict.fromkeys(oil._FLAGS, False),
    })
    for role, payload in files.items():
        attachment = output / oil._object_path(roles[role]["sha256"])
        attachment.parent.mkdir(parents=True, exist_ok=True)
        attachment.write_bytes(payload)
    path = output / oil.MANIFEST
    path.write_bytes(manifest)
    return path, {
        "publication": raw_digest(manifest), "request": roles["proof_request"]["sha256"],
        "candidate": candidate, "selection": roles["producer_selection"]["sha256"],
    }, roles


def cli_args(path, pins, output):
    flags = [item for role, pin in pins.items() for item in (f"--{role}-sha256", pin)]
    return ["--publication", str(path), "--output", str(output), *flags]


def test_selected_pair_preserves_archive_and_emits_stage_carrying_proof(tmp_path):
    path, pins, roles = selected_archive(tmp_path / "publication")
    staged = tmp_path / "staged"
    assert oil.main(cli_args(path, pins, staged)) == 0
    report = json.loads((staged / "preparation.json").read_bytes())
    assert report["publication_sha256"] == pins["publication"]
    assert report["decision"] == "OUTSIDE_TOLERANCE"
    assert report["stage_decisions"] == {
        "first": {"baseline": "WITHIN_TOLERANCE", "changed": "OUTSIDE_TOLERANCE"},
        "second": {"baseline": "WITHIN_TOLERANCE", "changed": "OUTSIDE_TOLERANCE"},
    }
    assert report["originals"] == roles
    assert report["kernel_checked"] is report["physical_qualification_established"] is False
    for entry in roles.values():
        route = oil._object_path(entry["sha256"])
        assert (staged / route).read_bytes() == (path.parent / route).read_bytes()
    source = (staged / oil.PROOF_SOURCE).read_bytes()
    assert report["proof_source"]["sha256"] == raw_digest(source)
    assert b'("first", .within, .outside), ("second", .within, .outside)' in source


@pytest.mark.parametrize(
    ("options", "error"),
    [
        ({"registered_source": b"different adopted evaluator"}, "OIL_R03_SCICERT_ORIGINALS_REQUEST_SOURCE"),
        ({"withhold_model": True}, "OIL_R03_SCICERT_ORIGINALS_SELECTION"),
    ],
)
def test_bad_preflight_does_not_open_model_and_traces(tmp_path, options, error):
    path, pins, roles = selected_archive(tmp_path / "publication", **options)
    permitted = {entry["sha256"] for role, entry in roles.items() if role in ("producer_selection", "proof_request")}

    def read(pin, size):
        assert pin in permitted, "preflight must not open scientific originals"
        return (path.parent / oil._object_path(pin)).read_bytes()

    with pytest.raises(VerificationError, match=error):
        oil.prepare(path.read_bytes(), original=read, **{"expected_" + key: value for key, value in pins.items()})


def test_selected_archive_rejects_hardlink_alias(tmp_path):
    path, pins, roles = selected_archive(tmp_path / "publication")
    model = path.parent / oil._object_path(roles["model"]["sha256"])
    os.link(model, tmp_path / "same-inode")
    with pytest.raises(SystemExit) as failure:
        oil.main(cli_args(path, pins, tmp_path / "staged"))
    assert failure.value.code == 2
    assert not (tmp_path / "staged").exists()


def test_selected_kernel_replay_refuses_relabelled_adverse_stage(tmp_path):
    lean = os.environ.get("GEOLEAN_TEST_OIL_R03_LEAN")
    if lean is None:
        pytest.skip("Select a Lean runner with the compiled GeoLean Oil R03 imports")

    def relabel(projection):
        projection["stages"][0]["branches"]["changed"]["decision"] = "WITHIN_TOLERANCE"

    for name, mutation in (("original", None), ("relabelled", relabel)):
        manifest, pins, _ = selected_archive(tmp_path / f"{name}-originals", reselect_projection=mutation)
        staged = tmp_path / name
        assert oil.main(cli_args(manifest, pins, staged)) == 0
        proof_object = staged / "OilR03Original.olean"
        result = subprocess.run(
            [lean, f"--root={staged}", "-o", str(proof_object), str(staged / oil.PROOF_SOURCE)],
            capture_output=True, text=True, timeout=30,
        )
        output = result.stdout + result.stderr
        if mutation is None:
            assert result.returncode == 0 and proof_object.is_file(), output
            for declaration in oil.DECLARATIONS:
                assert f"'{declaration}' depends on axioms:" in output
            assert "sorryAx" not in output and "warning:" not in output
        else:
            assert result.returncode != 0 and not proof_object.exists(), output
            assert "Oil R03 original projection replay rejected" in output
