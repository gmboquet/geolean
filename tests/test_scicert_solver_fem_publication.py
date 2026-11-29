"""Transport controls using archived mathematics and deliberately local publication metadata."""

import json
from pathlib import Path
import tarfile

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_solver_fem_publication as ingress


_ARCHIVE = Path(__file__).parents[1] / "tests/fixtures/e2e_registered_fem/development-inputs.tar.gz"


def index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


@pytest.fixture
def originals():
    with tarfile.open(_ARCHIVE, "r:gz") as archive:
        report, request, registration, affine = [
            archive.extractfile(name).read()
            for name in ("numerical.json", "request.json", "registration.json", "affine.json")
        ]
    numerical = json.loads(report)
    numerical["independent_continuum_reference"] = {"scope": "local transport fixture"}
    numerical["refinement_control"] = {"scope": "local transport fixture"}
    case = numerical["case_id"]
    harness = b"controlled installed harness fixture\n"
    rows = [
        {"id": "harness-source", **index(b"registered harness fixture\n")},
        {"id": "affine-source", **index(affine)},
        {"id": "upstream-fem-forcing", **index(registration)},
    ]

    def protocol(input_rows):
        document = {"case_id": case, "inputs": input_rows}
        document["identity"] = {
            "digest": ingress._protocol_identity(document, None), "algorithm": "scicert-canonical-json-sha256-domain",
        }
        return document

    execution = protocol([{**rows[0], **index(harness)}, *rows[1:]])
    files = {
        "source_protocol": canonical(protocol(rows)), "execution_protocol": canonical(execution),
        "affine_source": affine, "registration": registration, "fem_request": request,
        "numerical_result": canonical(numerical), "harness_source": harness,
        "producer_source": b"local producer fixture\n", "reference_source": b"local independent reference fixture\n",
        **{role: canonical(numerical[field]) for role, field in ingress._REPORT_ROLES.items()},
    }
    bounds = {
        "coordinate_radius": "1/6", "exact_discrete_output": "1/12", "energy_residual_squared": "1/1",
        "candidate_quantity_enclosure": {"lower": "-47/24", "upper": "49/24"},
    }
    prepared_roles = {role: index(files[original]) for role, original in ingress._PREPARATION_ROLES.items()}
    files["formal_preparation"] = canonical({
        "format": "scicert-e2e-solver-fem-proof-input/1",
        "case_id": case, "roles": prepared_roles,
        "selection_sha256": raw_digest(canonical({
            "format": "scicert-e2e-solver-fem-original-selection/1", "roles": prepared_roles,
        })),
        "execution_protocol_identity": execution["identity"]["digest"],
        "formal_intake": "GEOLEAN-IN-E2E-SOLVER-FEM",
        "required_theorem": ingress.THEOREM, "native_replay_established": False,
        "resolved_fem": {
            "format": "scicert-resolved-two-cell-fem-proof-input/1",
            "report_sha256": raw_digest(files["numerical_result"]), "request_sha256": raw_digest(request),
            "numerical": bounds,
        },
        "reference_control": {
            "continuum": numerical["independent_continuum_reference"], "refinement": numerical["refinement_control"],
        },
    })
    files["proof_request"] = canonical({
        "format": "scicert-formal-proof-request/1", "task_id": ingress.REQUEST_TASK,
        "expected_theorem": ingress.THEOREM, "requested_handoff": "GL-E2E-SOLVER-FEM-HANDOFF",
        "original_publication_task": ingress.TASK,
        "case": {"case_id": case, "loads": ["1/1", "2/1"],
                 "expected_continuum_quantity": bounds["candidate_quantity_enclosure"],
                 "expected_discrete_quantity": bounds["exact_discrete_output"],
                 "expected_energy_residual_squared": bounds["energy_residual_squared"]},
        "protocol": {role: index(files[source]) for source, role in ingress._REQUEST_PROTOCOL.items()},
        "registered_sources": {row["id"]: row for row in rows},
    })
    return files


def selected(files, *, capture=None, selected_result=None):
    candidate = raw_digest(b"uninstalled transport fixture")
    selection = {
        "format": ingress.SELECTION, "candidate_sha256": candidate,
        "roles": {role: index(files[role]) for role in ingress._INPUTS},
    }
    if capture is not None:
        selection.update(format=ingress.CAPTURE_SELECTION, capture_sha256=raw_digest(files["pre_native_capture"]),
                         source_commit=capture)
        selection["roles"].update({role: index(files[role]) for role in ingress._CAPTURE_ORIGINALS})
        report = files["numerical_result"] if selected_result is None else selected_result
        selection["roles"]["numerical_result"] = index(report)
    files["producer_selection"] = canonical(selection)
    marker = canonical({
        "format": ingress.FORMAT, "status": "ORIGINALS_PUBLISHED", "task_id": ingress.TASK,
        "candidate_sha256": candidate, "selection_sha256": raw_digest(files["producer_selection"]),
        "command": "python -I -m scicert.evidence.e2e_fem_publication",
        "execution_protocol_identity": json.loads(files["execution_protocol"])["identity"]["digest"],
        "formal_intake": "GEOLEAN-IN-E2E-SOLVER-FEM", "required_theorem": ingress.THEOREM,
        "roles": {role: index(raw) for role, raw in files.items()},
        "native_replay_established": False, "scientific_qualification_established": False,
    })
    by_digest = {raw_digest(raw): raw for raw in files.values()}
    return marker, {
        "expected_publication": raw_digest(marker), "expected_request": raw_digest(files["proof_request"]),
        "expected_candidate": candidate, "expected_selection": raw_digest(files["producer_selection"]),
        "original": lambda pin, size: by_digest[pin][:size + 1],
    }


def test_solver_fem_stages_exact_selected_report_and_request(originals):
    marker, approval = selected(originals)
    result, lean, retained = ingress.prepare_publication(marker, **approval)
    assert result["bounds"] == {"coordinate_radius": "1/6", "discrete_output": "1/12",
                                "lower": "-47/24", "upper": "49/24"}
    assert result["generated_source"] == index(lean)
    assert b"theorem resolved : ResolvedFromOriginal" in lean
    assert result["geolean_declarations"] == ["MixedSquareInput.resolved", "MixedSquareInput.certified"]
    assert result["kernel_checked"] is result["scientific_qualification_established"] is False
    assert retained[raw_digest(marker)] == marker
    assert all(retained[raw_digest(raw)] == raw for raw in originals.values())


def test_solver_fem_rejects_another_candidate_before_opening_any_role(originals):
    marker, approval = selected(originals)
    approval["expected_candidate"] = raw_digest(b"another candidate")
    approval["original"] = lambda *_: pytest.fail("opened against a different selected candidate")
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_SELECTION"):
        ingress.prepare_publication(marker, **approval)


def test_solver_fem_rejects_rebound_packet_with_the_wrong_report_original(originals):
    originals["fem_packet"] = canonical({"foreign": True})
    marker, approval = selected(originals)
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_REPORT"):
        ingress.prepare_publication(marker, **approval)


def installed_capture(files, *, inverse_source=None, fem_request=None):
    source_commit = "b" * 40
    files["captured_inverse_manifest"] = canonical({
        "format": ingress.INVERSE_PUBLICATION, "status": "ORIGINALS_PUBLISHED",
        "source_commit": source_commit if inverse_source is None else inverse_source,
        "proof_request_task": "PROOF-REQUEST-E2E-INVERSE-UQ",
        "entrypoint_sha256": raw_digest(files["harness_source"]),
        "qualification_status": "NOT_QUALIFIED", "native_replay_established": False,
        "originals": {
            "protocol": {"path": "protocol.json", **index(files["execution_protocol"])},
            "request": {"path": "request.json", **index(files["fem_request"] if fem_request is None else fem_request)},
        },
    })
    files["pre_native_capture"] = canonical({
        "format": ingress.CAPTURE, "status": "ORIGINALS_CAPTURED", "source_commit": source_commit,
        "source_protocol_sha256": raw_digest(files["source_protocol"]),
        "inverse_inputs": {"path": "inverse-inputs/original-inputs.json", **index(files["captured_inverse_manifest"])},
        "qualification_status": "NOT_QUALIFIED", "native_replay_established": False,
        "demonstration_established": False,
    })
    return source_commit


def test_solver_fem_accepts_the_exact_capture_pair(originals):
    source_commit = installed_capture(originals)
    marker, approval = selected(originals, capture=source_commit)
    result, _, retained = ingress.prepare_publication(marker, **approval)
    assert result["capture_source_commit"] == source_commit
    assert result["kernel_checked"] is False
    for role in (*ingress._CAPTURE_ORIGINALS, "numerical_result"):
        raw = originals[role]
        assert result["roles"][role] == index(raw)
        assert retained[raw_digest(raw)] == raw


@pytest.mark.parametrize("changes", [{"inverse_source": "a" * 40}, {"fem_request": b"foreign request"}])
def test_solver_fem_rejects_a_rebound_foreign_capture_pair_before_the_report(originals, changes):
    source_commit = installed_capture(originals, **changes)
    marker, approval = selected(originals, capture=source_commit)
    reopen = approval["original"]

    def open_metadata(pin, size):
        assert pin != raw_digest(originals["numerical_result"])
        return reopen(pin, size)

    approval["original"] = open_metadata
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_CAPTURE"):
        ingress.prepare_publication(marker, **approval)


def test_solver_fem_capture_selection_pins_the_exact_numerical_report(originals):
    source_commit = installed_capture(originals)
    marker, approval = selected(originals, capture=source_commit, selected_result=b"another result")
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_SELECTION"):
        ingress.prepare_publication(marker, **approval)
