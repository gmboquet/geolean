from pathlib import Path
import tarfile

import pytest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.observation_native import render_source
from geolean.core.shared_age_inverse_native import DOCUMENTS, INVENTORY_FORMAT, render_candidate


FIXTURES = Path(__file__).parent / "fixtures"


@pytest.fixture
def candidate_files(tmp_path):
    def write(filename, raw):
        (tmp_path / filename).write_bytes(raw)
        return {"path": filename, "sha256": raw_digest(raw)}

    registered = FIXTURES / "e2e_registered_fem/development-inputs.tar.gz"
    with tarfile.open(registered) as archive:
        files = {
            role: write(name, archive.extractfile(name).read())
            for role, name in {
                "numerical": "numerical.json", "fem_request": "request.json", "registration": "registration.json",
                "affine_source": "affine.json", "base_trajectory": "history.json", "base_publication": "publication.json",
            }.items()
        }
    observations = FIXTURES / "e2e_observations"
    protocol = decode((observations / "protocol.json").read_bytes())
    for name, role, pin in (
        ("upstream-fem-forcing", "registered-upstream-fem-forcing", files["registration"]["sha256"]),
        ("shared-bp-age-alignment", "registered-shared-bp-acquisition-alignment",
         raw_digest((FIXTURES / "e2e_shared_age/alignment.json").read_bytes())),
    ):
        protocol["inputs"].append({"id": name, "role": role, "sha256": pin})
    algorithm = protocol.pop("identity")["algorithm"]
    protocol_id = raw_digest(b"scicert-core/0.2\0" + canonical({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1", "protocol": protocol,
    }))
    protocol["identity"] = {"algorithm": algorithm, "digest": protocol_id}
    files["protocol"] = write("protocol.json", canonical(protocol))
    files["alignment"] = write("alignment.json", (FIXTURES / "e2e_shared_age/alignment.json").read_bytes())
    context = decode((observations / "context.json").read_bytes())
    context["protocol"] = {"identity": protocol_id, "source_sha256": files["protocol"]["sha256"]}
    files["observation_context"] = write("context.json", canonical(context))
    for role, name in {
        "chronology": "chronology.csv", "readouts": "affine_observations.csv",
        "observation_publication": "publication.json", "fossils": "fossil_counts.csv",
    }.items():
        files[role] = write(role + "-" + name, (observations / name).read_bytes())

    # Deliberate input-shape control. The cells are named distinguishable
    # source buffers and the published report omits the scientific sections.
    names = [row["history_id"] for row in protocol["candidates"]]
    histories, support = [], {}
    for name in names:
        groups = [
            {"readout_group": "fit", "partition": "fit", "possible_shared_ages_bp": [101],
             "witness_shared_age_bp": 101, "certain_shared_ages_bp": [101]},
            {"readout_group": "confirmation", "partition": "confirmation", "possible_shared_ages_bp": [999],
             "witness_shared_age_bp": None, "certain_shared_ages_bp": [999]},
        ]
        cells = [write(f"{name}-{i}.json", canonical({"cell": i, "history": name})) for i in range(4)]
        trajectory = files["base_trajectory"]
        histories.append({"history_id": name, "trajectory": trajectory, "cells": cells})
        support[name] = {
            "trajectory_sha256": trajectory["sha256"], "groups": groups,
            "shared_continuum_support": {"cells": [
                {"trajectory_sha256": cell["sha256"], "groups": groups} for cell in cells
            ]},
        }
    posterior = {"status": "fixture"}
    identification = {
        "protocol_digest": protocol_id, "assessed_history_ids": names,
        "shared_age_support": {"candidate_support": support}, "fitted_shared_age_posterior": posterior,
    }
    files["identification"] = write("identification.json", canonical(identification))
    numerical = decode((tmp_path / "numerical.json").read_bytes())
    report = {
        "format": "scicert-e2e-shared-age-inverse-uq/1", "protocol_digest": protocol_id,
        "alignment_sha256": files["alignment"]["sha256"],
        "continuum_fem_packet_sha256": numerical["identities"]["packet_sha256"],
        "continuum_dyadic_depth": 2, "identification_sha256": files["identification"]["sha256"],
        "fitted_posterior": {"posterior_sha256": raw_digest(canonical(posterior))},
    }
    files["inverse_report"] = write("inverse_uq.json", canonical(report))
    assert set(files) == set(DOCUMENTS)
    request = raw_digest(b"independently selected development request")
    inventory = {
        "format": INVENTORY_FORMAT, "proof_request_sha256": request, "exact_discrete_output": "99/1",
        "files": files, "histories": histories,
    }
    return tmp_path / "original-inputs.json", inventory, request


def render(files, *, expected=None, request=None):
    path, inventory, selected = files
    original = canonical(inventory)
    path.write_bytes(original)
    return render_candidate(path, expected or raw_digest(original), request or selected, budget=Budget())


def test_rendered_candidate_uses_measured_roles_and_fit_age_witnesses(candidate_files):
    source, measured = render(candidate_files)
    _, inventory, _ = candidate_files
    assert measured["inverse_report"] == inventory["files"]["inverse_report"]["sha256"]
    assert measured["history[1].cell[3]"] == inventory["histories"][1]["cells"][3]["sha256"]
    assert "def result := replay wireLimits 4096 16384 custody original witnesses" in source
    assert "theorem accepted : result.isSome = true := by\n  try decide +kernel" in source
    assert "have denied : ¬ (result.isSome = true) := by decide +kernel" in source
    assert "⟨[[101]], [[101]]⟩" in source
    assert "⟨[[101], [999]], [some 101, none]⟩" in source


def test_standalone_observation_template_still_reads_original_csv():
    directory = FIXTURES / "e2e_observations"
    names = ("protocol.json", "context.json", "chronology.csv", "fossil_counts.csv", "publication.json")
    originals = [(directory / name).read_bytes() for name in names]
    source = render_source(*originals, budget=Budget(), fitted=True)
    assert "theorem fittedCertified" in source
    assert raw_digest(originals[2]) in source
    assert raw_digest(originals[3]) in source
@pytest.mark.parametrize(
    ("change", "code"),
    [
        ("inventory", "INVERSE_INVENTORY_DIGEST"),
        ("request", "INVERSE_PROOF_REQUEST"),
        ("fossils", "INVERSE_ARTIFACT_DIGEST"),
        ("cell_order", "INVERSE_CELL_DIGEST"),
        ("path", "INVERSE_INPUT_PATH"),
        ("report", "INVERSE_REPORT_CUSTODY"),
    ],
)
def test_candidate_rejects_changed_original_inputs(candidate_files, change, code):
    path, inventory, _ = candidate_files
    options = {}
    if change == "inventory":
        options["expected"] = raw_digest(b"a different inventory")
    elif change == "request":
        options["request"] = raw_digest(b"a different request")
    elif change == "fossils":
        (path.parent / inventory["files"]["fossils"]["path"]).write_bytes(b"changed specimen")
    elif change == "cell_order":
        inventory["histories"][0]["cells"].reverse()
    elif change == "path":
        inventory["files"]["alignment"]["path"] = "../alignment.json"
    elif change == "report":
        report_path = path.parent / inventory["files"]["inverse_report"]["path"]
        report = decode(report_path.read_bytes())
        report["identification_sha256"] = raw_digest(b"a different identification")
        raw = canonical(report)
        report_path.write_bytes(raw)
        inventory["files"]["inverse_report"]["sha256"] = raw_digest(raw)
    with pytest.raises(VerificationError) as failure:
        render(candidate_files, **options)
    assert failure.value.code == code
