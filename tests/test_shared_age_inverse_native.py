from pathlib import Path
import tarfile

import pytest

from geolean.core.budget import Budget
from geolean.core import shared_age_inverse_native
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.observation_native import render_source
from geolean.core.shared_age_inverse_native import DOCUMENTS, INVENTORY_FORMAT, render_candidate


FIXTURES = Path(__file__).parent / "fixtures"
REQUEST = FIXTURES / "e2e_shared_age/PROOF-REQUEST-E2E-INVERSE-UQ.shared-study.json"
REQUEST_SHA256 = "sha256:139734651fb8b9f543b7384a7f4f54b2881e48845ecc91605ca08f03f1575c2e"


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


def render(files, *, expected=None, request=None, proof_request=None,
           forward_inventory=None, expected_forward_inventory=None):
    path, inventory, selected = files
    original = canonical(inventory)
    path.write_bytes(original)
    return render_candidate(path, expected or raw_digest(original), request or selected,
                            budget=Budget(), proof_request=proof_request, forward_inventory=forward_inventory,
                            expected_forward_inventory=expected_forward_inventory)


@pytest.fixture
def request_files(candidate_files):
    path, inventory, _ = candidate_files
    original = REQUEST.read_bytes()
    assert raw_digest(original) == REQUEST_SHA256
    request = decode(original)
    request_path = path.parent / REQUEST.name
    request_path.write_bytes(original)

    def stage(entry, published):
        raw = (path.parent / entry["path"]).read_bytes()
        output = path.parent / published
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(raw)
        return {**entry, "path": published}

    for role, entry in inventory["files"].items():
        inventory["files"][role] = stage(entry, request["source_roles"][role]["publication_path"])
    for i, history in enumerate(inventory["histories"]):
        history["trajectory"] = stage(history["trajectory"], f"histories/{i}/trajectory.json")
        history["cells"] = [stage(entry, f"histories/{i}/cells/{j}.json")
                            for j, entry in enumerate(history["cells"])]
    inventory["proof_request_sha256"] = REQUEST_SHA256
    return (path, inventory, REQUEST_SHA256), request_path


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


def test_prepared_request_matches_measured_candidate_roles(request_files):
    files, request_path = request_files
    _, inventory, _ = files
    source, measured = render(files, proof_request=request_path)
    assert "theorem certified" in source
    assert measured == {
        **{role: entry["sha256"] for role, entry in inventory["files"].items()},
        **{f"history[{i}]": history["trajectory"]["sha256"]
           for i, history in enumerate(inventory["histories"])},
        **{f"history[{i}].cell[{j}]": entry["sha256"]
           for i, history in enumerate(inventory["histories"]) for j, entry in enumerate(history["cells"])},
    }


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ("request_bytes", "INVERSE_PROOF_REQUEST"),
        ("theorem", "INVERSE_REQUEST_SCOPE"),
        ("wire_version", "INVERSE_REQUEST_VERSION"),
        ("missing_role", "INVERSE_REQUEST_ROLES"),
        ("role_path", "INVERSE_REQUEST_ROLE_PATH"),
        ("available_original", "INVERSE_REQUEST_ORIGINAL"),
        ("history_order", "INVERSE_REQUEST_HISTORY"),
        ("cell_path", "INVERSE_REQUEST_HISTORY_PATH"),
    ],
)
def test_prepared_request_refuses_substitutions_before_reading_originals(request_files, monkeypatch, change, code):
    files, request_path = request_files
    path, inventory, expected = files
    request = decode(request_path.read_bytes())
    if change == "request_bytes":
        request_path.write_bytes(request_path.read_bytes() + b"\n")
    elif change in {"theorem", "wire_version", "missing_role"}:
        if change == "theorem":
            request["expected_theorem"] = "SharedAgeCandidateInput.accepted"
        elif change == "wire_version":
            request["wire_versions"]["inverse_report"] = "a-different-report"
        else:
            del request["source_roles"]["readouts"]
        changed = canonical(request)
        request_path.write_bytes(changed)
        expected = inventory["proof_request_sha256"] = raw_digest(changed)
    elif change == "role_path":
        inventory["files"]["readouts"]["path"] = "same-readouts.csv"
    elif change == "available_original":
        inventory["files"]["fossils"]["sha256"] = raw_digest(b"a different fossil original")
    elif change == "history_order":
        inventory["histories"].reverse()
    else:
        history = inventory["histories"][0]
        history["cells"][0], history["cells"][1] = history["cells"][1], history["cells"][0]

    read = shared_age_inverse_native._read

    def preflight_read(selected, limit):
        assert selected in (path, request_path)
        return read(selected, limit)

    monkeypatch.setattr(shared_age_inverse_native, "_read", preflight_read)
    with pytest.raises(VerificationError) as failure:
        render(files, proof_request=request_path, request=expected)
    assert failure.value.code == code


def test_prepared_request_matches_the_measured_length_of_an_available_original(request_files):
    files, request_path = request_files
    _, inventory, _ = files
    request = decode(request_path.read_bytes())
    request["source_roles"]["fossils"]["available_original"]["bytes"] += 1
    changed = canonical(request)
    request_path.write_bytes(changed)
    inventory["proof_request_sha256"] = raw_digest(changed)
    with pytest.raises(VerificationError) as failure:
        render(files, proof_request=request_path, request=raw_digest(changed))
    assert failure.value.code == "INVERSE_REQUEST_ORIGINAL"


@pytest.fixture
def forward_pair(request_files):
    files, request_path = request_files
    inverse_path, inverse, _ = files
    inverse["exact_discrete_output"] = "1/12"
    root = inverse_path.parent / "forward"
    root.mkdir()
    request = decode(request_path.read_bytes())
    roles = request["shared_study"]["raw_byte_pairs"]
    forward_files, pins = {}, {}
    for role, peer in roles.items():
        inverse_role = peer.removeprefix("inverse.")
        original = inverse["files"][inverse_role]
        raw = (inverse_path.parent / original["path"]).read_bytes()
        name = f"{role}.json"
        (root / name).write_bytes(raw)
        pins[inverse_role] = raw_digest(raw)
        forward_files[role] = {"path": name, "bytes": len(raw), "sha256": pins[inverse_role]}
    for role in ("source", "publication"):
        name = f"{role}.json"
        (root / name).write_bytes(b"{}")
        forward_files[role] = {"path": name, "bytes": 2, "sha256": raw_digest(b"{}")}
    return files, request_path, root / "forward-original-inputs.json", {
        "format": "scicert-e2e-forward-original-publication/1",
        "proof_request_sha256": request["shared_study"]["forward_proof_request"]["sha256"],
        "files": forward_files,
        "inverse_original_pins": pins,
        "requested_fem_bounds": {"discreteOutput": inverse["exact_discrete_output"]},
    }


def render_shared_study(pair, *, expected=None):
    files, request_path, forward_path, forward = pair
    raw = canonical(forward)
    forward_path.write_bytes(raw)
    return render(files, proof_request=request_path, forward_inventory=forward_path,
                  expected_forward_inventory=expected or raw_digest(raw))


def test_paired_forward_uses_the_same_four_originals(forward_pair):
    source, measured = render_shared_study(forward_pair)
    files, request_path, _, forward = forward_pair
    assert (source, measured) == render(files, proof_request=request_path)
    paired = forward["inverse_original_pins"]
    assert {role: measured[role] for role in paired} == paired


def test_observed_interface_uses_same_paired_candidate_without_asserting_admission(forward_pair):
    closed_source, closed_measurements = render_shared_study(forward_pair)
    (path, _, request_sha256), request_path, forward_path, _ = forward_pair
    source, observer, measured = shared_age_inverse_native.render_observed_candidate(
        path, raw_digest(path.read_bytes()), request_sha256, budget=Budget(),
        proof_request=request_path, forward_inventory=forward_path,
        expected_forward_inventory=raw_digest(forward_path.read_bytes()),
    )
    assert measured == closed_measurements
    assert source.split("theorem certified", 1)[0] == closed_source.split("theorem accepted", 1)[0]
    assert "theorem certified (accepted : result.isSome = true)" in source
    assert "#print axioms accepted" not in source
    assert "import InverseCandidateObserved" in observer
    assert 'unless SharedAgeCandidateInput.result.isSome do' in observer


def test_paired_replay_records_the_exact_forward_selection(forward_pair, monkeypatch):
    (path, inventory, request_sha256), request_path, forward_path, forward = forward_pair
    raw, forward_raw = canonical(inventory), canonical(forward)
    path.write_bytes(raw)
    forward_path.write_bytes(forward_raw)
    monkeypatch.setattr(shared_age_inverse_native, "check_owned_source", lambda *args, **kwargs: {})
    report = shared_age_inverse_native.replay(
        path, raw_digest(raw), request_sha256, None, path.parent / "Proof.lean",
        proof_request=request_path, forward_inventory=forward_path, expected_forward_inventory=raw_digest(forward_raw),
    )
    assert report["proof_request_roles_checked"]
    assert report["shared_study_originals"] == {
        "forward_inventory_sha256": raw_digest(forward_raw),
        "paired_inputs": forward["inverse_original_pins"],
    }


@pytest.mark.parametrize(
    ("change", "code"),
    [
        ("inventory", "INVERSE_FORWARD_INVENTORY"),
        ("forward_request", "INVERSE_FORWARD_REQUEST"),
        ("foreign_protocol", "INVERSE_FORWARD_ORIGINAL"),
        ("changed_report_bytes", "INVERSE_FORWARD_ORIGINAL"),
        ("file_length", "INVERSE_FORWARD_ORIGINAL"),
        ("path", "INVERSE_INPUT_PATH"),
        ("functional", "INVERSE_FORWARD_FEM_OUTPUT"),
    ],
)
def test_paired_forward_rejects_changed_shared_originals(forward_pair, change, code):
    _, _, path, forward = forward_pair
    expected = None
    if change == "inventory":
        expected = raw_digest(b"stale forward selection")
    elif change == "forward_request":
        forward["proof_request_sha256"] = raw_digest(b"foreign forward request")
    elif change == "foreign_protocol":
        pin = raw_digest(b"separately selected execution protocol")
        forward["files"]["execution"]["sha256"] = forward["inverse_original_pins"]["protocol"] = pin
    elif change == "changed_report_bytes":
        original = path.parent / forward["files"]["numerical"]["path"]
        raw = original.read_bytes()
        original.write_bytes(raw[:-1] + (b" " if raw.endswith(b"\n") else b"\n"))
    elif change == "file_length":
        forward["files"]["registration"]["bytes"] += 1
    elif change == "path":
        forward["files"]["request"]["path"] = "../request.json"
    else:
        forward["requested_fem_bounds"]["discreteOutput"] = "1/6"
    with pytest.raises(VerificationError) as failure:
        render_shared_study(forward_pair, expected=expected)
    assert failure.value.code == code


def test_forward_inventory_requires_both_the_pin_and_original_request(forward_pair):
    files, request_path, forward_path, _ = forward_pair
    with pytest.raises(VerificationError) as failure:
        render(files, proof_request=request_path, forward_inventory=forward_path)
    assert failure.value.code == "INVERSE_FORWARD_SELECTION"
    with pytest.raises(VerificationError) as failure:
        render(files, forward_inventory=forward_path, expected_forward_inventory=REQUEST_SHA256)
    assert failure.value.code == "INVERSE_FORWARD_REQUEST"
