from pathlib import Path

import pytest

from geolean.core import e2e_forward_native as native
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError


FIXTURES = Path(__file__).parent / "fixtures"
REQUEST_SHA256 = "sha256:1331228f029a2abaa8328e42f95d11f9385fcaa044a089ab7d441b028c05a1eb"
MAP_SHA256 = "sha256:d801e831f54861bd0f9bd10274b6994c7c43a2e47a98775d9e8adffe316b7606"


@pytest.fixture
def candidate(tmp_path, monkeypatch):
    monkeypatch.syspath_prepend(str(FIXTURES.parents[1] / "tools"))
    import replay_e2e_forward as driver

    base = FIXTURES / "e2e_registered_fem"
    request = base / "PROOF-REQUEST-E2E-FORWARD-UQ.json"
    source_map = base / "E2E-FORWARD-UQ-MAP.json"
    assert raw_digest(request.read_bytes()) == REQUEST_SHA256
    assert raw_digest(source_map.read_bytes()) == MAP_SHA256
    mapping = decode(source_map.read_bytes())
    archived, _, _ = driver.inputs_and_proof()
    source = decode(archived["sourceProtocol"])
    execution = decode(archived["executionProtocol"])
    original_alignment = (FIXTURES / "e2e_shared_age/alignment.json").read_bytes()
    for protocol in (source, execution):
        protocol["inputs"].append({
            "id": "shared-bp-age-alignment", "role": "registered-shared-bp-acquisition-alignment",
            "origin": "controlled", "media_type": "application/json", "path": "data/shared_bp_age_alignment.json",
            "bytes": len(original_alignment), "sha256": raw_digest(original_alignment),
        })
        protocol["identity"]["digest"] = driver.protocol_identity(protocol)
    numerical = decode(archived["numerical"])
    registration = archived["registration"]
    report = driver.publication(source, execution, decode(registration), numerical, raw_digest(registration))
    originals = {
        "source": canonical(source), "execution": canonical(execution), "numerical": archived["numerical"],
        "request": archived["request"], "registration": registration, "publication": canonical(report),
    }

    def retain(name, raw):
        path = tmp_path / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return {"path": name, "bytes": len(raw), "sha256": raw_digest(raw)}

    entries = {role: retain(mapping["source_roles"][role]["publication_path"], raw)
               for role, raw in originals.items()}
    trajectory, _ = driver.trajectory_documents()
    affine = retain("inputs/affine-source.json", trajectory["affine.json"])
    forcing = report["reservoirs"]["registered_reservoir_forcing"]
    inventory = {
        "format": driver.FORWARD_INVENTORY_FORMAT,
        "source_commit": "af537b9287a33d7b4cf42fa0cde952de74151e16",
        "proof_request_sha256": REQUEST_SHA256,
        "producer_source_map_sha256": MAP_SHA256,
        "files": entries,
        "affine_source": affine,
        "affine_source_sha256": affine["sha256"],
        "custody": {
            "diffusionModel": report["diffusion"]["model_sha256"],
            "reservoirModel": report["reservoirs"]["reservoir_model_sha256"],
            "registration": forcing["registration_sha256"], "packet": forcing["fem_packet_sha256"],
            "samplingModel": forcing["sampling_model_sha256"],
        },
        "requested_fem_bounds": {
            "coordinateRadius": "1/6", "discreteOutput": "1/12", "lower": "-47/24", "upper": "49/24",
        },
        "inverse_original_pins": {
            "protocol": entries["execution"]["sha256"], "numerical": entries["numerical"]["sha256"],
            "fem_request": entries["request"]["sha256"], "registration": entries["registration"]["sha256"],
        },
    }
    return driver, tmp_path / "forward-original-inputs.json", inventory, request, source_map


def read(candidate, *, expected=None):
    driver, path, inventory, request, source_map = candidate
    raw = canonical(inventory)
    path.write_bytes(raw)
    return driver.read_candidate(path, expected or raw_digest(raw), request, REQUEST_SHA256, source_map,
                                 budget=Budget())


def test_selected_forward_originals_render_the_owned_kernel_goal(candidate):
    originals, inventory = read(candidate)
    assert {role: raw_digest(raw) for role, raw in originals.items()} == {
        role: entry["sha256"] for role, entry in inventory["files"].items()
    }
    source = native.render_source(originals, inventory["custody"], inventory["requested_fem_bounds"],
                                  budget=Budget())
    assert "theorem certified" in source
    assert "FromOriginal wireLimits 8192 pins original replayed" in source
    assert "⟨sourceBytes, executionBytes, numericalBytes, requestBytes, registrationBytes, publicationBytes⟩" in source


@pytest.mark.parametrize(("change", "error"), [
    ("stale_inventory", "FORWARD_ORIGINAL_DIGEST"),
    ("foreign_request", "FORWARD_INVENTORY"),
    ("foreign_map", "FORWARD_INVENTORY"),
    ("wrong_role_path", "FORWARD_FILE_PATH"),
    ("changed_file", "FORWARD_ORIGINAL_DIGEST"),
    ("changed_registration", "FORWARD_ORIGINAL_PIN"),
    ("changed_affine", "FORWARD_ORIGINAL_PIN"),
    ("foreign_alignment", "FORWARD_ALIGNMENT_PIN"),
])
def test_selected_forward_rejects_changed_originals(candidate, change, error):
    _, inventory_path, inventory, _, _ = candidate
    expected = None
    if change == "stale_inventory":
        expected = raw_digest(b"old forward inventory")
    elif change == "foreign_request":
        inventory["proof_request_sha256"] = raw_digest(b"foreign request")
    elif change == "foreign_map":
        inventory["producer_source_map_sha256"] = raw_digest(b"foreign map")
    elif change == "wrong_role_path":
        inventory["files"]["request"]["path"] = "renamed-request.json"
    elif change == "changed_file":
        path = inventory_path.parent / inventory["files"]["numerical"]["path"]
        raw = path.read_bytes()
        path.write_bytes(raw[:-1] + (b" " if raw.endswith(b"\n") else b"\n"))
    elif change == "changed_registration":
        inventory["files"]["registration"]["sha256"] = raw_digest(b"other registration")
    elif change == "changed_affine":
        inventory["affine_source"]["sha256"] = raw_digest(b"other affine source")
    else:
        entry = inventory["files"]["execution"]
        path = inventory_path.parent / entry["path"]
        protocol = decode(path.read_bytes())
        alignment, = (item for item in protocol["inputs"] if item["id"] == "shared-bp-age-alignment")
        alignment["sha256"] = raw_digest(b"foreign alignment")
        raw = canonical(protocol)
        path.write_bytes(raw)
        entry.update(sha256=raw_digest(raw), bytes=len(raw))

    with pytest.raises(VerificationError) as failure:
        read(candidate, expected=expected)
    assert failure.value.code == error


@pytest.mark.parametrize(("role", "error"), [
    ("samplingModel", "FORWARD_SOURCE_CUSTODY"),
    ("registration", "FORWARD_SOURCE_CUSTODY"),
    ("discreteOutput", "FORWARD_FEM_BOUND"),
])
def test_owned_forward_rejects_forged_custody_or_invalid_bound(candidate, role, error):
    originals, inventory = read(candidate)
    custody, bounds = inventory["custody"], inventory["requested_fem_bounds"]
    if role in custody:
        custody[role] = raw_digest(b"foreign selected original")
    else:
        bounds[role] = "2/24"
    with pytest.raises(VerificationError) as failure:
        native.render_source(originals, custody, bounds, budget=Budget())
    assert failure.value.code == error
