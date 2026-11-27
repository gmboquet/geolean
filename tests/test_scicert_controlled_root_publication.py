"""Selection controls for the exact current W48 publication wire."""

from copy import deepcopy

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import prepare_scicert_controlled_root_publication as ingress


_SCIENCE = (
    "forward.source", "forward.publication", "inverse.protocol", "inverse.alignment", "inverse.numerical",
    "inverse.request", "inverse.registration", "inverse.affine", "inverse.baseTrajectory", "inverse.basePublication",
    "inverse.chronology", "inverse.readouts", "inverse.publication", "inverse.observationContext", "inverse.fossils",
    "identification", "statistics.execution", "statistics.procedure", "statistics.publication",
    "statistics.witnessedCampaign", "statistics.wordRequest", "statistics.wordTranscript", "statistics.outcomes",
    "inverse.history.0.trajectory", "inverse.history.0.cell.0", "inverse.history.1.trajectory", "inverse.history.1.cell.0",
)
_PARENTS = ((), (0,), (1,), (2,), (1, 2), (1, 3), (4, 5), (4, 5, 6))


def publication():
    retained = {}

    def keep(raw):
        pin = ingress._index(raw)
        retained[pin["sha256"]] = raw
        return pin

    protocol = keep(canonical({"format": "scicert-e2e-geoscience-protocol/0.1",
                               "statistics": {"minimum_joint_coverage": "19/20"}}))
    trust = {"as_of": 10, "expires_at": 30, "issuers": {}, "withdrawn": [], "advisories": []}
    candidate = {name: raw_digest(name.encode()) for name in ("source_digest", "build_digest", "registry_digest")}
    scope = {name: raw_digest(name.encode()) for name in ingress._SCOPE}
    scope.update(candidate=ingress._scicert_identity(candidate), protocol=protocol["sha256"],
                 trust_snapshot=ingress._scicert_identity(trust))

    objects = []

    def ref(payload):
        value = {"kind": "certificate", "schema_version": "0.2", "payload": payload}
        digest = ingress._scicert_identity(value)
        objects.append({"digest": digest, "object": value})
        return {"digest": digest, "kind": "certificate", "schema_version": "0.2"}

    branches = []
    for i, name in enumerate(ingress._BRANCHES):
        parents = [branches[prior] for prior in _PARENTS[i]]
        root = ref({"branch": name, "dependencies": [p["goal"]["root"] for p in parents]})
        branches.append({
            "branch": name, "goal": {"root": root, "profile": "fixture/1", "theorem_name": "Fixture.bound"},
            "upstream": [{"branch": p["branch"], "receipt_sha256": p["receipt"]["sha256"]} for p in parents],
            **{role: keep((name + ":" + role).encode() + (b"\xff" if role == "proof_object" else b""))
               for role in ingress._BRANCH_FILES},
        })
    attached = {**keep(b"original selected study report"), "media_type": "text/plain"}
    root = ref({"dependencies": [b["goal"]["root"] for b in branches], "report": attached})
    graph = keep(canonical({"format": "scicert-bundle/0.2", "objects": objects, "roots": [root],
                           "attachments": [attached]}))
    selector = {"index": 0, "expected": root}
    inputs = [
        {"role": role, **(protocol if role in ("inverse.protocol", "statistics.execution")
                        else keep(role.encode()))}
        for role in _SCIENCE
    ]
    selection_refs = {pin: {"path": f"former/{i}", "sha256": pin} for i, pin in enumerate(retained)}
    request = keep(canonical({"format": ingress.REQUEST_FORMAT, "scope": scope, "graph": graph, "root": selector,
                             "branches": branches, "inputs": inputs, "minimum_coverage": "19/20"}))
    originals = sorted(map(ingress._index, retained.values()), key=lambda row: row["sha256"])
    selected = keep(canonical({"format": ingress.SELECTION_FORMAT, "candidate": candidate, "scope": scope,
                              "request": {"path": "former/request.json", "sha256": request["sha256"]},
                              "originals": selection_refs}))
    trust_pin = keep(canonical(trust))
    manifest = {
        "format": ingress.FORMAT, "request": request, "scope": scope, "graph": graph, "root": selector,
        "originals": originals, "formal_binding": "PENDING", "scientific_qualification": "NOT_ESTABLISHED",
        "candidate": candidate, "selection_sha256": selected["sha256"], "trust_original_sha256": trust_pin["sha256"],
        "evaluation_time": 12, "max_age": 10,
        "authority_originals": sorted([selected, trust_pin], key=lambda row: row["sha256"]),
    }
    return manifest, retained, attached["sha256"]


def prepare(manifest, retained, **options):
    raw = canonical(manifest)
    pins = {
        "expected_publication": raw_digest(raw), "expected_request": manifest["request"]["sha256"],
        "expected_selection": manifest["selection_sha256"], "expected_trust": manifest["trust_original_sha256"],
        "original": lambda pin, size: retained[pin][:size + 1],
    }
    return ingress.prepare_publication(raw, **{**pins, **options})


def test_selected_root_stages_complete_role_inventory_and_owned_lean_source(tmp_path):
    manifest, retained, attachment = publication()
    result, request, source, originals = prepare(manifest, retained)
    assert result["branches"] == decode(request)["branches"]
    assert [item["role"] for item in result["inputs"]] == list(_SCIENCE)
    assert result["graph_attachments"][0]["sha256"] == attachment
    assert result["generated_source"] == ingress._index(source)
    assert b"theorem selected_request_document" in source
    assert result["kernel_checked"] is result["qualified_branch_proofs"] is False
    assert result["scientific_qualification_established"] is False
    assert originals == {**retained, raw_digest(canonical(manifest)): canonical(manifest)}

    store = ContentStore(tmp_path / "store")
    for raw in retained.values():
        store.put_attachment(raw)
    manifest_path = tmp_path / "controlled-study-root-originals.json"
    manifest_path.write_bytes(canonical(manifest))
    output = tmp_path / "output"
    assert ingress.main([
        "--publication", str(manifest_path), "--publication-sha256", raw_digest(canonical(manifest)),
        "--request-sha256", manifest["request"]["sha256"], "--selection-sha256", manifest["selection_sha256"],
        "--trust-sha256", manifest["trust_original_sha256"], "--output", str(output),
    ]) == 0
    assert (output / ingress.PROOF).read_bytes() == source
    assert (output / "root-request.json").read_bytes() == request
    assert decode((output / ingress.MARKER).read_bytes()) == result


def test_selected_root_rejects_unrelated_request_before_opening_originals():
    manifest, retained, _ = publication()
    with pytest.raises(VerificationError, match="SCICERT_CONTROLLED_ROOT_MANIFEST"):
        prepare(manifest, retained, expected_request=raw_digest(b"another request"),
                original=lambda *_: pytest.fail("opened an unselected publication"))


def test_selected_root_rejects_changed_binary_proof_bytes():
    manifest, retained, _ = publication()
    request = decode(retained[manifest["request"]["sha256"]])
    proof = request["branches"][0]["proof_object"]["sha256"]
    retained[proof] = b"x" * len(retained[proof])
    with pytest.raises(VerificationError, match="SCICERT_CONTROLLED_ROOT_ORIGINAL"):
        prepare(manifest, retained)


def test_selected_root_refuses_omitted_graph_attachment_even_with_rebound_inventory():
    manifest, retained, attachment = publication()
    manifest["originals"] = [item for item in manifest["originals"] if item["sha256"] != attachment]
    selected = decode(retained[manifest["selection_sha256"]])
    del selected["originals"][attachment]
    selection = canonical(deepcopy(selected))
    index = ingress._index(selection)
    retained[index["sha256"]] = selection
    manifest["authority_originals"] = sorted([
        item if item["sha256"] != manifest["selection_sha256"] else index for item in manifest["authority_originals"]
    ], key=lambda row: row["sha256"])
    manifest["selection_sha256"] = index["sha256"]
    with pytest.raises(VerificationError, match="SCICERT_CONTROLLED_ROOT_INVENTORY"):
        prepare(manifest, retained)


def test_selected_root_passes_exact_graph_file_to_typed_binding(tmp_path):
    manifest, originals, _ = publication()
    archive = ContentStore(tmp_path / "store")
    for contents in originals.values():
        archive.put_attachment(contents)
    raw = canonical(manifest)
    marker = tmp_path / "controlled-study-root-originals.json"
    marker.write_bytes(raw)
    output = tmp_path / "validated"
    assert ingress.main([
        "--publication", str(marker), "--publication-sha256", raw_digest(raw),
        "--request-sha256", manifest["request"]["sha256"], "--selection-sha256", manifest["selection_sha256"],
        "--trust-sha256", manifest["trust_original_sha256"], "--output", str(output),
    ]) == 0
    assert (output / "root-graph.json").read_bytes() == originals[manifest["graph"]["sha256"]]
    proof = (output / ingress.PROOF).read_bytes()
    assert b'include_str "root-graph.json"' in proof
    assert b'bindPreparedRequest hash selected' in proof
