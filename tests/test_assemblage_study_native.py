from pathlib import Path
from types import SimpleNamespace

import pytest

from geolean.core import assemblage_study_native as native
from geolean.core.assemblage_study_native import MODULE, REPORT_PREFIX, render_source
from geolean.core.budget import Budget, Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import replay_assemblage_study as cli


@pytest.fixture
def study_inputs():
    originals = {}

    def add(raw):
        digest = raw_digest(raw)
        originals[digest] = raw
        return {"sha256": digest, "bytes": len(raw)}

    packet = add(b"\x00\xff")
    acquisition = add(b"acquisition")
    genealogy = add(b"genealogy")
    selection = {
        "format": "geolean-original-assemblage-study/1",
        "packet": packet,
        "evidence": [genealogy, acquisition],
        "observation_register": add(b"register"),
        "chronology": {"sha256": raw_digest(b"chronology"), "bytes": 10},
        "assay": add(b"assay"),
        "acquisitions": [{"acquisition": acquisition, "genealogy": genealogy}],
        "ancestry": add(b"ancestry"),
        "exposure": {"sources": [], "families": ['a"b\\c']},
        "references": {
            role: {"stream": add(role.encode()), "upstream": []}
            for role in ("reference", "taphonomy", "classification")
        },
    }
    selection["references"]["genealogies"] = [add(b"reference genealogy")]
    return selection, originals


def generate(selection, originals, **kwargs):
    manifest = canonical(selection)
    return render_source(manifest, raw_digest(manifest), originals, **kwargs)


def test_renderer_keeps_exact_bytes_roles_and_original_order(study_inputs):
    selection, originals = study_inputs
    source, theorem = generate(selection, originals, budget=Budget())
    assert source.startswith(f"import {MODULE}\n")
    assert "def original0 : Document := ⟨[0,255]," in source
    assert "evidence := [original1, original2]" in source
    assert "acquisitions := [⟨original2, original1⟩]" in source
    assert 'exposure := ⟨[], ["a\\"b\\\\c"]⟩' in source
    assert f'#print axioms {theorem}' in source
    assert theorem.endswith(".accepted") and REPORT_PREFIX in source
    assert generate(selection, dict(reversed(tuple(originals.items()))), budget=Budget()) == (source, theorem)


def test_independent_approval_precedes_attachment_resolution(study_inputs):
    selection, _ = study_inputs
    manifest = canonical(selection)
    with pytest.raises(VerificationError, match="ASSEMBLAGE_MANIFEST_IDENTITY"):
        render_source(manifest, raw_digest(manifest + b" "), {}, budget=Budget())


@pytest.mark.parametrize(
    ("substitute", "reason"),
    [(None, "ASSEMBLAGE_ATTACHMENT_MISSING"), (b"\xff\x00", "ASSEMBLAGE_ATTACHMENT_IDENTITY"),
     (b"shortened", "ASSEMBLAGE_ATTACHMENT_IDENTITY")],
)
def test_rejects_missing_and_altered_originals(study_inputs, substitute, reason):
    selection, originals = study_inputs
    pin = selection["packet"]["sha256"]
    if substitute is None:
        del originals[pin]
    else:
        originals[pin] = substitute
    with pytest.raises(VerificationError, match=reason):
        generate(selection, originals, budget=Budget())


def test_rejects_conflicting_length_for_reused_attachment(study_inputs):
    selection, originals = study_inputs
    genealogy = selection["acquisitions"][0]["genealogy"]
    selection["acquisitions"][0]["genealogy"] = {**genealogy, "bytes": genealogy["bytes"] + 1}
    with pytest.raises(VerificationError, match="ASSEMBLAGE_ATTACHMENT_IDENTITY"):
        generate(selection, originals, budget=Budget())


def test_invalid_role_and_unowned_refusal_fail_before_proof(study_inputs):
    selection, originals = study_inputs
    with pytest.raises(VerificationError, match="ASSEMBLAGE_REFUSAL"):
        generate(selection, originals, budget=Budget(), refusal="by rfl")
    selection["references"]["foreign_role"] = selection["references"]["reference"]
    with pytest.raises(VerificationError, match="ASSEMBLAGE_MANIFEST_FIELDS"):
        generate(selection, originals, budget=Budget())


def test_only_fixed_refusal_templates_and_bounded_output(study_inputs):
    selection, originals = study_inputs
    source, theorem = generate(selection, originals, budget=Budget(), refusal="calibration_stale")
    assert ".error (.study (.calibration (.staleSupport _ _)))" in source
    assert theorem.endswith(".refused") and REPORT_PREFIX not in source
    with pytest.raises(VerificationError, match="KERNEL_SOURCE_BYTE_LIMIT"):
        generate(selection, originals, budget=Budget(Limits(bytes=2 * len(canonical(selection)))))


def _study_report(selection, manifest):
    return {
        "format": "geolean-original-assemblage-study-result/1",
        "manifest": {"sha256": raw_digest(manifest), "bytes": len(manifest)},
        "sources": selection,
    }


def test_replay_binds_the_compiler_output_to_the_approved_manifest(study_inputs, monkeypatch, tmp_path):
    selection, originals = study_inputs
    manifest = canonical(selection)
    raw = canonical(_study_report(selection, manifest))
    proof = tmp_path / "Proof.lean"
    installer = object()

    def compiled(installation, modules, methods, inputs, source, proof_source, budget, **kwargs):
        assert installation is installer and proof_source == proof
        assert modules == (MODULE,)
        assert any(method.endswith(".report_exact_sources") for method in methods)
        assert inputs == ("OriginalAssemblageStudyInput.accepted",)
        assert source.startswith(f"import {MODULE}\n")
        assert kwargs["source_limit"] <= budget.limits.bytes
        return {"input_diagnostics": REPORT_PREFIX + raw.decode() + "\n", "kernel_checked": True}

    monkeypatch.setattr(native, "check_owned_source", compiled)
    result = native.replay(manifest, raw_digest(manifest), originals, installer, proof)
    assert result["report"] == _study_report(selection, manifest)
    assert result["report_sha256"] == raw_digest(raw)
    assert result["kernel_evidence"]["kernel_checked"]


@pytest.mark.parametrize(
    ("mutation", "diagnostic"),
    [("no_report", "ASSEMBLAGE_REPORT_COUNT"), ("duplicate_report", "ASSEMBLAGE_REPORT_COUNT"),
     ("foreign_manifest", "ASSEMBLAGE_REPORT_MANIFEST"), ("reordered_roles", "ASSEMBLAGE_REPORT_SOURCE_ROLES")],
)
def test_replay_rejects_unbound_or_ambiguous_output(study_inputs, monkeypatch, tmp_path, mutation, diagnostic):
    selection, originals = study_inputs
    manifest = canonical(selection)
    report = _study_report(selection, manifest)
    if mutation == "foreign_manifest":
        report["manifest"]["sha256"] = raw_digest(b"foreign")
    if mutation == "reordered_roles":
        report["sources"] = {**selection, "evidence": list(reversed(selection["evidence"]))}
    row = REPORT_PREFIX + canonical(report).decode() + "\n"
    output = "" if mutation == "no_report" else row * (2 if mutation == "duplicate_report" else 1)
    monkeypatch.setattr(native, "check_owned_source", lambda *a, **kw: {"input_diagnostics": output})
    with pytest.raises(VerificationError, match=diagnostic):
        native.replay(manifest, raw_digest(manifest), originals, object(), tmp_path / "Proof.lean")


def test_refusal_receipt_carries_no_scientific_output(study_inputs, monkeypatch, tmp_path):
    selection, originals = study_inputs
    manifest = canonical(selection)
    evidence = {"input_diagnostics": "named axiom audit"}
    monkeypatch.setattr(native, "check_owned_source", lambda *a, **kw: evidence)
    result = native.prove_refusal(manifest, raw_digest(manifest), originals, object(),
                                  tmp_path / "Refusal.lean", refusal="calibration_stale")
    assert result["refusal"] == "calibration_stale" and result["theorem"].endswith(".refused")
    assert "report" not in result
    evidence["input_diagnostics"] = REPORT_PREFIX + "{}"
    with pytest.raises(VerificationError, match="ASSEMBLAGE_REFUSAL_REPORT"):
        native.prove_refusal(manifest, raw_digest(manifest), originals, object(),
                              tmp_path / "Refusal.lean", refusal="calibration_stale")


def test_file_preflight_measures_only_selected_store_attachments(study_inputs, tmp_path):
    selection, originals = study_inputs
    manifest = canonical(selection)
    manifest_path = tmp_path / "manifest.json"
    manifest_path.write_bytes(manifest)
    store = ContentStore(tmp_path / "store")
    unused = store.put_attachment(b"unselected original")
    for pin, raw in originals.items():
        assert store.put_attachment(raw) == pin
    approved, measured = cli.prepare_study(manifest_path, raw_digest(manifest), store.root, budget=Budget())
    assert approved == manifest and measured == originals and unused not in measured


def test_file_preflight_rejects_stale_approval_missing_or_altered_attachment(study_inputs, tmp_path):
    selection, originals = study_inputs
    manifest = canonical(selection)
    manifest_path = tmp_path / "manifest.json"
    manifest_path.write_bytes(manifest)
    store = ContentStore(tmp_path / "store")
    expected = raw_digest(manifest)
    with pytest.raises(VerificationError, match="ASSEMBLAGE_MANIFEST_IDENTITY"):
        cli.prepare_study(manifest_path, raw_digest(manifest + b" "), store.root, budget=Budget())
    with pytest.raises(VerificationError, match="ASSEMBLAGE_ATTACHMENT_MISSING"):
        cli.prepare_study(manifest_path, expected, store.root, budget=Budget())
    for pin, raw in originals.items():
        assert store.put_attachment(raw) == pin
    packet = selection["packet"]["sha256"]
    store._path(packet, "attachment").write_bytes(originals[packet][::-1])
    with pytest.raises(VerificationError, match="STORE_CORRUPTION"):
        cli.prepare_study(manifest_path, expected, store.root, budget=Budget())


@pytest.mark.parametrize("refusal", [None, "calibration_stale"])
def test_file_archive_preserves_exact_report_or_refusal(study_inputs, monkeypatch, tmp_path, refusal):
    selection, originals = study_inputs
    manifest = canonical(selection)
    expected = raw_digest(manifest)
    installation = SimpleNamespace(compiler_measurements=[])
    report = canonical(_study_report(selection, manifest))
    diagnostic = REPORT_PREFIX + report.decode() + "\n" if refusal is None else "named refusal audit"

    def replay(raw, approved, files, installer, proof, **options):
        assert (raw, approved, files, installer) == (manifest, expected, originals, installation)
        assert options.get("refusal") == refusal
        proof.write_bytes(b"owned proof")
        proof.with_suffix(".olean").write_bytes(b"checked object")
        row = {
            "kind": "input", "source_sha256": raw_digest(proof.read_bytes()),
            "object_sha256": raw_digest(proof.with_suffix(".olean").read_bytes()),
            "compiler_sha256": raw_digest(b"Lean"), "environment_sha256": raw_digest(b"environment"),
            "diagnostics_sha256": raw_digest(diagnostic.encode()), "timed_out": False, "returncode": 0,
        }
        pin = raw_digest(canonical(row))
        installation.compiler_measurements.append({**row, "execution_sha256": pin})
        receipt = {
            "manifest": {"sha256": expected, "bytes": len(manifest)}, "theorem": "owned",
            "kernel_evidence": {
                "compiler_execution_sha256": pin, "input_diagnostics": diagnostic,
                "proof_source_sha256": row["source_sha256"], "proof_object_sha256": row["object_sha256"],
                "input_command": {"compiler_sha256": row["compiler_sha256"]},
                "proof_environment": {"manifest_sha256": row["environment_sha256"]},
            },
        }
        if refusal is None:
            receipt["report_sha256"] = raw_digest(report)
        else:
            receipt["refusal"] = refusal
        return receipt

    monkeypatch.setattr(native, "replay" if refusal is None else "prove_refusal", replay)
    destination = tmp_path / "archive"
    result = cli.archive_replay(manifest, expected, originals, installation, destination,
                                budget=Budget(), refusal=refusal)
    assert (destination / "selected-manifest.json").read_bytes() == manifest
    assert (destination / "receipt.json").is_file()
    for name, digest in result["archive"]["artifacts"].items():
        assert raw_digest((destination / name).read_bytes()) == digest
    stored = ContentStore(destination / "originals")
    assert all(stored.get_attachment(pin) == raw for pin, raw in originals.items())
    if refusal is None:
        assert (destination / "report.json").read_bytes() == report
    else:
        assert not (destination / "report.json").exists()
    with pytest.raises(VerificationError, match="ASSEMBLAGE_ARCHIVE_EXISTS"):
        cli.archive_replay(manifest, expected, originals, installation, destination,
                           budget=Budget(), refusal=refusal)


def test_failed_replay_leaves_no_published_archive(study_inputs, monkeypatch, tmp_path):
    selection, originals = study_inputs
    manifest = canonical(selection)

    def rejected(*args, **kwargs):
        args[4].write_bytes(b"partial proof")
        raise VerificationError("INPUT_KERNEL_REJECTED")

    monkeypatch.setattr(native, "replay", rejected)
    destination = tmp_path / "archive"
    with pytest.raises(VerificationError, match="INPUT_KERNEL_REJECTED"):
        cli.archive_replay(manifest, raw_digest(manifest), originals, object(), destination, budget=Budget())
    assert list(tmp_path.iterdir()) == []


def test_retained_synthetic_originals_reproduce_the_exact_selected_closures(tmp_path):
    fixture = Path(__file__).with_name("fixtures") / "assemblage_original_study.json"
    bundle = decode(fixture.read_bytes())
    assert bundle["format"] == "geolean-original-assemblage-study-fixtures/1"
    store = ContentStore(tmp_path / "store")
    for pin, original in bundle["attachments"].items():
        assert store.put_attachment(original.encode("ascii")) == pin
    for label, case in bundle["cases"].items():
        manifest_path = tmp_path / (label + ".json")
        manifest_path.write_bytes(case["manifest"].encode("ascii"))
        raw, originals = cli.prepare_study(manifest_path, case["expected_manifest"], store.root,
                                           budget=Budget(), refusal=case.get("refusal"))
        assert raw_digest(raw) == case["expected_manifest"] and len(originals) == 23
        assert decode(raw)["packet"]["sha256"] in originals
