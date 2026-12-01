"""Transport controls using archived mathematics and deliberately local publication metadata."""

import json
from fractions import Fraction
from pathlib import Path
import tarfile
from types import SimpleNamespace

import pytest

from geolean.core import mixed_square_native
from geolean.core.budget import Budget
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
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


def selected(files, *, capture=None, selected_result=None, legacy=False):
    candidate = raw_digest(b"uninstalled transport fixture")
    selection = {
        "format": ingress.SELECTION, "candidate_sha256": candidate,
        "roles": {role: index(files[role]) for role in ingress._INPUTS},
    }
    if capture is not None:
        format_name = ingress.LEGACY_CAPTURE_SELECTION if legacy else ingress.CAPTURE_SELECTION
        selection.update(format=format_name, capture_sha256=raw_digest(files["pre_native_capture"]),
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


@pytest.mark.parametrize("changes_descriptor", [False, True])
def test_solver_fem_accepts_the_historical_execution_harness_identity(originals, changes_descriptor):
    request = json.loads(originals["proof_request"])
    historical = request["registered_sources"]["harness-source"]
    historical.update(index(b"historical execution harness\n"))
    if changes_descriptor:
        historical["id"] = "unregistered-harness"
    originals["proof_request"] = canonical(request)
    marker, approval = selected(originals)
    if changes_descriptor:
        with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_PROTOCOL: harness-source"):
            ingress.prepare_publication(marker, **approval)
    else:
        result, _, _ = ingress.prepare_publication(marker, **approval)
        assert result["roles"]["harness_source"] == index(originals["harness_source"])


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


def installed_capture(files, *, inverse_source=None, fem_request=None, include_result=True):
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
        **({ingress.CAPTURE_RESULT: {"path": "report/numerical_result.json", **index(files["numerical_result"])}}
           if include_result else {}),
        "qualification_status": "NOT_QUALIFIED", "native_replay_established": False,
        "demonstration_established": False,
    })
    return source_commit


def test_solver_fem_accepts_the_exact_capture_pair(originals):
    source_commit = installed_capture(originals)
    marker, approval = selected(originals, capture=source_commit)
    result, _, retained = ingress.prepare_publication(marker, **approval, require_current_capture=True)
    assert result["capture_source_commit"] == source_commit
    assert result["capture_selection_format"] == ingress.CAPTURE_SELECTION
    assert result[ingress.CAPTURE_RESULT] == {"path": "report/numerical_result.json",
                                             **index(originals["numerical_result"])}
    assert result["kernel_checked"] is False
    for role in (*ingress._CAPTURE_ORIGINALS, "numerical_result"):
        raw = originals[role]
        assert result["roles"][role] == index(raw)
        assert retained[raw_digest(raw)] == raw


@pytest.mark.parametrize("include_result", [False, True], ids=["missing", "present"])
def test_solver_fem_legacy_capture_retains_historical_scope(originals, include_result):
    source_commit = installed_capture(originals, include_result=include_result)
    marker, approval = selected(originals, capture=source_commit, legacy=True)
    result, _, retained = ingress.prepare_publication(marker, **approval)
    assert result["capture_selection_format"] == ingress.LEGACY_CAPTURE_SELECTION
    assert result["capture_source_commit"] == source_commit
    assert ingress.CAPTURE_RESULT not in result
    assert retained[raw_digest(originals["numerical_result"])] == originals["numerical_result"]
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_CAPTURE_AUTHORITY"):
        ingress.prepare_publication(marker, **approval, require_current_capture=True)


def test_solver_fem_legacy_capture_cannot_start_proof_bundle(originals, tmp_path, monkeypatch, capsys):
    source_commit = installed_capture(originals, include_result=False)
    marker, approval = selected(originals, capture=source_commit, legacy=True)
    source = tmp_path.resolve() / "solver-fem-originals.json"
    store = ContentStore(source.parent / "store")
    for raw in originals.values():
        store.put_attachment(raw)
    source.write_bytes(marker)

    monkeypatch.setattr(ingress, "LeanInstallation",
                        lambda *args, **kwargs: pytest.fail("historical capture opened a proof environment"))
    output = tmp_path / "checked"
    args = ["--publication", str(source), "--output", str(output), "--proof-bundle", str(tmp_path / "unused"),
            "--proof-environment-sha256", raw_digest(b"unused proof environment")]
    for role in ("publication", "request", "candidate", "selection"):
        args.extend((f"--{role}-sha256", approval[f"expected_{role}"]))
    assert ingress.main(args) == 2
    assert "SCICERT_SOLVER_FEM_CAPTURE_AUTHORITY" in capsys.readouterr().err
    assert not output.exists()


@pytest.mark.parametrize("change", ["missing", "null", "path", "digest", "size", "bool-size", "extra-field"])
def test_solver_fem_rejects_rebound_direct_marker_before_reading_result(originals, change):
    source_commit = installed_capture(originals)
    capture = json.loads(originals["pre_native_capture"])
    direct = capture[ingress.CAPTURE_RESULT]
    if change == "missing":
        del capture[ingress.CAPTURE_RESULT]
    elif change == "null":
        capture[ingress.CAPTURE_RESULT] = None
    elif change == "path":
        direct["path"] = "other/numerical_result.json"
    elif change == "digest":
        direct["sha256"] = raw_digest(b"another result")
    elif change == "size":
        direct["bytes"] += 1
    elif change == "bool-size":
        direct["bytes"] = True
    elif change == "extra-field":
        direct["authority"] = "unrecognized"
    originals["pre_native_capture"] = canonical(capture)
    marker, approval = selected(originals, capture=source_commit)
    reopen = approval["original"]

    def open_metadata(pin, size):
        assert pin != raw_digest(originals["numerical_result"])
        return reopen(pin, size)

    approval["original"] = open_metadata
    with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_CAPTURE"):
        ingress.prepare_publication(marker, **approval)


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


def _fixture_replay_receipt(originals, lean, object_bytes, environment):
    return {
        "format": "geolean-mixed-square-fem-replay/1",
        "report_sha256": raw_digest(originals["numerical_result"]),
        "request_sha256": raw_digest(originals["fem_request"]),
        "coordinate_radius": "1/6", "exact_discrete_output": "1/12",
        "continuum_qoi": {"lower": "-47/24", "upper": "49/24"},
        "theorem": "MixedSquareInput.certified",
        "kernel_evidence": {
            "accepted": True, "kernel_checked": True, "per_input_kernel_proof": True,
            "proof_environment": {"manifest_sha256": environment},
            "proof_source_sha256": raw_digest(lean), "proof_object_sha256": raw_digest(object_bytes),
            "input_audits": {name: {"printed": True, "passed": True, "axioms": []}
                             for name in mixed_square_native._INPUT_AUDITS},
        },
    }


@pytest.mark.parametrize("change", [None, "report", "request", "theorem", "source-bytes", "object-bytes", "audit"])
def test_solver_fem_fresh_replay_binds_selected_inputs_and_artifacts(originals, tmp_path, monkeypatch, change):
    marker, approval = selected(originals)
    budget = Budget()
    prepared, lean, retained = ingress.prepare_publication(marker, **approval, budget=budget)
    environment = raw_digest(b"selected GeoLean environment for the transport fixture")
    installation = SimpleNamespace(proof_environment=SimpleNamespace(identity=environment))
    proof_source = tmp_path / "SolverFEMInput.lean"
    object_bytes = b"controlled transport fixture proof object"
    expected = _fixture_replay_receipt(originals, lean, object_bytes, environment)

    def controlled_replay(report, request, selected_installation, selected_source, **options):
        # Only replace the execution seam. The preparation and all checks reopen actual fixture bytes.
        assert report == originals["numerical_result"] and request == originals["fem_request"]
        assert selected_installation is installation and selected_source == proof_source
        assert options == {"coordinate_radius": Fraction(1, 6), "discrete_output": Fraction(1, 12),
                           "lower": Fraction(-47, 24), "upper": Fraction(49, 24), "budget": budget}
        proof_source.write_bytes(lean if change != "source-bytes" else lean + b"\n")
        proof_source.with_suffix(".olean").write_bytes(object_bytes if change != "object-bytes" else b"foreign")
        receipt = json.loads(canonical(expected))
        if change in {"report", "request"}:
            receipt[change + "_sha256"] = raw_digest(b"foreign original")
        elif change == "theorem":
            receipt["theorem"] = "MixedSquareInput.resolved"
        elif change == "audit":
            del receipt["kernel_evidence"]["input_audits"]["MixedSquareInput.certified"]
        return receipt

    monkeypatch.setattr(mixed_square_native, "replay", controlled_replay)
    if change is None:
        receipt = ingress._replay_prepared(prepared, lean, retained, installation, proof_source, budget=budget)
        assert receipt == expected
        assert proof_source.read_bytes() == lean
        assert proof_source.with_suffix(".olean").read_bytes() == object_bytes
        assert prepared["kernel_checked"] is prepared["scientific_qualification_established"] is False
    else:
        with pytest.raises(VerificationError, match="SCICERT_SOLVER_FEM_REPLAY"):
            ingress._replay_prepared(prepared, lean, retained, installation, proof_source, budget=budget)


@pytest.mark.parametrize("substituted_theorem", [False, True], ids=["accepted", "foreign-theorem"])
def test_solver_fem_proof_cli_publishes_only_matching_replays(
        originals, tmp_path, monkeypatch, capsys, substituted_theorem):
    root = tmp_path.resolve()
    marker, approval = selected(originals)
    _, lean, _ = ingress.prepare_publication(marker, **approval)
    source = root / "originals" / "solver-fem-originals.json"
    source_store = ContentStore(source.parent / "store")
    for raw in originals.values():
        source_store.put_attachment(raw)
    source.write_bytes(marker)

    bundle = root / "fixture-bundle"
    compiler = bundle / "data/toolchain/bin/lean"
    compiler.parent.mkdir(parents=True)
    compiler.write_bytes(b"controlled compiler fixture, never executed")
    manifest_raw = canonical({"fixture": "solver-fem transport only"})
    (bundle / "manifest.json").write_bytes(manifest_raw)
    environment = raw_digest(manifest_raw)
    commands = [{"sequence": 1, "kind": "input", "scope": "controlled transport fixture"}]
    object_bytes = b"controlled transport fixture proof object"
    receipt = _fixture_replay_receipt(originals, lean, object_bytes, environment)
    receipt["kernel_evidence"].update(
        input_diagnostics="Controlled named-axiom log fixture\n",
        input_command={"compiler_sha256": raw_digest(compiler.read_bytes())},
        owned_library={"manifest_sha256": raw_digest(b"controlled owned library fixture")},
    )
    if substituted_theorem:
        receipt["theorem"] = "MixedSquareInput.resolved"

    def controlled_installation(executable, dependencies, **options):
        assert executable == compiler and dependencies == bundle / "data/project/.lake/packages"
        assert options["environment_root"] == bundle / "data"
        assert options["environment_manifest"] == bundle / "manifest.json"
        assert options["expected_environment"] == environment
        assert options["measure_compiler"] is True and options["timeout"] == 30
        return SimpleNamespace(compiler=executable, proof_environment=SimpleNamespace(identity=environment),
                               compiler_measurements=commands, artifact_directory=options["artifact_directory"])

    def controlled_replay(report, request, installation, proof_path, **options):
        assert report == originals["numerical_result"] and request == originals["fem_request"]
        proof_path.write_bytes(lean)
        proof_path.with_suffix(".olean").write_bytes(object_bytes)
        proof_store = ContentStore(installation.artifact_directory)
        proof_store.put_attachment(lean)
        proof_store.put_attachment(object_bytes)
        return receipt

    monkeypatch.setattr(ingress, "LeanInstallation", controlled_installation)
    monkeypatch.setattr(mixed_square_native, "replay", controlled_replay)
    output = root / "checked"
    arguments = ["--publication", str(source), "--proof-bundle", str(bundle),
                 "--proof-environment-sha256", environment, "--seconds", "30", "--output", str(output)]
    for role in ("publication", "request", "candidate", "selection"):
        arguments.extend((f"--{role}-sha256", approval[f"expected_{role}"]))
    exit_code = ingress.main(arguments)
    observed = capsys.readouterr()
    assert not list(root.glob(".geolean-solver-fem-*"))
    if substituted_theorem:
        assert exit_code == 2 and "SCICERT_SOLVER_FEM_REPLAY" in observed.err and not output.exists()
        return

    assert exit_code == 0 and observed.err == "", observed.err
    checked = json.loads((output / ingress.MARKER).read_bytes())
    assert observed.out.strip() == checked["generated_source"]["sha256"] == raw_digest(lean)
    assert checked["status"] == "CHECKED_ORIGINAL_INPUT_REPLAY" and checked["kernel_checked"] is True
    assert checked["scientific_qualification_established"] is False
    archive = ContentStore(output / "store")
    native = checked["native_replay"]
    expected_originals = {
        "proof_environment": manifest_raw, "compiler": compiler.read_bytes(),
        "axiom_log": receipt["kernel_evidence"]["input_diagnostics"].encode(),
        "compiler_executions": canonical(commands),
        "kernel_receipt": (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode(),
    }
    for role, raw in expected_originals.items():
        assert native[role] == index(raw)
        assert archive.get_attachment(native[role]["sha256"]) == raw
    assert archive.get_attachment(native["proof_source_sha256"]) == (output / "SolverFEMInput.lean").read_bytes() == lean
    assert archive.get_attachment(native["proof_object_sha256"]) == (output / "SolverFEMInput.olean").read_bytes() == object_bytes
