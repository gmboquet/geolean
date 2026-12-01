from contextlib import nullcontext
from types import SimpleNamespace

import pytest

from geolean.core import coupled_coverage_handoff, shared_study_coverage_native, shared_study_native
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from test_e2e_forward_native import candidate, read
from test_shared_age_inverse_native import candidate_files, request_files
from test_witnessed_campaign_replay import make_inputs
from tools.replay_witnessed_campaign import STATISTICS_FILE, prepare_originals


_FIXTURE_PIN = raw_digest(b"local checker fixture")


@pytest.fixture
def shared_study(candidate, request_files):
    forward, selected_forward = read(candidate)
    (path, inverse, request_pin), proof_request = request_files

    def replace(role, raw):
        entry = inverse["files"][role]
        (path.parent / entry["path"]).write_bytes(raw)
        entry["sha256"] = raw_digest(raw)

    def inverse_json(role):
        return decode((path.parent / inverse["files"][role]["path"]).read_bytes())

    protocol = decode(forward["execution"])["identity"]["digest"]
    replace("protocol", forward["execution"])
    context = inverse_json("observation_context")
    context["protocol"] = {"identity": protocol, "source_sha256": raw_digest(forward["execution"])}
    replace("observation_context", canonical(context))
    identification = inverse_json("identification")
    identification["protocol_digest"] = protocol
    replace("identification", canonical(identification))
    report = inverse_json("inverse_report")
    report["protocol_digest"] = protocol
    report["identification_sha256"] = raw_digest(canonical(identification))
    replace("inverse_report", canonical(report))
    inverse["exact_discrete_output"] = selected_forward["requested_fem_bounds"]["discreteOutput"]

    raw = canonical(inverse)
    path.write_bytes(raw)
    return (
        (path, raw_digest(raw), request_pin, forward, selected_forward["custody"],
         selected_forward["requested_fem_bounds"]),
        proof_request,
    )


def test_combined_goal_uses_the_identification_original_and_both_replays(shared_study):
    originals, request = shared_study
    source, measured = shared_study_native.render_source(*originals, budget=Budget(), proof_request=request)
    assert source.startswith("import GeoLean.Historical.SharedStudyIdentification\n")
    assert "SharedAgeCandidateInput.identificationBytes⟩" in source
    assert "def identificationBytes : List UInt8" in source
    assert "theorem sameFEMBounds" in source
    assert "exact ⟨checked, found, replay_sound found⟩" in source
    assert measured["forward"]["execution"] == measured["inverse"]["protocol"]
    assert measured["forward"]["request"] == measured["inverse"]["fem_request"]


def test_staged_interface_requires_exact_results_for_each_selected_replay(shared_study):
    originals, request = shared_study
    source, measured = shared_study_native.render_source(
        *originals, budget=Budget(), proof_request=request, staged_interface=True,
    )
    assert "theorem certifiedFromUpstreams" in source
    assert "replayWithUpstreams_sound forwardRead inverseRead identificationRead" in source
    assert "theorem incompleteOriginalRefused" in source
    assert "decide +kernel" not in source
    assert measured["forward"]["execution"] == measured["inverse"]["protocol"]


def test_combined_goal_requires_identical_original_request_bytes(shared_study):
    originals, request = shared_study
    path, inventory_pin, request_pin, forward, custody, bounds = originals
    changed = {**forward, "request": forward["request"] + b"\n"}
    changed_inputs = (path, inventory_pin, request_pin, changed, custody, bounds)
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(*changed_inputs, budget=Budget(), proof_request=request)
    assert failure.value.code == "IDENTIFICATION_SHARED_ORIGINALS"

    source, measured = shared_study_native.render_source(
        *changed_inputs, budget=Budget(), proof_request=request, refusal=True,
    )
    assert "theorem refused : result = none := mismatched_originals_refused differentOriginals" in source
    assert "theorem certified" not in source
    assert measured["forward"]["request"] != measured["inverse"]["fem_request"]


def test_combined_goal_does_not_generate_refusal_from_a_matched_study(shared_study):
    originals, request = shared_study
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(*originals, budget=Budget(), proof_request=request, refusal=True)
    assert failure.value.code == "IDENTIFICATION_SHARED_ORIGINALS"


@pytest.mark.parametrize("staged_interface", [False, True])
def test_combined_goal_requires_the_independently_selected_identification(shared_study, staged_interface):
    originals, request = shared_study
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(
            *originals, budget=Budget(), proof_request=request, expected_identification=raw_digest(b"other study"),
            staged_interface=staged_interface,
        )
    assert failure.value.code == "IDENTIFICATION_ORIGINAL_DIGEST"


@pytest.mark.parametrize("staged_interface", [False, True])
def test_combined_command_retains_the_exact_selection(shared_study, candidate, tmp_path, monkeypatch, staged_interface):
    import replay_e2e_identification as command

    originals, inverse_request = shared_study
    inverse_path, inverse_pin, inverse_request_pin, _, _, _ = originals
    _, forward_path, _, forward_request, source_map = candidate
    inverse_inventory = decode(inverse_path.read_bytes())
    args = SimpleNamespace(
        forward_inventory=forward_path,
        forward_inventory_sha256=raw_digest(forward_path.read_bytes()),
        forward_request=forward_request, forward_request_sha256=raw_digest(forward_request.read_bytes()),
        forward_source_map=source_map,
        inverse_inventory=inverse_path, inverse_inventory_sha256=inverse_pin,
        inverse_request=inverse_request, inverse_request_sha256=inverse_request_pin,
        identification_sha256=inverse_inventory["files"]["identification"]["sha256"],
        bundle=tmp_path / "environment", expected="fixture-only", seconds=60, destination=tmp_path / "result",
        staged_interface=staged_interface,
    )
    marker = object()
    monkeypatch.setattr(command, "LeanInstallation", lambda *args, **kwargs: marker)

    def stage(*values, **options):
        installation, proof = values[-2:]
        assert installation is marker
        source, measured = shared_study_native.render_source(*values[:-2], **options)
        proof.parent.mkdir()
        proof.write_text(source)
        assert options.get("staged_interface", False) == staged_interface
        theorem = shared_study_native.STAGED_THEOREM if staged_interface else shared_study_native.THEOREM
        return {"theorem": theorem, "input_sha256": measured}

    monkeypatch.setattr(shared_study_native, "replay", stage)
    receipt = command.replay_candidate(args)
    assert receipt["selection"]["identification_sha256"] == args.identification_sha256
    assert receipt["selection"]["forward_inventory_sha256"] == args.forward_inventory_sha256
    assert receipt["selection"]["forward_source_map_sha256"] == raw_digest(source_map.read_bytes())
    assert (args.destination / "Proof.lean").is_file()
    assert decode((args.destination / "report.json").read_bytes()) == receipt


@pytest.fixture
def coverage_selection(shared_study, candidate):
    originals, request = shared_study
    _, forward_inventory, _, _, _ = candidate
    return originals, {
        "budget": Budget(), "proof_request": request, "forward_inventory": forward_inventory,
        "expected_forward_inventory": raw_digest(forward_inventory.read_bytes()),
        "expected_identification": decode(originals[0].read_bytes())["files"]["identification"]["sha256"],
    }


def test_observed_study_emits_the_same_selected_replay_and_a_separate_observer(coverage_selection):
    originals, options = coverage_selection
    closed, closed_pins = shared_study_native.render_source(*originals, **options)
    source, observer, pins = shared_study_native.render_observed_study(*originals, **options)
    assert pins == closed_pins
    assert source.split("theorem certified", 1)[0] == closed.split("theorem accepted", 1)[0]
    assert "theorem certified (accepted : result.isSome = true)" in source
    assert "#print axioms accepted" not in source
    assert "import IdentificationCandidateObserved" in observer
    assert "match SharedStudyCandidateInput.result with" in observer


@pytest.fixture
def witnessed_study(coverage_selection, tmp_path):
    pytest.importorskip("cryptography")
    originals, _ = coverage_selection
    folder = tmp_path / "campaign"
    folder.mkdir()
    approvals = make_inputs(folder, statistics=True, study_execution=originals[3]["execution"])
    statistics_pin = raw_digest((folder / STATISTICS_FILE).read_bytes())

    def prepare(execution, before_outcomes=None, before_release=None):
        return prepare_originals(folder, *approvals, execution=execution, statistics_pin=statistics_pin,
                                 before_outcomes=before_outcomes, before_release=before_release)

    return prepare, statistics_pin


def test_coverage_reuses_checked_study_bytes_and_signed_campaign(coverage_selection, witnessed_study):
    originals, options = coverage_selection
    prepare, statistics_pin = witnessed_study
    source, measured = shared_study_coverage_native.render_source(*originals, prepare, **options)
    assert source.startswith("import GeoLean.Statistics.SharedStudyCoverage\n")
    assert "RegisteredForwardInput.executionBytes, procedureBytes, statisticsBytes" in source
    assert source.count("def executionBytes : List UInt8") == 1
    assert "exact ⟨checked, found, replay_sound found⟩" in source
    assert measured["study"]["forward"]["execution"] == measured["statistical_documents_sha256"]["execution"]
    assert measured["statistical_documents_sha256"]["statistics"] == statistics_pin
    assert measured["campaign"]["witness"]["confirmation_slots"] == 256


def test_coverage_rejects_stale_study_before_opening_campaign(coverage_selection):
    originals, options = coverage_selection
    options = {**options, "expected_identification": raw_digest(b"another study")}

    def prepare(_execution):
        pytest.fail("A stale study must be rejected before opening campaign inputs")

    with pytest.raises(VerificationError) as failure:
        shared_study_coverage_native.render_source(*originals, prepare, **options)
    assert failure.value.code == "IDENTIFICATION_ORIGINAL_DIGEST"


def test_coverage_rejects_reserialized_execution(coverage_selection, witnessed_study):
    originals, options = coverage_selection
    authenticated, _ = witnessed_study

    def prepare(execution):
        documents, pins, receipt = authenticated(execution)
        return {**documents, "execution": execution + b"\n"}, pins, receipt

    with pytest.raises(VerificationError) as failure:
        shared_study_coverage_native.render_source(*originals, prepare, **options)
    assert failure.value.code == "SHARED_COVERAGE_EXECUTION_ORIGINAL"


@pytest.fixture
def coupled_selection(coverage_selection):
    originals, options = coverage_selection
    inventory, inventory_pin, request_pin, forward, custody, _ = originals
    declarations = decode(inventory.read_bytes())
    coupled_custody = {**custody, "reservoirModel": declarations["files"]["affine_source"]["sha256"]}
    forward_manifest = decode(options["forward_inventory"].read_bytes())
    forward_manifest["custody"] = coupled_custody
    coupled_inventory = options["forward_inventory"].with_name("local-coupled-forward-inputs.json")
    coupled_inventory.write_bytes(canonical(forward_manifest))
    options = {**options, "forward_inventory": coupled_inventory,
               "expected_forward_inventory": raw_digest(coupled_inventory.read_bytes())}
    return (inventory, inventory_pin, request_pin, forward, coupled_custody), options


def test_coupled_preflight_source_uses_only_frozen_study_inputs(coupled_selection, witnessed_study):
    originals, options = coupled_selection
    authenticated, _ = witnessed_study
    inventory, inventory_pin, request_pin, forward, coupled_custody = originals
    documents, _, _ = authenticated(forward["execution"])
    procedure = documents["procedure"]
    source, measured = shared_study_coverage_native.render_coupled_preflight(
        inventory, inventory_pin, request_pin, forward, coupled_custody, forward["execution"], procedure, **options,
    )
    assert "def checkpoint :=" in source and "preparePublished" in source
    assert all(f"def {role}Bytes" not in source for role in ("statistics", "outcomes", "transcript", "projection"))
    assert measured["forward"]["execution"] == measured["inverse"]["protocol"]
    assert measured["procedure_sha256"] == raw_digest(procedure)
    assert "theorem checked : ∃ preflight, checkpoint = some preflight" in source
    with pytest.raises(VerificationError) as failure:
        shared_study_coverage_native.render_coupled_preflight(
            inventory, inventory_pin, request_pin, forward, coupled_custody, forward["execution"] + b"\n",
            procedure, **options,
        )
    assert failure.value.code == "SHARED_COVERAGE_EXECUTION_ORIGINAL"
    with pytest.raises(VerificationError) as failure:
        shared_study_coverage_native.render_coupled_preflight(
            inventory, inventory_pin, request_pin, {**forward, "publication": forward["publication"] + b"\n"},
            coupled_custody, forward["execution"], procedure, **options,
        )
    assert failure.value.code == "INVERSE_FORWARD_ORIGINAL"


@pytest.mark.parametrize("control,code", [
    ("accepted", None),
    ("no_preflight", "COUPLED_PREFLIGHT_REQUIRED"),
    ("new_procedure_bytes", "COUPLED_PREFLIGHT_PROCEDURE_CHANGED"),
    ("preflight_refused", "INPUT_KERNEL_REJECTED"),
    ("completion_refused", "INPUT_KERNEL_REJECTED"),
    ("replaced_preflight", "COUPLED_PREFLIGHT_ARTIFACT_CHANGED"),
    ("checker_changed", "COUPLED_PREFLIGHT_CHECKER_CHANGED"),
])
def test_coupled_driver_keeps_the_preflight_and_completion_in_one_transaction(
        coupled_selection, witnessed_study, tmp_path, monkeypatch, control, code):
    originals, options = coupled_selection
    authenticated, statistics_pin = witnessed_study
    compiler_phases = []
    reads_finished = False
    destination = tmp_path / "coupled-proof"

    class LocalInstallation:
        def session(self, budget):
            assert budget is options["budget"]
            return nullcontext()

    installation = LocalInstallation()
    monkeypatch.setattr(shared_study_coverage_native, "LeanInstallation", LocalInstallation)

    def compile_fixture(selected, names, source, path, budget):
        assert selected is installation and budget is options["budget"]
        preflight = not compiler_phases
        compiler_phases.append(path)
        assert reads_finished is not preflight
        if preflight:
            assert "CoupledPublicationPreflightInput.checked" in names
            assert "def outcomesBytes" not in source
        else:
            assert shared_study_coverage_native.COUPLED_THEOREM in names
            assert source.startswith(compiler_phases[0].read_text())
            assert source.count("def procedureBytes : List UInt8") == 1
            assert "replayReadyPublished" in source and "published.coverage" in source
        if control == ("preflight_refused" if preflight else "completion_refused"):
            raise VerificationError("INPUT_KERNEL_REJECTED")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        object_bytes = b"local test object " + path.name.encode()
        path.with_suffix(".olean").write_bytes(object_bytes)
        if not preflight and control == "replaced_preflight":
            compiler_phases[0].with_suffix(".olean").write_bytes(b"substituted object")
        return {
            "checker_build": raw_digest(b"alternate") if not preflight and control == "checker_changed" else _FIXTURE_PIN,
            "registry": _FIXTURE_PIN, "method_sources": {}, "helper_sources": {},
            "proof_environment": {"manifest_sha256": _FIXTURE_PIN},
            "input_command": {"compiler_sha256": _FIXTURE_PIN},
            "owned_library": {"manifest_sha256": _FIXTURE_PIN, "requested_binding_sha256": _FIXTURE_PIN},
            "proof_source_sha256": raw_digest(source.encode()), "proof_object_sha256": raw_digest(object_bytes),
        }

    monkeypatch.setattr(shared_study_coverage_native, "_check_coupled", compile_fixture)

    def prepare(execution, gate):
        nonlocal reads_finished
        documents, pins, campaign = authenticated(execution, None if control == "no_preflight" else gate)
        reads_finished = True
        if control == "new_procedure_bytes":
            documents = {**documents, "procedure": documents["procedure"] + b"\n"}
        return documents, pins, campaign

    def replay():
        return shared_study_coverage_native.replay_coupled(
            *originals, prepare, installation, destination, **options,
        )

    if code:
        with pytest.raises(VerificationError) as failure:
            replay()
        assert failure.value.code == code
        assert not destination.exists()
        assert not list(tmp_path.glob(".geolean-coupled-coverage-*"))
        if control == "preflight_refused":
            assert not reads_finished
        return
    receipt = replay()
    assert receipt == decode((destination / "report.json").read_bytes())
    assert receipt["statistical_documents_sha256"]["statistics"] == statistics_pin
    assert receipt["statistical_documents_sha256"]["procedure"] == receipt["preflight"]["originals"]["procedure_sha256"]
    assert {path.name for path in destination.iterdir()} == {
        "Preflight.lean", "Preflight.olean", "Proof.lean", "Proof.olean", "report.json", "handoff.json",
    }


@pytest.mark.parametrize("control,code,phases", [
    ("matching", None, ["Preflight.lean", "Proof.lean"]),
    ("changed_manifest", "COUPLED_HANDOFF_DIGEST", []),
    ("changed_selection", "COUPLED_HANDOFF_SELECTION", []),
    ("changed_campaign", "COUPLED_HANDOFF_CAMPAIGN", []),
    ("changed_preflight", "COUPLED_HANDOFF_PREFLIGHT", []),
    ("changed_checker", "COUPLED_HANDOFF_CHECKER", ["Preflight.lean"]),
    ("changed_completion", "COUPLED_HANDOFF_COMPLETION", ["Preflight.lean"]),
    ("replaced_object", "COUPLED_HANDOFF_ARTIFACT", ["Preflight.lean", "Proof.lean"]),
])
def test_coupled_handoff_remeasures_originals_and_replays_fresh(
        coupled_selection, witnessed_study, tmp_path, monkeypatch, control, code, phases):
    from tools import replay_witnessed_campaign

    originals, options = coupled_selection
    authenticated, _ = witnessed_study
    producer, independent = tmp_path / "producer", tmp_path / "independent"
    observed = []
    receiver = False

    class LocalInstallation:
        def session(self, budget):
            return nullcontext()

    monkeypatch.setattr(shared_study_coverage_native, "LeanInstallation", LocalInstallation)

    def compile_fixture(installation, names, source, path, budget):
        if receiver:
            observed.append(path.name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(source)
        object_bytes = f"{receiver} {path.name} local test object".encode()
        path.with_suffix(".olean").write_bytes(object_bytes)
        return {
            "checker_build": _FIXTURE_PIN, "registry": _FIXTURE_PIN, "method_sources": {}, "helper_sources": {},
            "proof_environment": {"manifest_sha256": _FIXTURE_PIN}, "input_command": {"compiler_sha256": _FIXTURE_PIN},
            "owned_library": {"manifest_sha256": _FIXTURE_PIN, "requested_binding_sha256": _FIXTURE_PIN},
            "proof_source_sha256": raw_digest(source.encode()), "proof_object_sha256": raw_digest(object_bytes),
        }

    monkeypatch.setattr(shared_study_coverage_native, "_check_coupled", compile_fixture)

    def prepare(execution, gate):
        return authenticated(execution, before_release=gate)

    exported = shared_study_coverage_native.replay_coupled(
        *originals, prepare, LocalInstallation(), producer, **options,
    )
    manifest_path = producer / coupled_coverage_handoff.MANIFEST
    raw = manifest_path.read_bytes()
    manifest = decode(raw)
    assert manifest["files"]["report.json"] == raw_digest((producer / "report.json").read_bytes())
    manifest_pin = raw_digest(raw)
    if control == "changed_manifest":
        manifest_path.write_bytes(raw + b"\n")
    elif control in ("changed_selection", "changed_campaign", "changed_preflight", "changed_checker", "changed_completion"):
        if control == "changed_selection":
            manifest["selection"]["inverse_request_sha256"] = raw_digest(b"another inverse request")
        elif control == "changed_campaign":
            manifest["statistics_sha256"] = raw_digest(b"another approved statistics file")
            manifest["statistical_documents_sha256"]["statistics"] = manifest["statistics_sha256"]
        elif control == "changed_checker":
            manifest["checker"]["compiler_sha256"] = raw_digest(b"another approved compiler")
        else:
            role = "Preflight.lean" if control == "changed_preflight" else "Proof.lean"
            manifest["files"][role] = raw_digest(b"foreign source")
        changed = canonical(manifest)
        manifest_path.write_bytes(changed)
        manifest_pin = raw_digest(changed)
    elif control == "replaced_object":
        (producer / "Proof.olean").write_bytes(b"foreign proof object")

    original_read = replay_witnessed_campaign.measured
    protected_reads = []

    def observed_read(path, pin, maximum, *, protected=()):
        if path.name in (STATISTICS_FILE, replay_witnessed_campaign.FILES["outcomes"]):
            protected_reads.append(path.name)
            assert observed == ["Preflight.lean"]
        return original_read(path, pin, maximum, protected=protected)

    monkeypatch.setattr(replay_witnessed_campaign, "measured", observed_read)
    original_artifacts = coupled_coverage_handoff.verify_files

    def observed_artifacts(directory, document, budget):
        assert observed == ["Preflight.lean", "Proof.lean"]
        return original_artifacts(directory, document, budget)

    monkeypatch.setattr(coupled_coverage_handoff, "verify_files", observed_artifacts)
    receiver = True

    def replay():
        return shared_study_coverage_native.replay_coupled(
            *originals, prepare, LocalInstallation(), independent,
            handoff_directory=producer, expected_handoff=manifest_pin, **options,
        )

    if code:
        with pytest.raises(VerificationError) as failure:
            replay()
        assert failure.value.code == code
        assert not independent.exists()
    else:
        accepted = replay()
        assert accepted["verified_handoff_sha256"] == manifest_pin
        assert accepted["kernel_evidence"]["proof_source_sha256"] == exported["kernel_evidence"]["proof_source_sha256"]
        assert accepted["kernel_evidence"]["proof_object_sha256"] != exported["kernel_evidence"]["proof_object_sha256"]
    assert observed == phases
    expects_result_reads = control in ("matching", "changed_completion", "replaced_object")
    assert protected_reads == (
        [STATISTICS_FILE, replay_witnessed_campaign.FILES["outcomes"]] if expects_result_reads else []
    )
