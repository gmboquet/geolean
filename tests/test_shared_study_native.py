from types import SimpleNamespace

import pytest

from geolean.core import shared_study_coverage_native, shared_study_native
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from test_e2e_forward_native import candidate, read
from test_shared_age_inverse_native import candidate_files, request_files
from test_witnessed_campaign_replay import make_inputs
from tools.replay_witnessed_campaign import STATISTICS_FILE, prepare_originals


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


def test_combined_goal_requires_the_independently_selected_identification(shared_study):
    originals, request = shared_study
    with pytest.raises(VerificationError) as failure:
        shared_study_native.render_source(
            *originals, budget=Budget(), proof_request=request, expected_identification=raw_digest(b"other study"),
        )
    assert failure.value.code == "IDENTIFICATION_ORIGINAL_DIGEST"


def test_combined_command_retains_the_exact_selection(shared_study, candidate, tmp_path, monkeypatch):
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
    )
    marker = object()
    monkeypatch.setattr(command, "LeanInstallation", lambda *args, **kwargs: marker)

    def stage(*values, **options):
        installation, proof = values[-2:]
        assert installation is marker
        source, measured = shared_study_native.render_source(*values[:-2], **options)
        proof.parent.mkdir()
        proof.write_text(source)
        return {"theorem": shared_study_native.THEOREM, "input_sha256": measured}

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


@pytest.fixture
def witnessed_study(coverage_selection, tmp_path):
    pytest.importorskip("cryptography")
    originals, _ = coverage_selection
    folder = tmp_path / "campaign"
    folder.mkdir()
    approvals = make_inputs(folder, statistics=True, study_execution=originals[3]["execution"])
    statistics_pin = raw_digest((folder / STATISTICS_FILE).read_bytes())

    def prepare(execution):
        return prepare_originals(folder, *approvals, execution=execution, statistics_pin=statistics_pin)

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


def test_coupled_preflight_source_uses_only_frozen_study_inputs(coverage_selection, witnessed_study):
    originals, options = coverage_selection
    authenticated, _ = witnessed_study
    inventory, inventory_pin, request_pin, forward, custody, _ = originals
    declarations = decode(inventory.read_bytes())
    coupled_custody = {**custody, "reservoirModel": declarations["files"]["affine_source"]["sha256"]}
    forward_manifest = decode(options["forward_inventory"].read_bytes())
    forward_manifest["custody"] = coupled_custody
    coupled_inventory = options["forward_inventory"].with_name("local-coupled-forward-inputs.json")
    coupled_inventory.write_bytes(canonical(forward_manifest))
    options = {**options, "forward_inventory": coupled_inventory,
               "expected_forward_inventory": raw_digest(coupled_inventory.read_bytes())}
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
