"""Owned statistical proof over the selected original shared study and witnessed campaign."""

import json
from pathlib import Path
import re

from . import e2e_forward_native, shared_age_inverse_native, shared_study_native
from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Statistics.SharedStudyCoverage"
THEOREM = "SharedStudyCoverageInput.certified"
_SOURCE_LIMIT = 16 * 1024 * 1024
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_CAMPAIGN = ("projection", "request", "transcript", "outcomes", "execution", "procedure", "statistics")
_METHODS = tuple(f"{MODULE}.{name}" for name in
                 ("bindDesign_sound", "replay_sound", "foreign_execution_refused", "Evidence.coverage_at_references"))


def render_source(inventory, expected_inventory, expected_request, forward, forward_pins, forward_bounds,
                  prepare_campaign, *, budget, proof_request, expected_identification,
                  forward_inventory, expected_forward_inventory):
    """Measure the upstream study first and let the verifier open its approved campaign."""
    study, measured = shared_study_native.input_declarations(
        inventory, expected_inventory, expected_request, forward, forward_pins, forward_bounds,
        budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
    )
    documents, witness_pins, campaign = prepare_campaign(forward["execution"])
    require(type(documents) is dict and set(documents) == set(_CAMPAIGN)
            and all(type(raw) is bytes and raw for raw in documents.values()), "SHARED_COVERAGE_CAMPAIGN_ORIGINALS")
    require(documents["execution"] == forward["execution"], "SHARED_COVERAGE_EXECUTION_ORIGINAL")
    require(type(witness_pins) is tuple and len(witness_pins) == 6
            and all(type(pin) is str and _DIGEST.fullmatch(pin) for i, pin in enumerate(witness_pins) if i != 3)
            and type(witness_pins[3]) is str and re.fullmatch(r"[ -~]{1,256}", witness_pins[3]),
            "SHARED_COVERAGE_WITNESS_PINS")
    limits = budget.limits
    require(sum(map(len, documents.values())) <= min(_SOURCE_LIMIT, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    procedure = decode(documents["procedure"], limits)
    require(raw_digest(documents["request"]) == witness_pins[0]
            and raw_digest(canonical(procedure, limits)) == witness_pins[1], "SHARED_COVERAGE_WITNESS_PINS")
    try:
        proposal = procedure["law"]["posterior_projection"]
        projection = procedure["law"]["shared_age_target_projection"]
        require(type(proposal) is dict and type(projection) is dict, "SHARED_COVERAGE_PROPOSAL")
        proposal_pin = raw_digest(canonical(proposal, limits))
        require(projection.get("proposal_sha256") == proposal_pin, "SHARED_COVERAGE_PROPOSAL")
    except (KeyError, TypeError) as error:
        raise VerificationError("SHARED_COVERAGE_PROPOSAL", "The frozen procedure lacks the shared-age sampler") from error

    # Every identifier is fixed by the verifier. JSON-escaped fragments carry
    # original data only, and the byte-identical execution is emitted once.
    declarations = "".join(e2e_forward_native._byte_declaration(role, documents[role])
                           for role in _CAMPAIGN if role != "execution")
    request, procedure_pin, registration_head, issuer, source, key = map(json.dumps, witness_pins)
    bits = min(4096, limits.input_integer_bits)
    result_bits = min(16384, limits.arithmetic_bits)
    original = f"""import {MODULE}
{study}
end SharedStudyCandidateInput

namespace SharedStudyCoverageInput
open GeoLean.Statistics.SharedStudyCoverage
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

{declarations}
def original : Originals :=
  ⟨SharedStudyCandidateInput.original,
    ⟨⟨projectionBytes, requestBytes, transcriptBytes, outcomesBytes⟩,
      RegisteredForwardInput.executionBytes, procedureBytes, statisticsBytes⟩⟩
def pins : Pins := ⟨SharedStudyCandidateInput.custody,
  ⟨{request}, {procedure_pin}, {registration_head}, ⟨{issuer}, {source}, {key}⟩⟩, {json.dumps(proposal_pin)}⟩
def result := replay SharedAgeCandidateInput.wireLimits {bits} {result_bits} pins original
  SharedAgeCandidateInput.witnesses

theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have denied : result.isNone = true := by decide +kernel
    fail "SHARED_STUDY_COVERAGE: kernel confirmed refusal"

theorem certified : ∃ checked, result = some checked ∧
    Evidence SharedAgeCandidateInput.wireLimits {bits} {result_bits} pins original
      SharedAgeCandidateInput.witnesses checked := by
  let checked := result.get accepted
  have found : result = some checked := Option.eq_some_of_isSome accepted
  exact ⟨checked, found, replay_sound found⟩

#print axioms accepted
#print axioms certified

end SharedStudyCoverageInput
"""
    require(len(original.encode("utf-8")) <= min(_SOURCE_LIMIT, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return original, {"study": measured, "campaign": campaign, "sampler_proposal_sha256": proposal_pin,
                      "statistical_documents_sha256": {role: raw_digest(raw) for role, raw in documents.items()}}


def replay(inventory, expected_inventory, expected_request, forward, forward_pins, forward_bounds,
           prepare_campaign, installation, proof_source, *, budget=None, proof_request,
           expected_identification, forward_inventory, expected_forward_inventory):
    """Retain one owned kernel proof for the matched study and original statistics."""
    budget = budget or Budget()
    generated, originals = render_source(
        inventory, expected_inventory, expected_request, forward, forward_pins, forward_bounds,
        prepare_campaign, budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
    )
    evidence = check_owned_source(
        installation, (MODULE,), _METHODS, ("SharedStudyCoverageInput.accepted", THEOREM), generated, proof_source, budget,
        helpers=(Path(__file__), Path(shared_study_native.__file__), Path(e2e_forward_native.__file__),
                 Path(shared_age_inverse_native.__file__), Path(__file__).with_name("observation_native.py"),
                 Path(__file__).with_name("registered_fem_native.py")),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    return {"format": "geolean-shared-study-coverage-replay/1", "theorem": THEOREM,
            "originals": originals, "kernel_evidence": evidence}
