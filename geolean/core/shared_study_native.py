"""Owned identification proof over the selected forward and inverse originals."""

from pathlib import Path

from . import e2e_forward_native, shared_age_inverse_native
from .budget import Budget
from .codec import raw_digest
from .errors import require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Historical.SharedStudyIdentification"
THEOREM = "SharedStudyCandidateInput.certified"
REFUSAL = "SharedStudyCandidateInput.refused"
STAGED_THEOREM = "SharedStudyCandidateInput.certifiedFromUpstreams"
OBSERVED_MODULE = "IdentificationCandidateObserved"
_MAX_SOURCE = 16 * 1024 * 1024
_PAIRED = {"execution": "protocol", "numerical": "numerical", "request": "fem_request",
           "registration": "registration"}
_METHODS = tuple(f"{MODULE}.{name}" for name in
                 ("replay_sound", "mismatched_originals_refused", "decision_point_sound"))
_STAGED_METHODS = (f"{MODULE}.replayWithUpstreams_sound", f"{MODULE}.invalid_identification_refused")


def input_declarations(inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds, *,
                       budget, proof_request=None, expected_identification=None,
                       forward_inventory=None, expected_forward_inventory=None, refusal=False):
    """Render the independently measured original bytes in two separate namespaces."""
    require(type(refusal) is bool, "IDENTIFICATION_REPLAY_PROFILE")
    forward = e2e_forward_native.input_declarations(documents, forward_pins, forward_bounds, budget=budget)
    inverse, inverse_measured = shared_age_inverse_native.candidate_declarations(
        inventory, expected_inventory, expected_request, budget=budget, proof_request=proof_request,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
        include_identification=True,
    )
    require(expected_identification is None or inverse_measured["identification"] == expected_identification,
            "IDENTIFICATION_ORIGINAL_DIGEST")
    forward_measured = {role: raw_digest(documents[role]) for role in e2e_forward_native.DOCUMENTS}
    same = all(forward_measured[role] == inverse_measured[peer] for role, peer in _PAIRED.items())
    require(same != refusal, "IDENTIFICATION_SHARED_ORIGINALS")
    limits = budget.limits
    bits = min(4096, limits.input_integer_bits)
    result_bits = min(16384, limits.arithmetic_bits)
    source = f"""import {MODULE}

{forward}
{inverse}
namespace SharedStudyCandidateInput
open GeoLean.Historical.SharedStudyIdentification
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

def original : Originals :=
  ⟨RegisteredForwardInput.original, SharedAgeCandidateInput.original, SharedAgeCandidateInput.identificationBytes⟩
def custody : Custody :=
  ⟨RegisteredForwardInput.pins, SharedAgeCandidateInput.custody,
    SharedAgeCandidateInput.custody.inverse.identification⟩
def result := replay SharedAgeCandidateInput.wireLimits {bits} {result_bits} custody original
  SharedAgeCandidateInput.witnesses
"""
    require(len(source.encode("utf-8")) <= min(_MAX_SOURCE, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    return source, {"forward": forward_measured, "inverse": inverse_measured}


def render_source(inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds, *,
                  budget, proof_request=None, expected_identification=None,
                  forward_inventory=None, expected_forward_inventory=None, refusal=False, staged_interface=False,
                  observed_interface=False):
    """Render the selected study proof, staged interface, or original refusal."""
    profiles = (refusal, staged_interface, observed_interface)
    require(all(type(profile) is bool for profile in profiles) and sum(profiles) <= 1,
            "IDENTIFICATION_REPLAY_PROFILE")
    if observed_interface:
        require(proof_request is not None and expected_identification is not None
                and forward_inventory is not None and expected_forward_inventory is not None,
                "IDENTIFICATION_OBSERVED_SELECTION")
    source, measured = input_declarations(
        inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
        budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory, refusal=refusal,
    )
    if refusal:
        role, peer = next((key, paired) for key, paired in _PAIRED.items()
                          if measured["forward"][key] != measured["inverse"][paired])
        inverse_field = "request" if peer == "fem_request" else peer
        source += f"""
theorem differentOriginals : ¬ SameOriginals custody original := by
  intro agreement
  obtain ⟨execution, numerical, request, registration, _⟩ := agreement
  have changed : original.forward.{role} ≠ original.inverse.inverse.{inverse_field} := by decide +kernel
  exact changed {role}
theorem refused : result = none := mismatched_originals_refused differentOriginals

#print axioms differentOriginals
#print axioms refused
"""
    elif staged_interface:
        bits = min(4096, budget.limits.input_integer_bits)
        result_bits = min(16384, budget.limits.arithmetic_bits)
        source += f"""
def resultWithUpstreams := replayWithUpstreams SharedAgeCandidateInput.wireLimits custody original

theorem certifiedFromUpstreams {{forward inverse checked}}
    (forwardRead : GeoLean.Dynamics.E2EForwardPublication.replayBytes
      SharedAgeCandidateInput.wireLimits {bits} custody.forward original.forward
      SharedAgeCandidateInput.witnesses.bounds = some forward)
    (inverseRead : GeoLean.Dynamics.SharedAgeInverseInputs.replay SharedAgeCandidateInput.wireLimits
      {bits} {result_bits} custody.inverse original.inverse SharedAgeCandidateInput.witnesses = some inverse)
    (identificationRead : resultWithUpstreams forward inverse = some checked) :
    result = some checked ∧
      Consequences SharedAgeCandidateInput.wireLimits {bits} {result_bits} custody original
        SharedAgeCandidateInput.witnesses checked :=
  ⟨(replay_eq_withUpstreams forwardRead inverseRead).trans identificationRead,
    replayWithUpstreams_sound forwardRead inverseRead identificationRead⟩

theorem incompleteOriginalRefused
    (invalid : readFittedOriginal SharedAgeCandidateInput.wireLimits custody original.identification = none) :
    result = none := invalid_identification_refused invalid

#print axioms certifiedFromUpstreams
#print axioms incompleteOriginalRefused
"""
    else:
        bits = min(4096, budget.limits.input_integer_bits)
        result_bits = min(16384, budget.limits.arithmetic_bits)
        bound_equalities = " ∧\n    ".join(
            f"RegisteredForwardInput.bounds.{role} = SharedAgeCandidateInput.witnesses.bounds.{role}"
            for role in e2e_forward_native.BOUNDS
        )
        admission = ""
        premise = " (accepted : result.isSome = true)"
        admission_audit = ""
        if not observed_interface:
            admission = """theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have denied : result.isNone = true := by decide +kernel
    fail "IDENTIFICATION_REPLAY: kernel confirmed refusal"

"""
            premise = ""
            admission_audit = "#print axioms accepted\n"
        source += f"""
theorem sameOriginals : SameOriginals custody original :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sameFEMBounds :
    {bound_equalities} := by decide +kernel

{admission}theorem certified{premise} : ∃ checked, result = some checked ∧
    Consequences SharedAgeCandidateInput.wireLimits {bits} {result_bits} custody original
      SharedAgeCandidateInput.witnesses checked := by
  let checked := result.get accepted
  have found : result = some checked := Option.eq_some_of_isSome accepted
  exact ⟨checked, found, replay_sound found⟩

#print axioms sameOriginals
#print axioms sameFEMBounds
{admission_audit}#print axioms certified
"""
    source += "end SharedStudyCandidateInput\n"
    require(len(source.encode("utf-8")) <= min(_MAX_SOURCE, budget.limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def render_observed_study(inventory, expected_inventory, expected_request, documents, forward_pins,
                          forward_bounds, *, budget, proof_request, expected_identification,
                          forward_inventory, expected_forward_inventory):
    """Emit the conditional theorem and an observer for its exact compiled result."""
    source, measured = render_source(
        inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
        budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
        observed_interface=True,
    )
    observer = f"""import {OBSERVED_MODULE}

def main : IO Unit := do
  match SharedStudyCandidateInput.result with
  | none => throw (IO.userError "IDENTIFICATION_REPLAY: original input was refused")
  | some checked =>
    IO.println "SharedStudyCandidateInput.result.isSome = true"
    IO.println checked.decision.retained
    IO.println checked.decision.point
"""
    return source, observer, measured


def replay(inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
           installation, proof_source, *, budget=None, proof_request=None, expected_identification=None,
           forward_inventory=None, expected_forward_inventory=None, refusal=False, staged_interface=False):
    """Compile and retain the selected identification proof or staged interface."""
    budget = budget or Budget()
    source, measured = render_source(
        inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
        budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory, refusal=refusal,
        staged_interface=staged_interface,
    )
    if staged_interface:
        declarations = ("certifiedFromUpstreams", "incompleteOriginalRefused")
        methods, theorem = _STAGED_METHODS, STAGED_THEOREM
    elif refusal:
        declarations = ("differentOriginals", "refused")
        methods, theorem = _METHODS, REFUSAL
    else:
        declarations = ("sameOriginals", "sameFEMBounds", "accepted", "certified")
        methods, theorem = _METHODS, THEOREM
    audits = tuple(f"SharedStudyCandidateInput.{name}" for name in declarations)
    evidence = check_owned_source(
        installation, (MODULE,), methods, audits, source, proof_source, budget,
        helpers=(Path(__file__), Path(e2e_forward_native.__file__), Path(shared_age_inverse_native.__file__),
                 Path(__file__).with_name("observation_native.py"), Path(__file__).with_name("registered_fem_native.py")),
        source_limit=min(_MAX_SOURCE, budget.limits.bytes),
    )
    return {
        "format": ("geolean-shared-study-staged-interface/1" if staged_interface
                   else "geolean-shared-study-original-replay/1"),
        "inverse_inventory_sha256": expected_inventory,
        "inverse_proof_request_sha256": expected_request,
        "input_sha256": measured,
        "theorem": theorem,
        "kernel_evidence": evidence,
        **({"candidate_result_observed": False, "required_proof_equations": [
            "forwardRead", "inverseRead", "identificationRead",
        ]} if staged_interface else {}),
    }
