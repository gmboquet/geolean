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
_MAX_SOURCE = 16 * 1024 * 1024
_PAIRED = {"execution": "protocol", "numerical": "numerical", "request": "fem_request",
           "registration": "registration"}
_METHODS = tuple(f"{MODULE}.{name}" for name in
                 ("replay_sound", "mismatched_originals_refused", "decision_point_sound"))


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
                  forward_inventory=None, expected_forward_inventory=None, refusal=False):
    """Render the combined theorem or prove refusal of a changed shared original."""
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
    else:
        bits = min(4096, budget.limits.input_integer_bits)
        result_bits = min(16384, budget.limits.arithmetic_bits)
        bound_equalities = " ∧\n    ".join(
            f"RegisteredForwardInput.bounds.{role} = SharedAgeCandidateInput.witnesses.bounds.{role}"
            for role in e2e_forward_native.BOUNDS
        )
        source += f"""
theorem sameOriginals : SameOriginals custody original :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sameFEMBounds :
    {bound_equalities} := by decide +kernel

theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have denied : result.isNone = true := by decide +kernel
    fail "IDENTIFICATION_REPLAY: kernel confirmed refusal"

theorem certified : ∃ checked, result = some checked ∧
    Consequences SharedAgeCandidateInput.wireLimits {bits} {result_bits} custody original
      SharedAgeCandidateInput.witnesses checked := by
  let checked := result.get accepted
  have found : result = some checked := Option.eq_some_of_isSome accepted
  exact ⟨checked, found, replay_sound found⟩

#print axioms sameOriginals
#print axioms sameFEMBounds
#print axioms accepted
#print axioms certified
"""
    source += "end SharedStudyCandidateInput\n"
    require(len(source.encode("utf-8")) <= min(_MAX_SOURCE, budget.limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def replay(inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
           installation, proof_source, *, budget=None, proof_request=None, expected_identification=None,
           forward_inventory=None, expected_forward_inventory=None, refusal=False):
    """Retain the audited combined proof over the selected study originals."""
    budget = budget or Budget()
    source, measured = render_source(
        inventory, expected_inventory, expected_request, documents, forward_pins, forward_bounds,
        budget=budget, proof_request=proof_request, expected_identification=expected_identification,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory, refusal=refusal,
    )
    declarations = ("differentOriginals", "refused") if refusal else (
        "sameOriginals", "sameFEMBounds", "accepted", "certified",
    )
    audits = tuple(f"SharedStudyCandidateInput.{name}" for name in declarations)
    evidence = check_owned_source(
        installation, (MODULE,), _METHODS, audits, source, proof_source, budget,
        helpers=(Path(__file__), Path(e2e_forward_native.__file__), Path(shared_age_inverse_native.__file__),
                 Path(__file__).with_name("observation_native.py"), Path(__file__).with_name("registered_fem_native.py")),
        source_limit=min(_MAX_SOURCE, budget.limits.bytes),
    )
    return {
        "format": "geolean-shared-study-original-replay/1",
        "inverse_inventory_sha256": expected_inventory,
        "inverse_proof_request_sha256": expected_request,
        "input_sha256": measured,
        "theorem": REFUSAL if refusal else THEOREM,
        "kernel_evidence": evidence,
    }
