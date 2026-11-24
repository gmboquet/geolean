"""Verify the original Water–Carbon receiver rates and horizon functional."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_donor_native import (
    DECLARATION as DONOR_DECLARATION, FIELD_FILE, METHODS as DONOR_METHODS,
    SelectedDonorRates, donor_rate_inputs, render as render_donor, replay_files as donor_files,
)
from .water_carbon_nominal_inputs import select_nominal_replay_inputs
from .water_carbon_signed_inputs import _pin
from .water_carbon_slab_native import TIME_INDEXED_DECLARATION


MODULE = "GeoLean.Coupling.WaterCarbonReceiverRates"
DECLARATION = "WaterCarbonReceiverRateInput.checkedReceiverRates"
METHODS = (*DONOR_METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_registration", "Checked.original_candidate", "Checked.horizon_correspondence",
)))
CANDIDATE_FILE = "receiver-candidate.json"
REGISTRATION_FILE = "receiver-registration.json"
REFERENCE_FILE = "receiver-rate-reference.json"
_CODE = "WATER_CARBON_RECEIVER_RATES"
_MARKER = "GEOLEAN_WATER_CARBON_RECEIVER_RATES="


@dataclass(frozen=True)
class SelectedReceiverRates:
    donor: SelectedDonorRates
    candidate_sha256: str
    candidate_bytes: int
    candidate: bytes
    registration: bytes
    reference: bytes


def select_receiver_rate_inputs(inputs, *, budget):
    """Keep the exact receiver originals and the independent nominal reference."""
    return receiver_rate_inputs(select_nominal_replay_inputs(inputs, budget=budget), budget=budget)


def receiver_rate_inputs(nominal, *, budget):
    donor = donor_rate_inputs(nominal, budget=budget)
    projection = decode(nominal.projection, budget.limits)
    geometry = decode(donor.slabs.support.geometry, budget.limits)
    candidate = nominal.originals["stock_candidate"]
    registration = nominal.originals["stock_registration"]
    candidate_pin = raw_digest(candidate)
    registration_pin = raw_digest(registration)
    remap = decode(nominal.originals["remap"], budget.limits)
    require(candidate_pin == remap["candidate"] == projection["originals"]["stock_candidate"]["sha256"]
            and donor.slabs.support.indices["receiverDeclaration"] ==
            {"digest": registration_pin, "bytes": len(registration)}, _CODE + "_ORIGINALS")
    reference = {
        "format": "geolean-water-carbon-receiver-reference/1",
        "candidate_sha256": candidate_pin, "registration_sha256": registration_pin,
        "full_geometry_sha256": donor.slabs.support.indices["overlapAreas"]["digest"],
        "support_context_sha256": donor.slabs.context_sha256,
        "receiver_support": geometry["destination_support"],
        "receiver_cell_mean_discharge_m3_s": projection["receiver_cell_mean_discharge_m3_s"],
        "candidate_volume_by_receiver_m3": projection["candidate_volume_by_receiver_m3"],
        "horizon_candidate_volume_m3": projection["horizon"]["candidate_volume_m3"],
    }
    return SelectedReceiverRates(donor, candidate_pin, len(candidate), candidate,
                                 registration, canonical(reference, budget.limits))


def replay_files(selected):
    return {
        **donor_files(selected.donor),
        CANDIDATE_FILE: selected.candidate,
        REGISTRATION_FILE: selected.registration,
        REFERENCE_FILE: selected.reference,
    }


def render(selected, budget):
    donor = render_donor(selected.donor, budget)
    digest = json.dumps(_pin(selected.candidate_sha256, _CODE))
    size = selected.candidate_bytes
    require(type(size) is int and 0 < size <= budget.limits.bytes, _CODE + "_BYTES")
    return f"""import {MODULE}
{donor}
namespace WaterCarbonReceiverRateInput
open GeoLean.General (SourceIndex)
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)

def candidatePin : SourceIndex := ⟨{digest}, {size}⟩
def registration := (include_str "{REGISTRATION_FILE}").toUTF8.data.toList
def candidate := (include_str "{CANDIDATE_FILE}").toUTF8.data.toList
def reference := (include_str "{REFERENCE_FILE}").toUTF8.data.toList
def checked :=
  GeoLean.Coupling.WaterCarbonReceiverRates.checkWithDonor WaterCarbonDonorRateInput.checked
    WaterCarbonSlabInput.wireLimits {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits}
    candidatePin registration candidate reference

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedReceiverRates :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  decideOption admission
#print axioms checkedReceiverRates
#eval IO.println (if admission.val then "{_MARKER}MATCHED" else "{_MARKER}REFUSED")
end WaterCarbonReceiverRateInput
"""


def replay_receiver_rates(selected, installation, stage, *, budget):
    """Audit the staged receiver originals against the selected horizon."""
    stage = Path(stage)
    staged = replay_files(selected)
    require(sum(map(len, staged.values())) <= budget.limits.bytes, _CODE + "_BYTES")
    for name, raw in staged.items():
        parsed = decode(raw, budget.limits)
        if name not in (FIELD_FILE, CANDIDATE_FILE, REGISTRATION_FILE):
            require(raw == canonical(parsed, budget.limits), _CODE + "_CANONICAL", name)
        budget.tick(len(raw))
        with (stage / name).open("xb") as stream:
            stream.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, (TIME_INDEXED_DECLARATION, DONOR_DECLARATION, DECLARATION),
        render(selected, budget), stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_receiver_native", "water_carbon_donor_native", "water_carbon_nominal_inputs",
            "water_carbon_slab_native", "water_carbon_support_native", "water_carbon_shared_support",
            "water_carbon_signed_feedback", "water_carbon_signed_inputs", "spacetime_overlay",
        )),
    )
    lines = receipt["input_diagnostics"].splitlines()
    require([line for line in lines if line.startswith(_MARKER)] == [_MARKER + "MATCHED"], _CODE)
    return {**receipt, "scope": "signed_nominal_receiver_horizon", "declaration": DECLARATION,
            "receiver_candidate_sha256": raw_digest(selected.candidate),
            "receiver_registration_sha256": raw_digest(selected.registration),
            "reference_sha256": raw_digest(selected.reference)}
