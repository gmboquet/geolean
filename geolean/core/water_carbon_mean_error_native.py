"""Bind the selected Water–Carbon mean-error roster to the nominal replay."""

from dataclasses import dataclass
import json
from pathlib import Path

from . import water_carbon_mapped_checkpoint_native as mapped
from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_signed_inputs import _pin
from .water_carbon_uncertainty_inputs import select_mean_error_inputs


MODULE = "GeoLean.Coupling.WaterCarbonMeanErrorRoster"
DECLARATION = "WaterCarbonMeanErrorRosterInput.checkedMeanErrorRoster"
METHODS = (*mapped.METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_remap", "Checked.original_registration", "Checked.roster_agrees", "Checked.original_reference",
)))
LINK_FILE = "water-carbon-link.json"
REMAP_FILE = "water-carbon-remap.json"
REFERENCE_FILE = "shared-mean-error-reference.json"
_CODE = "WATER_CARBON_MEAN_ERROR_ROSTER"
_MARKER = "GEOLEAN_WATER_CARBON_MEAN_ERROR_ROSTER="


@dataclass(frozen=True)
class SelectedMeanErrorRoster:
    mapped: mapped.SelectedMappedCheckpoints
    link: bytes
    remap_index: tuple[str, int]
    remap: bytes
    basis: dict[str, bytes]
    reference_index: tuple[str, int]
    reference: bytes


def select_roster_inputs(inputs, *, budget):
    mean_error = select_mean_error_inputs(inputs, budget=budget)
    nominal = mean_error.nominal
    remap = nominal.originals["remap"]
    reference = mean_error.projection
    return SelectedMeanErrorRoster(
        mapped.mapped_checkpoint_inputs(nominal, inputs.publication["scope"], budget=budget),
        nominal.originals["link"], (raw_digest(remap), len(remap)), remap,
        mean_error.basis_originals, (raw_digest(reference), len(reference)), reference,
    )


def replay_files(selected):
    return {
        **mapped.replay_files(selected.mapped), LINK_FILE: selected.link,
        REMAP_FILE: selected.remap, REFERENCE_FILE: selected.reference,
    }


def _index(value, budget):
    digest, size = value
    require(type(size) is int and 0 < size <= budget.limits.bytes, _CODE + "_BYTES")
    return f"⟨{json.dumps(_pin(digest, _CODE))}, {size}⟩"


def render(selected, budget):
    remap = _index(selected.remap_index, budget)
    reference = _index(selected.reference_index, budget)
    slab = selected.mapped.stock.receiver.donor.slabs.original
    slab_index = _index((raw_digest(slab), len(slab)), budget)
    basis = ", ".join(_index((pin, len(raw)), budget) for pin, raw in sorted(selected.basis.items()))
    return f"""import {MODULE}
{mapped.render(selected.mapped, budget)}
namespace WaterCarbonMeanErrorRosterInput
open GeoLean.Coupling.WaterCarbonMeanErrorRoster (Selected Documents check)
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)
open GeoLean.Coupling.WaterCarbonDonorRates (Mean)
open GeoLean.General (SourceIndex)

def selection : Selected := ⟨WaterCarbonSlabInput.selected, {remap}, WaterCarbonReceiverRateInput.candidatePin,
  WaterCarbonStockCheckpointInput.stock, WaterCarbonMappedCheckpointInput.native, {slab_index}, {reference}, [{basis}]⟩
def originals : Documents := ⟨(include_str "{LINK_FILE}").toUTF8.data.toList,
  (include_str "{REMAP_FILE}").toUTF8.data.toList, WaterCarbonReceiverRateInput.registration,
  (include_str "{REFERENCE_FILE}").toUTF8.data.toList⟩
def donors := (WaterCarbonMappedCheckpointInput.checked.map fun nominal =>
  nominal.stockResult.receiver.donor.donor.means.map Mean.cell).getD []
def checked :=
  if WaterCarbonMappedCheckpointInput.checked.isSome then
    check WaterCarbonSlabInput.wireLimits {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits}
      selection donors originals
  else none

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedMeanErrorRoster :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  decideOption admission
#print axioms checkedMeanErrorRoster
#eval IO.println (if admission.val then "{_MARKER}MATCHED" else "{_MARKER}REFUSED")
end WaterCarbonMeanErrorRosterInput
"""


def replay_roster(selected, installation, stage, *, budget):
    """Check the registered mode and basis correspondence using fresh proofs."""
    stage = Path(stage)
    receiver = selected.mapped.stock.receiver
    indices = receiver.donor.slabs.support.indices
    require(indices["transferRequest"] == {"digest": raw_digest(selected.link), "bytes": len(selected.link)}
            and selected.remap_index == (raw_digest(selected.remap), len(selected.remap))
            and selected.reference_index == (raw_digest(selected.reference), len(selected.reference))
            and selected.mapped.projection_index == (raw_digest(selected.mapped.projection), len(selected.mapped.projection)),
            _CODE + "_ORIGINALS")
    staged = replay_files(selected)
    require(sum(map(len, (*staged.values(), *selected.basis.values()))) <= budget.limits.bytes, _CODE + "_BYTES")
    for name, raw in staged.items():
        parsed = decode(raw, budget.limits)
        if name not in (*mapped.ORIGINAL_FILES, LINK_FILE, REMAP_FILE):
            require(raw == canonical(parsed, budget.limits), _CODE + "_CANONICAL", name)
        budget.tick(len(raw))
        with (stage / name).open("xb") as stream:
            stream.write(raw)
    for pin, raw in sorted(selected.basis.items()):
        require(raw_digest(raw) == _pin(pin, _CODE), _CODE + "_BASIS_ORIGINAL")
        budget.tick(len(raw))
        with (stage / f"basis-{pin.removeprefix('sha256:')}").open("xb") as stream:
            stream.write(raw)
    helpers = (*mapped.HELPER_NAMES, "water_carbon_uncertainty_inputs", "water_carbon_mean_error_native")
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, (*mapped.DECLARATIONS, DECLARATION), render(selected, budget),
        stage / "Proof.lean", budget, helpers=tuple(directory / f"{name}.py" for name in helpers),
    )
    require(mapped._outcomes(receipt, _MARKER) == ["MATCHED"], _CODE)
    return {**receipt, "scope": "signed_mean_error_roster", "declaration": DECLARATION,
            "reference_sha256": selected.reference_index[0], "basis_sha256s": sorted(selected.basis)}
