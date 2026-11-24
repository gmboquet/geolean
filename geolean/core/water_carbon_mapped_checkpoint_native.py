"""Check retained Water–Carbon nominal volumes and their signed residuals."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_donor_native import DECLARATION as DONOR_DECLARATION
from .water_carbon_nominal_inputs import select_nominal_replay_inputs
from .water_carbon_receiver_native import DECLARATION as RECEIVER_DECLARATION
from .water_carbon_signed_inputs import _pin
from .water_carbon_slab_native import TIME_INDEXED_DECLARATION
from .water_carbon_stock_checkpoint_native import (
    DECLARATION as STOCK_DECLARATION, METHODS as STOCK_METHODS, ORIGINAL_FILES,
    SelectedStockCheckpoints, render as render_stock, replay_files as stock_files, stock_checkpoint_inputs,
)


MODULE = "GeoLean.Coupling.WaterCarbonMappedCheckpoints"
DECLARATION = "WaterCarbonMappedCheckpointInput.checkedMappedCheckpoints"
METHODS = (*STOCK_METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_projection", "Checked.exact_comparison", "CheckedInput.conserves_mapped_prefix",
)))
NOMINAL_FILE = "retained-nominal-water-volumes.json"
_CODE = "WATER_CARBON_MAPPED_CHECKPOINTS"
_MARKER = "GEOLEAN_WATER_CARBON_MAPPED_CHECKPOINTS="


@dataclass(frozen=True)
class SelectedMappedCheckpoints:
    stock: SelectedStockCheckpoints
    projection_index: tuple[str, int]
    projection: bytes


def select_mapped_checkpoint_inputs(inputs, *, budget):
    """Keep the native nominal report with its selected stock originals."""
    nominal = select_nominal_replay_inputs(inputs, budget=budget)
    scope = inputs.publication["scope"]
    stock = stock_checkpoint_inputs(nominal, scope["input_roots"]["receiver"], budget=budget)
    raw = nominal.native_projection
    pin = raw_digest(raw)
    derived = scope["derived_roots"]
    require(pin == derived["nominal_lateral_water_volume_projection_sha256"]
            and stock.configuration_index[0] == derived["proof_nodes"]["water-carbon-stock-balance"]["source_sha256"],
            _CODE + "_ORIGINALS")
    return SelectedMappedCheckpoints(stock, (pin, len(raw)), raw)


def replay_files(selected):
    return {**stock_files(selected.stock), NOMINAL_FILE: selected.projection}


def render(selected, budget):
    stock = render_stock(selected.stock, budget)
    pin, size = selected.projection_index
    require(type(size) is int and 0 < size <= budget.limits.bytes, _CODE + "_BYTES")
    return f"""import {MODULE}
{stock}
namespace WaterCarbonMappedCheckpointInput
open GeoLean.General (SourceIndex)
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)

def native : SourceIndex := ⟨{json.dumps(_pin(pin, _CODE))}, {size}⟩
def projection := (include_str "{NOMINAL_FILE}").toUTF8.data.toList
def checked :=
  GeoLean.Coupling.WaterCarbonMappedCheckpoints.checkWithStock WaterCarbonStockCheckpointInput.checked
    WaterCarbonSlabInput.wireLimits {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits} native projection
def outcome := checked.map fun result => result.nominal.projection.conserved

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def assessed : {{ result : Option Bool // outcome = result }} := by
  first
  | exact ⟨some true, by decide +kernel⟩
  | exact ⟨some false, by decide +kernel⟩
  | exact ⟨none, by decide +kernel⟩

def admission : {{ accepted : Bool // checked.isSome = accepted }} :=
  ⟨assessed.val.isSome, by simpa [outcome] using congrArg Option.isSome assessed.property⟩

theorem checkedMappedCheckpoints :
    (if admission.val then ∃ certificate, checked = some certificate else checked = none) ∧
      outcome = assessed.val :=
  ⟨decideOption admission, assessed.property⟩
#print axioms checkedMappedCheckpoints
#eval match assessed.val with
  | none => IO.println "{_MARKER}REFUSED"
  | some true => IO.println "{_MARKER}CONSERVED"
  | some false => IO.println "{_MARKER}ADVERSE"
end WaterCarbonMappedCheckpointInput
"""


def replay_mapped_checkpoints(selected, installation, stage, *, budget):
    """Replay and compare exact signed nominal rows using the selected clock."""
    stage = Path(stage)
    staged = replay_files(selected)
    require(sum(map(len, staged.values())) <= budget.limits.bytes, _CODE + "_BYTES")
    require(selected.projection_index == (raw_digest(selected.projection), len(selected.projection)),
            _CODE + "_ORIGINALS")
    for name, raw in staged.items():
        parsed = decode(raw, budget.limits)
        if name not in ORIGINAL_FILES:
            require(raw == canonical(parsed, budget.limits), _CODE + "_CANONICAL", name)
        budget.tick(len(raw))
        with (stage / name).open("xb") as stream:
            stream.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS,
        (TIME_INDEXED_DECLARATION, DONOR_DECLARATION, RECEIVER_DECLARATION, STOCK_DECLARATION, DECLARATION),
        render(selected, budget), stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_mapped_checkpoint_native", "water_carbon_stock_checkpoint_native",
            "water_carbon_receiver_native", "water_carbon_donor_native", "water_carbon_nominal_inputs",
            "water_carbon_slab_native", "water_carbon_support_native", "water_carbon_shared_support",
            "water_carbon_signed_feedback", "water_carbon_signed_inputs", "spacetime_overlay",
        )),
    )
    outcomes = [line.removeprefix(_MARKER) for line in receipt["input_diagnostics"].splitlines()
                if line.startswith(_MARKER)]
    require(outcomes in (["CONSERVED"], ["ADVERSE"]), _CODE)
    return {**receipt, "scope": "signed_nominal_mapped_checkpoints", "declaration": DECLARATION,
            "native_nominal_projection_sha256": selected.projection_index[0],
            "all_nominal_amounts_conserved": outcomes == ["CONSERVED"]}
