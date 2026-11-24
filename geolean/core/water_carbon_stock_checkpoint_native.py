"""Check the selected stock originals against signed receiver checkpoint amounts."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_donor_native import DECLARATION as DONOR_DECLARATION, FIELD_FILE
from .water_carbon_nominal_inputs import select_nominal_replay_inputs
from .water_carbon_receiver_native import (
    DECLARATION as RECEIVER_DECLARATION, METHODS as RECEIVER_METHODS, CANDIDATE_FILE, REGISTRATION_FILE,
    SelectedReceiverRates, receiver_rate_inputs, render as render_receiver, replay_files as receiver_files,
)
from .water_carbon_signed_inputs import _pin
from .water_carbon_slab_native import TIME_INDEXED_DECLARATION


MODULE = "GeoLean.Coupling.WaterCarbonStockCheckpoints"
DECLARATION = "WaterCarbonStockCheckpointInput.checkedStockCheckpoints"
METHODS = (*RECEIVER_METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_configuration", "Checked.original_output", "Checked.checkpoint_correspondence",
)))
CONFIGURATION_FILE = "stock-configuration.json"
OUTPUT_FILE = "stock-output.json"
ORIGINAL_FILES = (FIELD_FILE, CANDIDATE_FILE, REGISTRATION_FILE, CONFIGURATION_FILE, OUTPUT_FILE)
_CODE = "WATER_CARBON_STOCK_CHECKPOINTS"
_MARKER = "GEOLEAN_WATER_CARBON_STOCK_CHECKPOINTS="


@dataclass(frozen=True)
class SelectedStockCheckpoints:
    receiver: SelectedReceiverRates
    configuration_index: tuple[str, int]
    output_index: tuple[str, int]
    configuration: bytes
    output: bytes


def select_stock_checkpoint_inputs(inputs, *, budget):
    """Select both stock originals from the same observed receiver and clock."""
    nominal = select_nominal_replay_inputs(inputs, budget=budget)
    return stock_checkpoint_inputs(nominal, inputs.publication["scope"]["input_roots"]["receiver"], budget=budget)


def stock_checkpoint_inputs(nominal, selected, *, budget):
    receiver = receiver_rate_inputs(nominal, budget=budget)
    originals = decode(nominal.projection, budget.limits)["originals"]

    def original(role, source):
        raw = nominal.originals[role]
        digest, size = raw_digest(raw), len(raw)
        require(digest == selected[source] and originals[role] == {"sha256": digest, "bytes": size},
                _CODE + "_ORIGINALS", role)
        return (digest, size), raw

    configuration_index, configuration = original("configuration", "configuration_sha256")
    output_index, output = original("stock_output", "output_sha256")
    return SelectedStockCheckpoints(receiver, configuration_index, output_index, configuration, output)


def replay_files(selected):
    return {**receiver_files(selected.receiver), CONFIGURATION_FILE: selected.configuration,
            OUTPUT_FILE: selected.output}


def render(selected, budget):
    receiver = render_receiver(selected.receiver, budget)

    def source_index(index):
        pin, size = index
        require(type(size) is int and 0 < size <= budget.limits.bytes, _CODE + "_BYTES")
        return f"⟨{json.dumps(_pin(pin, _CODE))}, {size}⟩"

    configuration = source_index(selected.configuration_index)
    output = source_index(selected.output_index)
    return f"""import {MODULE}
{receiver}
namespace WaterCarbonStockCheckpointInput
open GeoLean.Coupling.WaterCarbonStockCheckpoints (StockSelection)
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)

def stock : StockSelection := ⟨{configuration}, {output}⟩
def configuration := (include_str "{CONFIGURATION_FILE}").toUTF8.data.toList
def output := (include_str "{OUTPUT_FILE}").toUTF8.data.toList
def checked :=
  GeoLean.Coupling.WaterCarbonStockCheckpoints.checkWithReceiver WaterCarbonReceiverRateInput.checked
    WaterCarbonSlabInput.wireLimits {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits}
    stock configuration output

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedStockCheckpoints :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  decideOption admission
#print axioms checkedStockCheckpoints
#eval IO.println (if admission.val then "{_MARKER}MATCHED" else "{_MARKER}REFUSED")
end WaterCarbonStockCheckpointInput
"""


def replay_stock_checkpoints(selected, installation, stage, *, budget):
    """Audit the selected configuration and output against the checked receiver."""
    stage = Path(stage)
    staged = replay_files(selected)
    require(sum(map(len, staged.values())) <= budget.limits.bytes, _CODE + "_BYTES")
    for name, raw in staged.items():
        parsed = decode(raw, budget.limits)
        if name not in ORIGINAL_FILES:
            require(raw == canonical(parsed, budget.limits), _CODE + "_CANONICAL", name)
        budget.tick(len(raw))
        with (stage / name).open("xb") as stream:
            stream.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, (TIME_INDEXED_DECLARATION, DONOR_DECLARATION, RECEIVER_DECLARATION, DECLARATION),
        render(selected, budget), stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_stock_checkpoint_native", "water_carbon_receiver_native", "water_carbon_donor_native",
            "water_carbon_nominal_inputs", "water_carbon_slab_native", "water_carbon_support_native",
            "water_carbon_shared_support", "water_carbon_signed_feedback", "water_carbon_signed_inputs",
            "spacetime_overlay",
        )),
    )
    lines = receipt["input_diagnostics"].splitlines()
    require([line for line in lines if line.startswith(_MARKER)] == [_MARKER + "MATCHED"], _CODE)
    return {**receipt, "scope": "signed_nominal_stock_checkpoints", "declaration": DECLARATION,
            "stock_configuration_sha256": raw_digest(selected.configuration),
            "stock_output_sha256": raw_digest(selected.output)}
