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
from .water_carbon_support_native import publication_context, render_publication_context


MODULE = "GeoLean.Coupling.WaterCarbonMappedCheckpoints"
DECLARATION = "WaterCarbonMappedCheckpointInput.checkedMappedCheckpoints"
METHODS = (*STOCK_METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_projection", "Checked.exact_comparison", "CheckedInput.conserves_mapped_prefix",
)))
DECLARATIONS = (TIME_INDEXED_DECLARATION, DONOR_DECLARATION, RECEIVER_DECLARATION, STOCK_DECLARATION, DECLARATION)
HELPER_NAMES = (
    "water_carbon_mapped_checkpoint_native", "water_carbon_stock_checkpoint_native",
    "water_carbon_receiver_native", "water_carbon_donor_native", "water_carbon_nominal_inputs",
    "water_carbon_slab_native", "water_carbon_support_native", "water_carbon_shared_support",
    "water_carbon_signed_feedback", "water_carbon_signed_inputs", "spacetime_overlay",
)
NOMINAL_FILE = "retained-nominal-water-volumes.json"
_CODE = "WATER_CARBON_MAPPED_CHECKPOINTS"
_MARKER = "GEOLEAN_WATER_CARBON_MAPPED_CHECKPOINTS="
STATEMENT_ROLE = "signed_nominal_conservation"
STATEMENT_FORMAT = "geolean-water-carbon-signed-nominal-conservation-statement/1"
STATEMENT_MODULE = "GeoLean.Coupling.WaterCarbonNominalStatement"
STATEMENT_DECLARATION = "WaterCarbonNominalStatementInput.checkedSignedNominalConservation"
STATEMENT_FILE = f"claim-{STATEMENT_ROLE}"
_STATEMENT_CODE = "WATER_CARBON_NOMINAL_STATEMENT"
_STATEMENT_MARKER = "GEOLEAN_WATER_CARBON_NOMINAL_STATEMENT="
_STATEMENT_METHODS = tuple(f"{STATEMENT_MODULE}.{name}" for name in (
    "Checked.original_statement", "Checked.matches_selected_projection",
))


@dataclass(frozen=True)
class SelectedMappedCheckpoints:
    stock: SelectedStockCheckpoints
    projection_index: tuple[str, int]
    projection: bytes


@dataclass(frozen=True)
class SelectedNominalStatement:
    mapped: SelectedMappedCheckpoints
    context: dict
    digest: str
    original: bytes


def select_mapped_checkpoint_inputs(inputs, *, budget):
    """Keep the native nominal report with its selected stock originals."""
    nominal = select_nominal_replay_inputs(inputs, budget=budget)
    return mapped_checkpoint_inputs(nominal, inputs.publication["scope"], budget=budget)


def mapped_checkpoint_inputs(nominal, scope, *, budget):
    stock = stock_checkpoint_inputs(nominal, scope["input_roots"]["receiver"], budget=budget)
    raw = nominal.native_projection
    pin = raw_digest(raw)
    derived = scope["derived_roots"]
    require(pin == derived["nominal_lateral_water_volume_projection_sha256"]
            and stock.configuration_index[0] == derived["proof_nodes"]["water-carbon-stock-balance"]["source_sha256"],
            _CODE + "_ORIGINALS")
    return SelectedMappedCheckpoints(stock, (pin, len(raw)), raw)


def select_nominal_statement(inputs, *, budget):
    claim = inputs.request["claims"][STATEMENT_ROLE]
    require(claim["declaration"] == STATEMENT_DECLARATION, _STATEMENT_CODE)
    original = inputs.read_statement(STATEMENT_ROLE)
    mapped = select_mapped_checkpoint_inputs(inputs, budget=budget)
    return SelectedNominalStatement(mapped, publication_context(inputs), claim["statement_sha256"], original)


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
{_render_assessment("checkedMappedCheckpoints", _MARKER)}
end WaterCarbonMappedCheckpointInput
"""


def _render_assessment(name, marker):
    return f"""
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def assessed : {{ result : Option Bool // outcome = result }} := by
  first
  | exact ⟨some true, by decide +kernel⟩
  | exact ⟨some false, by decide +kernel⟩
  | exact ⟨none, by decide +kernel⟩

def admission : {{ accepted : Bool // checked.isSome = accepted }} :=
  ⟨assessed.val.isSome, by simpa [outcome] using congrArg Option.isSome assessed.property⟩

theorem {name} :
    (if admission.val then ∃ certificate, checked = some certificate else checked = none) ∧
      outcome = assessed.val :=
  ⟨decideOption admission, assessed.property⟩
#print axioms {name}
#eval match assessed.val with
  | none => IO.println "{marker}REFUSED"
  | some true => IO.println "{marker}CONSERVED"
  | some false => IO.println "{marker}ADVERSE"
"""


def render_nominal_statement(selected, budget):
    context = render_publication_context(selected.context, _STATEMENT_CODE)
    pin = json.dumps(_pin(selected.digest, _STATEMENT_CODE))
    return f"""import {STATEMENT_MODULE}
{render(selected.mapped, budget)}
namespace WaterCarbonNominalStatementInput
open GeoLean.Coupling.WaterCarbonNominalStatement (check)
open GeoLean.Coupling.WaterCarbonSupportStatement (Context)
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)
open GeoLean.General (SourceIndex)

def context : Context := {context}
def statement : SourceIndex := ⟨{pin}, {len(selected.original)}⟩
def original := (include_str "{STATEMENT_FILE}").toUTF8.data.toList
def expected := WaterCarbonMappedCheckpointInput.checked.map fun result => result.nominal.projection
def checked := check WaterCarbonSlabInput.wireLimits {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits}
  context WaterCarbonStockCheckpointInput.stock WaterCarbonMappedCheckpointInput.native statement original expected
def outcome := checked.map fun result => result.projection.conserved
{_render_assessment("checkedSignedNominalConservation", _STATEMENT_MARKER)}
end WaterCarbonNominalStatementInput
"""


def _outcomes(receipt, marker):
    return [line.removeprefix(marker) for line in receipt["input_diagnostics"].splitlines() if line.startswith(marker)]


def _replay(selected, installation, stage, budget, statement=None):
    stage = Path(stage)
    staged = replay_files(selected)
    methods = METHODS
    module = MODULE
    declarations = DECLARATIONS
    if statement is None:
        source = render(selected, budget)
    else:
        require(raw_digest(statement.original) == statement.digest, _STATEMENT_CODE)
        staged[STATEMENT_FILE] = statement.original
        module = STATEMENT_MODULE
        methods += _STATEMENT_METHODS
        declarations += (STATEMENT_DECLARATION,)
        source = render_nominal_statement(statement, budget)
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
        installation, (module,), methods, declarations, source, stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in HELPER_NAMES),
    )
    outcomes = _outcomes(receipt, _MARKER)
    require(outcomes in (["CONSERVED"], ["ADVERSE"]), _CODE)
    return {**receipt, "scope": "signed_nominal_mapped_checkpoints", "declaration": DECLARATION,
            "native_nominal_projection_sha256": selected.projection_index[0],
            "all_nominal_amounts_conserved": outcomes == ["CONSERVED"]}


def replay_mapped_checkpoints(selected, installation, stage, *, budget):
    """Replay and compare exact signed nominal rows using the selected clock."""
    return _replay(selected, installation, stage, budget)


def replay_nominal_statement(selected, installation, stage, *, budget):
    """Replay the original nominal statement with the checked checkpoint projection."""
    receipt = _replay(selected.mapped, installation, stage, budget, selected)
    require(_outcomes(receipt, _STATEMENT_MARKER) == _outcomes(receipt, _MARKER), _STATEMENT_CODE)
    return {**receipt, "scope": STATEMENT_ROLE, "claim_sha256": selected.digest,
            "claim_declaration": STATEMENT_DECLARATION}
