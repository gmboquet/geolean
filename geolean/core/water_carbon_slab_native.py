"""Check a fixed-weight factorization of measured Water–Carbon slab geometry."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_shared_support import SharedSupport, _rational, select_shared_support
from .water_carbon_signed_inputs import _pin
from .water_carbon_support_native import render_support_fields


MODULE = "GeoLean.Coupling.WaterCarbonSlabWeights"
DECLARATION = "WaterCarbonSlabInput.checkedFixedSlabs"
METHODS = tuple(f"{MODULE}.{name}" for name in (
    "Checked.balanced", "Checked.factorization", "Checked.original", "decideChecked",
))
STAGED_WITNESS = "time-slab-geometry.json"
_CODE = "WATER_CARBON_FIXED_SLAB_WEIGHTS"
_ACCEPT = "GEOLEAN_WATER_CARBON_FIXED_SLABS=MATCHED"
_REFUSE = "GEOLEAN_WATER_CARBON_FIXED_SLABS=REFUSED"


@dataclass(frozen=True)
class SelectedSlabGeometry:
    publication: str
    link_graph: str
    support: SharedSupport
    context_sha256: str
    slab_sha256s: tuple[str, ...]
    original: bytes


def select_slab_geometry(inputs, *, budget):
    """Generate the exact slab bytes and independent role data from the archive."""
    support = select_shared_support(inputs, budget=budget, include_time_slabs=True)
    raw = support.time_slabs
    witness = decode(raw, budget.limits)
    roots = inputs.request["inputs"]
    return SelectedSlabGeometry(
        roots["publication"], roots["link_graph"], support, witness["context_sha256"],
        tuple(row["sha256"] for row in witness["slabs"]), raw,
    )


def render(selected, budget):
    def quote(pin):
        return json.dumps(_pin(pin, _CODE))

    def rational(text):
        q = _rational(text, budget)
        return f"(({q.numerator} : ℚ) / {q.denominator})"

    clock = selected.support.clock
    roots = ", ".join(map(quote, (
        selected.publication, selected.link_graph, selected.context_sha256, clock["frame"], clock["time_datum"],
    )))
    support = render_support_fields(selected.support.indices, _CODE)
    knots = ", ".join(map(rational, clock["vertex_times"]))
    slabs = ", ".join(map(quote, selected.slab_sha256s))
    limits = budget.limits
    return f"""import {MODULE}

set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

namespace WaterCarbonSlabInput
open GeoLean.Coupling.WaterCarbonPrefix (Support)
open GeoLean.Coupling.WaterCarbonSlabWeights
open GeoLean.Wire (Limits)

def wireLimits : Limits := ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def support : Support where
{support}
def selected : Selection := ⟨{roots}, support, [{knots}], [{slabs}]⟩

def original := (include_str "{STAGED_WITNESS}").toUTF8.data.toList
def checked := check wireLimits {limits.input_integer_bits} selected original
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedFixedSlabs :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  decideChecked admission
#print axioms checkedFixedSlabs
#eval IO.println (if admission.val then "{_ACCEPT}" else "{_REFUSE}")
end WaterCarbonSlabInput
"""


def replay_fixed_weights(selected, installation, stage, *, budget):
    """Check the measured witness in the approved compiler and audit the result."""
    stage = Path(stage)
    raw = selected.original
    require(0 < len(raw) <= budget.limits.bytes and raw == canonical(decode(raw, budget.limits), budget.limits), _CODE)
    budget.tick(len(raw))
    with (stage / STAGED_WITNESS).open("xb") as witness:
        witness.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, (DECLARATION,), render(selected, budget), stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_slab_native", "water_carbon_support_native", "water_carbon_shared_support",
            "water_carbon_signed_inputs", "spacetime_overlay",
        )),
    )
    outcome = [line for line in receipt["input_diagnostics"].splitlines() if line in (_ACCEPT, _REFUSE)]
    require(outcome == [_ACCEPT], _CODE)
    return {**receipt, "scope": "fixed_slab_weights", "declaration": DECLARATION,
            "slab_witness_sha256": raw_digest(raw), "context_sha256": selected.context_sha256,
            "slab_sha256s": list(selected.slab_sha256s)}
