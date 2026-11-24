"""Check measured Water–Carbon slab geometry or its fixed-weight factorization."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_shared_support import SharedSupport, _qtext, _rational, select_shared_support
from .water_carbon_signed_inputs import _pin
from .water_carbon_support_native import render_support_fields


MODULE = "GeoLean.Coupling.WaterCarbonSlabWeights"
DECLARATION = "WaterCarbonSlabInput.checkedFixedSlabs"
METHODS = tuple(f"{MODULE}.{name}" for name in (
    "Checked.balanced", "Checked.factorization", "Checked.original", "decideChecked",
))
TIME_INDEXED_DECLARATION = "WaterCarbonSlabInput.checkedTimeIndexedSlabs"
TIME_INDEXED_METHODS = tuple(f"{MODULE}.{name}" for name in (
    "CheckedTimeIndexed.local_coverage", "CheckedTimeIndexed.ordered_measurements",
    "CheckedTimeIndexed.original", "decideTimeIndexed",
))
STAGED_WITNESS = "time-slab-geometry.json"
_CODE = "WATER_CARBON_FIXED_SLAB_WEIGHTS"
_TIME_INDEXED_CODE = "WATER_CARBON_TIME_INDEXED_SLAB_GEOMETRY"


def _diagnostic_prefix(time_indexed):
    return "GEOLEAN_WATER_CARBON_TIME_INDEXED_SLABS=" if time_indexed else "GEOLEAN_WATER_CARBON_FIXED_SLABS="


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


def render(selected, budget, *, time_indexed=False):
    def quote(pin):
        return json.dumps(_pin(pin, _CODE))

    def rational(text, *, max_bits=None):
        q = _rational(text, budget, max_bits=max_bits)
        numerator, denominator = _qtext(q).split("/")
        return f"(({numerator} : ℚ) / {denominator})"

    clock = selected.support.clock
    roots = ", ".join(map(quote, (
        selected.publication, selected.link_graph, selected.context_sha256, clock["frame"], clock["time_datum"],
    )))
    support = render_support_fields(selected.support.indices, _CODE)
    knots = ", ".join(map(rational, clock["vertex_times"]))
    slabs = ", ".join(map(quote, selected.slab_sha256s))
    limits = budget.limits
    prefix = _diagnostic_prefix(time_indexed)
    profile, checker, theorem, decision = "", "check", "checkedFixedSlabs", "decideChecked"
    selected_term, bits = "selected", limits.input_integer_bits
    if time_indexed:
        # These domain values are read from the measured projection preserved
        # with the host selection, independently of the staged witness bytes.
        measured = decode(selected.support.time_slabs, limits)
        domain = ", ".join(rational(row["domain_area_time"], max_bits=limits.arithmetic_bits)
                           for row in measured["slabs"])
        profile = f"def measured : TimeIndexedSelection := ⟨selected, [{domain}]⟩\n"
        checker, theorem, decision = "checkTimeIndexed", "checkedTimeIndexedSlabs", "decideTimeIndexed"
        selected_term, bits = "measured", limits.arithmetic_bits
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
{profile}
def original := (include_str "{STAGED_WITNESS}").toUTF8.data.toList
def checked := {checker} wireLimits {bits} {selected_term} original
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem {theorem} :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  {decision} admission
#print axioms {theorem}
#eval IO.println (if admission.val then "{prefix}MATCHED" else "{prefix}REFUSED")
end WaterCarbonSlabInput
"""


def _replay(selected, installation, stage, budget, *, time_indexed):
    code = _TIME_INDEXED_CODE if time_indexed else _CODE
    declaration = TIME_INDEXED_DECLARATION if time_indexed else DECLARATION
    methods = TIME_INDEXED_METHODS if time_indexed else METHODS
    stage = Path(stage)
    raw = selected.original
    require(0 < len(raw) <= budget.limits.bytes and raw == canonical(decode(raw, budget.limits), budget.limits), code)
    budget.tick(len(raw))
    with (stage / STAGED_WITNESS).open("xb") as witness:
        witness.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), methods, (declaration,), render(selected, budget, time_indexed=time_indexed),
        stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_slab_native", "water_carbon_support_native", "water_carbon_shared_support",
            "water_carbon_signed_inputs", "spacetime_overlay",
        )),
    )
    prefix = _diagnostic_prefix(time_indexed)
    outcome = [line for line in receipt["input_diagnostics"].splitlines() if line.startswith(prefix)]
    require(outcome == [prefix + "MATCHED"], code)
    scope = "time_indexed_slab_geometry" if time_indexed else "fixed_slab_weights"
    return {**receipt, "scope": scope, "declaration": declaration,
            "slab_witness_sha256": raw_digest(raw), "context_sha256": selected.context_sha256,
            "slab_sha256s": list(selected.slab_sha256s)}


def replay_fixed_weights(selected, installation, stage, *, budget):
    """Check the optional fixed-weight factorization."""
    return _replay(selected, installation, stage, budget, time_indexed=False)


def replay_time_indexed_geometry(selected, installation, stage, *, budget):
    """Check ordered coverage and measured area-time with local cell rosters."""
    return _replay(selected, installation, stage, budget, time_indexed=True)
