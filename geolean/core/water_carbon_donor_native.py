"""Replay the original donor means on checked Water–Carbon slab geometry."""

from dataclasses import dataclass
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_nominal_inputs import select_nominal_replay_inputs
from .water_carbon_slab_native import (
    STAGED_WITNESS, TIME_INDEXED_DECLARATION, TIME_INDEXED_METHODS, SelectedSlabGeometry, render as render_slabs,
)


MODULE = "GeoLean.Coupling.WaterCarbonDonorRates"
DECLARATION = "WaterCarbonDonorRateInput.checkedDonorRates"
METHODS = (*TIME_INDEXED_METHODS, *(f"{MODULE}.{name}" for name in (
    "Checked.original_field", "Checked.rate_correspondence", "Checked.conserves_signed_prefix",
)))
FIELD_FILE = "donor-field.json"
REFERENCE_FILE = "donor-rate-reference.json"
_CODE = "WATER_CARBON_DONOR_RATES"
_MARKER = "GEOLEAN_WATER_CARBON_DONOR_RATES="


@dataclass(frozen=True)
class SelectedDonorRates:
    slabs: SelectedSlabGeometry
    field: bytes
    reference: bytes


def select_donor_rate_inputs(inputs, *, budget):
    """Keep the admitted donor bytes and a separate original-backed rate reference."""
    return donor_rate_inputs(select_nominal_replay_inputs(inputs, budget=budget), budget=budget)


def donor_rate_inputs(nominal, *, budget):
    selected = nominal.slabs
    rates = decode(nominal.projection, budget.limits)
    geometry = decode(selected.support.geometry, budget.limits)
    field = nominal.originals["donor_field"]
    measured = selected.support.indices["donorField"]
    require(measured == {"digest": raw_digest(field), "bytes": len(field)}, _CODE + "_FIELD")
    reference = {
        "format": "geolean-water-carbon-donor-reference/1",
        "field_sha256": measured["digest"],
        "full_geometry_sha256": selected.support.indices["overlapAreas"]["digest"],
        "support_context_sha256": selected.context_sha256,
        "source_support": geometry["source_support"],
        "slabs": [{key: row[key] for key in ("slab_sha256", "donor_density_m_s")} for row in rates["slabs"]],
    }
    return SelectedDonorRates(selected, field, canonical(reference, budget.limits))


def replay_files(selected):
    return {
        STAGED_WITNESS: selected.slabs.original,
        FIELD_FILE: selected.field,
        REFERENCE_FILE: selected.reference,
    }


def render(selected, budget):
    slabs = render_slabs(selected.slabs, budget, time_indexed=True)
    return f"""import {MODULE}
{slabs}
namespace WaterCarbonDonorRateInput
open GeoLean.Coupling.WaterCarbonSlabWeights (decideOption)

def field := (include_str "{FIELD_FILE}").toUTF8.data.toList
def reference := (include_str "{REFERENCE_FILE}").toUTF8.data.toList
def checked :=
  GeoLean.Coupling.WaterCarbonDonorRates.checkWithGeometry WaterCarbonSlabInput.checked WaterCarbonSlabInput.wireLimits
    {budget.limits.input_integer_bits} {budget.limits.arithmetic_bits} field reference

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
def admission : {{ accepted : Bool // checked.isSome = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedDonorRates :
    if admission.val then ∃ certificate, checked = some certificate else checked = none :=
  decideOption admission
#print axioms checkedDonorRates
#eval IO.println (if admission.val then "{_MARKER}MATCHED" else "{_MARKER}REFUSED")
end WaterCarbonDonorRateInput
"""


def replay_donor_rates(selected, installation, stage, *, budget):
    """Stage the measured geometry, field and reference and audit the Lean result."""
    stage = Path(stage)
    staged = replay_files(selected)
    require(sum(map(len, staged.values())) <= budget.limits.bytes, _CODE + "_BYTES")
    for name, raw in staged.items():
        # Canonicality of the verifier-owned projections and UTF-8 validity
        # of the original field are checked before the compiler sees them.
        parsed = decode(raw, budget.limits)
        if name != FIELD_FILE:
            require(raw == canonical(parsed, budget.limits), _CODE + "_CANONICAL", name)
        budget.tick(len(raw))
        with (stage / name).open("xb") as stream:
            stream.write(raw)
    directory = Path(__file__).parent
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, (TIME_INDEXED_DECLARATION, DECLARATION),
        render(selected, budget), stage / "Proof.lean", budget,
        helpers=tuple(directory / f"{name}.py" for name in (
            "water_carbon_donor_native", "water_carbon_nominal_inputs", "water_carbon_slab_native",
            "water_carbon_support_native", "water_carbon_shared_support", "water_carbon_signed_feedback",
            "water_carbon_signed_inputs", "spacetime_overlay",
        )),
    )
    lines = receipt["input_diagnostics"].splitlines()
    require([line for line in lines if line.startswith(_MARKER)] == [_MARKER + "MATCHED"], _CODE)
    return {**receipt, "scope": "signed_nominal_donor_rates", "declaration": DECLARATION,
            "donor_field_sha256": raw_digest(selected.field), "reference_sha256": raw_digest(selected.reference),
            "slab_witness_sha256": raw_digest(selected.slabs.original)}
