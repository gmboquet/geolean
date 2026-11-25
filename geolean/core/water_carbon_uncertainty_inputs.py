"""Project registered signed donor mean-error modes over the nominal support."""

from dataclasses import dataclass
from functools import partial

from .codec import canonical, decode, raw_digest
from .errors import require
from .water_carbon_nominal_inputs import (
    NominalReplayInputs, _periods, _slab_volumes, _sum_exact, select_nominal_replay_inputs,
)
from .water_carbon_shared_support import _qtext, _rational
from .water_carbon_signed_inputs import LIMITS, _fields, _object, _pin


FORMAT = "geolean-water-carbon-shared-mean-error-inputs/1"
_CODE = "WATER_CARBON_MEAN_ERROR_INPUTS"
_FUNCTIONAL = ("coefficients", "maximum_absolute_error", "source_mean_errors")
_KINDS = {"numerical", "coupling", "observation", "structural", "surrogate", "inference"}


@dataclass(frozen=True)
class MeanErrorReplayInputs:
    nominal: NominalReplayInputs
    basis_originals: dict[str, bytes]
    projection: bytes


def _index(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _basis_originals(inputs, basis, budget):
    code = _CODE + "_BASIS_ORIGINAL"
    publication = inputs.publication
    approval = decode(inputs.read_original(publication["approval_sha256"], LIMITS.bytes), LIMITS)
    approved = set(approval["originals"]) - set(approval["released_field_sha256s"])
    pins = sorted({_pin(pin, code) for pin in basis.values()})
    require(set(pins) <= approved, code)
    return {pin: inputs.read_original(pin, budget.limits.bytes) for pin in pins}


def _mode_projection(amplitudes, witness, geometry, checkpoints, durations, budget):
    mapped_totals = dict.fromkeys(durations, 0)
    donor_prefix = 0
    cuts = {row["slab_prefix_count"]: row for row in checkpoints}
    slabs, prefixes = [], []
    for count, (slab, densities, donor_volumes, mapped) in enumerate(
        _slab_volumes(witness, geometry, amplitudes, budget), start=1,
    ):
        donor_prefix = budget.fraction(donor_prefix + _sum_exact(donor_volumes.values(), budget))
        for receiver, volume in mapped.items():
            mapped_totals[receiver] = budget.fraction(mapped_totals[receiver] + volume)
        slabs.append({
            "slab_sha256": slab["sha256"], "time_interval": slab["time_interval"],
            "donor_density_amplitudes_m_s": {cell: _qtext(value) for cell, value in densities.items()},
            "donor_volume_coefficients_m3": {cell: _qtext(value) for cell, value in donor_volumes.items()},
            "mapped_volume_coefficients_m3": {cell: _qtext(value) for cell, value in mapped.items()},
        })
        if count in cuts:
            closed = {cell: mapped_totals[cell] for cell in cuts[count]["closed_receivers"]}
            mapped_prefix = _sum_exact(closed.values(), budget)
            require(mapped_prefix == donor_prefix, _CODE + "_PREFIX_COVERAGE")
            prefixes.append((closed, donor_prefix, mapped_prefix))
    require(len(prefixes) == len(checkpoints), _CODE + "_PREFIX_COVERAGE")
    return slabs, prefixes, {
        cell: _qtext(budget.fraction(value / durations[cell])) for cell, value in mapped_totals.items()
    }


def select_mean_error_inputs(inputs, *, budget):
    """Bind source mean-error modes to measured originals and whole-cell cuts."""
    nominal = select_nominal_replay_inputs(inputs, budget=budget)
    originals = nominal.originals
    remap = decode(originals["remap"], budget.limits)
    receiver = decode(originals["stock_registration"], budget.limits)
    registered = _fields(remap["linear_functional"], _FUNCTIONAL, _CODE)
    require(registered == receiver["linear_functional"], _CODE + "_REGISTRATION")
    modes = _object(registered["source_mean_errors"], _CODE)
    basis = _fields(receiver["source_mean_error_basis"], modes, _CODE + "_BASIS_ROSTER")
    basis_originals = _basis_originals(inputs, basis, budget)
    basis_indices = {pin: _index(raw) for pin, raw in basis_originals.items()}

    geometry = decode(nominal.slabs.support.geometry, budget.limits)
    witness = decode(nominal.slabs.original, budget.limits)
    checkpoints = decode(nominal.projection, budget.limits)["checkpoints"]
    donors = geometry["source_support"]
    quantity = partial(_rational, budget=budget)
    periods = _periods(geometry["destination_support"], quantity)
    durations = {cell: budget.fraction(stop - start) for cell, (start, stop) in periods.items()}
    rows = [{key: row[key] for key in ("end_time_seconds", "water_functional", "slab_prefix_count", "closed_receivers")}
            for row in checkpoints]
    radii = [0] * len(rows)
    for row in rows:
        row["by_mode"] = {}
    projections = {}
    for name, registered_mode in modes.items():
        budget.tick()
        mode = _fields(registered_mode, ("kind", "amplitudes"), _CODE + "_MODE")
        amplitudes = _object(mode["amplitudes"], _CODE + "_MODE")
        require(name and type(mode["kind"]) is str and mode["kind"] in _KINDS
                and amplitudes and amplitudes.keys() <= donors.keys(), _CODE + "_MODE", name)
        donor_coefficients = {cell: quantity(amplitudes.get(cell, "0/1")) for cell in donors}
        slabs, prefixes, receiver_means = _mode_projection(
            donor_coefficients, witness, geometry, checkpoints, durations, budget,
        )
        projections[name] = {
            "kind": mode["kind"], "basis_original": basis_indices[basis[name]],
            "donor_mean_amplitudes_m3_s": {cell: _qtext(value) for cell, value in donor_coefficients.items()},
            "mapped_receiver_mean_coefficients_m3_s": receiver_means, "slabs": slabs,
        }
        for index, (row, (closed, donor, mapped)) in enumerate(zip(rows, prefixes, strict=True)):
            row["by_mode"][name] = {
                "mapped_volume_coefficients_by_receiver_m3": {cell: _qtext(value) for cell, value in closed.items()},
                "donor_prefix_coefficient_m3": _qtext(donor), "mapped_prefix_coefficient_m3": _qtext(mapped),
                "candidate_prefix_coefficient_m3": "0/1",
                "candidate_minus_mapped_coefficient_m3": _qtext(-mapped),
            }
            # Take absolute values only after combining the signed contributions of this mode.
            radii[index] = budget.fraction(radii[index] + abs(mapped))
    for row, radius in zip(rows, radii, strict=True):
        row["source_mean_error_radius_m3"] = _qtext(radius)

    projection = canonical({
        "format": FORMAT, "source_mean_error_model": "shared-signed-unit-box-per-channel/v1",
        "publication_sha256": nominal.slabs.publication, "link_graph_sha256": nominal.slabs.link_graph,
        "support_context_sha256": nominal.slabs.context_sha256,
        "slab_witness_sha256": raw_digest(nominal.slabs.original),
        "native_nominal_projection_sha256": raw_digest(nominal.native_projection),
        "originals": {name: _index(originals[name]) for name in (
            "link", "remap", "donor_field", "stock_candidate", "stock_registration", "configuration", "stock_output",
        )},
        "modes": projections, "checkpoints": rows, "horizon": rows[-1],
    }, budget.limits)
    return MeanErrorReplayInputs(nominal, basis_originals, projection)
