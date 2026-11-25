"""Select signed nominal Water–Carbon rates and stock checkpoint comparisons."""

from dataclasses import dataclass
from functools import partial

from .codec import canonical, decode, raw_digest
from .errors import require
from .water_carbon_shared_support import _qtext, _rational
from .water_carbon_signed_feedback import MAX_ORIGINAL_BYTES, _receiver_roles
from .water_carbon_signed_inputs import LIMITS, _fields, _object, _pin
from .water_carbon_slab_native import SelectedSlabGeometry, select_slab_geometry


_CODE = "WATER_CARBON_NOMINAL_INPUTS"
_CONFIGURATION = "scicert-water-carbon-stock-configuration/3"
_OUTPUT = "scicert-water-carbon-stock-output/3"
_NATIVE = "scicert-native-water-carbon-lateral-volume/1"
_STOCK_NODE = "water-carbon-stock-balance"
_STOCK_PROFILE = "water-carbon-stock-balance-originals/v1"
_TIME_UNIT = [0, 0, 1, 0, 0, 0, 0]


@dataclass(frozen=True)
class NominalReplayInputs:
    """Measured originals and independently reconstructed host inputs for Lean."""

    slabs: SelectedSlabGeometry
    originals: dict[str, bytes]
    native_projection: bytes
    projection: bytes


def _sum_exact(values, budget):
    amount = 0
    for value in values:
        amount = budget.fraction(amount + value)
    return amount


def _periods(support, quantity):
    return {cell: tuple(map(quantity, value["time_interval"])) for cell, value in support.items()}


def _registered_stock(registration, configuration, output, geometry, budget):
    code = _CODE + "_STOCK"
    require(configuration.get("format") == _CONFIGURATION and output.get("format") == _OUTPUT, code)
    require(all(registration[key] == configuration.get(key) for key in ("window", "time_datum")), code)
    cells = configuration.get("receiving_cells")
    support = geometry["destination_support"]
    require(type(cells) is list and cells and all(type(cell) is str for cell in cells)
            and len(set(cells)) == len(cells) and set(cells) == support.keys()
            and registration["functional_target_supports"] == support, code)
    quantity = partial(_rational, budget=budget)
    start, finish = map(quantity, configuration["window"])
    periods = _periods(support, quantity)
    durations = {cell: budget.fraction(right - left) for cell, (left, right) in periods.items()}
    width = budget.fraction(finish - start)
    expected = {cell: _qtext(budget.fraction(duration / width)) for cell, duration in durations.items()}
    primary = _object(registration["linear_functional"], code)
    require(primary.get("coefficients") == expected, _CODE + "_HORIZON_WEIGHT")
    return periods, durations


def _slab_volumes(witness, geometry, inputs, budget):
    quantity = partial(_rational, budget=budget, max_bits=budget.limits.arithmetic_bits)
    source = geometry["source_support"]
    periods = _periods(source, quantity)
    # An extensive source value is its signed mean discharge over its active
    # interval. Divide its integrated volume by area-time to get the density.
    densities = {
        donor: budget.fraction(rate * (periods[donor][1] - periods[donor][0]) /
                               quantity(source[donor]["area_time"]))
        for donor, rate in inputs.items()
    }
    for row in witness["slabs"]:
        budget.tick()
        donors = row["donor_area_time"]
        receivers = row["receiver_area_time"]
        donor_volumes = {donor: budget.fraction(densities[donor] * quantity(area_time))
                         for donor, area_time in donors.items()}
        volumes = dict.fromkeys(receivers, 0)
        for edge in row["overlap_area_time"]:
            receiver, donor, area_time = edge["receiver"], edge["donor"], quantity(edge["area_time"])
            volumes[receiver] = budget.fraction(volumes[receiver] + densities[donor] * area_time)
        require(_sum_exact(donor_volumes.values(), budget) == _sum_exact(volumes.values(), budget),
                _CODE + "_SLAB_CONSERVATION")
        yield row, {donor: densities[donor] for donor in donors}, donor_volumes, volumes


def _slab_rates(witness, geometry, inputs, output_rates, budget):
    mapped = dict.fromkeys(output_rates, 0)
    slices = []
    for row, densities, donor_volumes, volumes in _slab_volumes(witness, geometry, inputs, budget):
        for receiver, volume in volumes.items():
            mapped[receiver] = budget.fraction(mapped[receiver] + volume)
        slices.append({
            "slab_sha256": row["sha256"], "time_interval": row["time_interval"],
            "donor_density_m_s": {donor: _qtext(amount) for donor, amount in densities.items()},
            "donor_nominal_volume_m3": {donor: _qtext(amount) for donor, amount in donor_volumes.items()},
            "receiver_cell_mean_discharge_m3_s": {cell: _qtext(output_rates[cell]) for cell in volumes},
            "mapped_volume_by_receiver_m3": {cell: _qtext(amount) for cell, amount in volumes.items()},
        })
    return slices, mapped


def _balance(cells, candidate, mapped, budget):
    original = _sum_exact((candidate[cell] for cell in cells), budget)
    reconstructed = _sum_exact((mapped[cell] for cell in cells), budget)
    return {"candidate_volume_m3": _qtext(original), "mapped_nominal_volume_m3": _qtext(reconstructed),
            "candidate_minus_mapped_m3": _qtext(budget.fraction(original - reconstructed))}


def _select_checkpoints(registration, configuration, output, knots, periods, durations, candidate, mapped, budget):
    code = _CODE + "_CHECKPOINT"
    schedule, observed = configuration.get("balance_schedule"), output.get("balance_schedule")
    require(type(schedule) is list and type(observed) is list and len(schedule) == len(observed) >= 2, code)
    functions = _object(registration.get("weighted_functionals"), code)
    cut_index = {time: index for index, time in enumerate(knots)}
    previous = 0
    rows, bindings = [], []
    for registered, reported in zip(schedule, observed, strict=True):
        budget.tick()
        _fields(registered, ("end_time_seconds", "water_functional", "carbon_functional", "gross_nonlateral_fluxes"),
                code)
        reported = _object(reported, code)
        stop, name = registered["end_time_seconds"], registered["water_functional"]
        require(type(stop) is str and stop in cut_index and cut_index[stop] > previous
                and reported.get("end_time_seconds") == stop, code + "_CLOCK")
        previous = cut_index[stop]
        end = _rational(stop, budget)
        selected = []
        for cell, (left, right) in periods.items():
            budget.tick()
            # SciCert's scheduled extensive values apply to whole receiving
            # cells. An archived cell mean gives no submitted early subcell rate.
            require(right <= end or end <= left, code + "_SPLIT_CELL", cell)
            if right <= end:
                selected.append(cell)
        expected = dict.fromkeys(periods, "0/1")
        expected.update({cell: _qtext(durations[cell]) for cell in selected})
        require(type(name) is str and name in functions, code + "_FUNCTIONAL")
        functional = _object(functions[name], code + "_FUNCTIONAL")
        require(canonical(functional.get("coefficient_unit")) == canonical(_TIME_UNIT)
                and functional.get("coefficients") == expected, code + "_FUNCTIONAL")
        amounts = _balance(selected, candidate, mapped, budget)
        require(reported.get("cumulative_water_volume_m3") == amounts["candidate_volume_m3"], code + "_AMOUNT")
        rows.append({"end_time_seconds": stop, "water_functional": name, **amounts})
        bindings.append({"slab_prefix_count": previous, "closed_receivers": sorted(selected)})
    require(previous == len(knots) - 1, code + "_CLOCK")
    return rows, bindings


def _native_projection(receipt, derived, configuration_pin, expected, budget):
    code = _CODE + "_NATIVE"
    nodes = _object(derived.get("proof_nodes"), code)
    pins = _fields(nodes.get(_STOCK_NODE),
                   ("source_sha256", "claim_sha256", "proof_source_sha256", "proof_object_sha256"), code)
    for pin in pins.values():
        _pin(pin, code)
    observed = _object(receipt.get("proof_nodes"), code)
    require(observed.get(_STOCK_NODE) == {"profile": _STOCK_PROFILE, **pins}
            and pins["source_sha256"] == configuration_pin, code)
    retained = _object(receipt.get("nominal_lateral_water_volumes"), code)
    projected = canonical(_object(retained.get("projection"), code), budget.limits)
    projected_pin = raw_digest(projected)
    require(projected_pin == retained.get("projection_sha256") ==
            derived.get("nominal_lateral_water_volume_projection_sha256"), code + "_PIN")
    conserved = all(row["candidate_minus_mapped_m3"] == "0/1" for row in (expected["horizon"], *expected["checkpoints"]))
    require(projected == canonical(expected, budget.limits)
            and retained.get("all_nominal_amounts_conserved") is conserved, code + "_PROJECTION")
    return projected, conserved


def select_nominal_replay_inputs(inputs, *, budget):
    """Extract the original-backed signed rate and checkpoint scope from one admitted archive."""
    code = _CODE + "_ORIGINAL"
    slabs = select_slab_geometry(inputs, budget=budget)
    manifest = inputs.publication
    scope = manifest["scope"]
    approval = _object(decode(inputs.read_original(manifest["approval_sha256"], LIMITS.bytes), LIMITS), code)
    receipt = _object(decode(inputs.read_original(manifest["published_receipt_sha256"], LIMITS.bytes), LIMITS), code)
    approved = set(approval["originals"]) - set(approval["released_field_sha256s"])

    def read(pin, maximum=MAX_ORIGINAL_BYTES):
        require(_pin(pin, code) in approved, code, pin)
        return inputs.read_original(pin, min(maximum, budget.limits.bytes))

    _, _, _, receiver_pins = _receiver_roles(receipt, scope["input_roots"], read)
    support = slabs.support.indices
    link_pin = support["transferRequest"]["digest"]
    field_pin = support["donorField"]["digest"]
    link = read(link_pin)
    remap_pin = _object(decode(link, budget.limits), code).get("transfer_request")
    raw = {"link": link, "remap": read(remap_pin), "donor_field": read(field_pin),
           **{role: read(pin) for role, pin in receiver_pins.items()}}
    documents = {name: _object(decode(value, budget.limits), code) for name, value in raw.items()}
    remap, field, registration = (documents[name] for name in ("remap", "donor_field", "stock_registration"))
    configuration, output, candidate = (documents[name] for name in ("configuration", "stock_output", "stock_candidate"))
    require(remap.get("candidate") == receiver_pins["stock_candidate"]
            and remap.get("field") == field_pin and receiver_pins["stock_registration"] ==
            support["receiverDeclaration"]["digest"], code)

    geometry = decode(slabs.support.geometry, budget.limits)
    witness = decode(slabs.original, budget.limits)
    require(geometry["request_digest"] == remap_pin, code)
    periods, durations = _registered_stock(registration, configuration, output, geometry, budget)
    donor_rates = {row["cell"]: _rational(row["value"], budget) for row in field["rows"]}
    receiver_rates = {row["cell"]: _rational(row["value"], budget) for row in candidate["rows"]}
    rows, mapped = _slab_rates(witness, geometry, donor_rates, receiver_rates, budget)
    submitted = {cell: budget.fraction(rate * durations[cell]) for cell, rate in receiver_rates.items()}
    horizon = _balance(periods, submitted, mapped, budget)
    require(output.get("lateral_water_volume_m3") == horizon["candidate_volume_m3"], _CODE + "_HORIZON_AMOUNT")
    checkpoints, bindings = _select_checkpoints(
        registration, configuration, output, slabs.support.clock["vertex_times"], periods, durations,
        submitted, mapped, budget,
    )
    expected = {"format": _NATIVE, "horizon": horizon, "checkpoints": checkpoints}
    native, conserved = _native_projection(receipt, scope["derived_roots"], receiver_pins["configuration"],
                                           expected, budget)
    projection = canonical({
        "format": "geolean-water-carbon-nominal-replay-inputs/1",
        "publication_sha256": slabs.publication, "link_graph_sha256": slabs.link_graph,
        "support_context_sha256": slabs.context_sha256, "slab_witness_sha256": raw_digest(slabs.original),
        "originals": {name: {"sha256": raw_digest(value), "bytes": len(value)} for name, value in raw.items()},
        "native_nominal_projection_sha256": raw_digest(native),
        "fixed_weight_status": witness["fixed_weight_factorization"]["status"],
        "donor_cell_mean_discharge_m3_s": {cell: _qtext(value) for cell, value in donor_rates.items()},
        "receiver_cell_mean_discharge_m3_s": {cell: _qtext(value) for cell, value in receiver_rates.items()},
        "candidate_volume_by_receiver_m3": {cell: _qtext(value) for cell, value in submitted.items()},
        "mapped_nominal_volume_by_receiver_m3": {cell: _qtext(value) for cell, value in mapped.items()},
        "slabs": rows, "horizon": horizon,
        "checkpoints": [{**row, **binding} for row, binding in zip(checkpoints, bindings, strict=True)],
        "all_nominal_amounts_conserved": conserved,
    }, budget.limits)
    return NominalReplayInputs(slabs, raw, native, projection)
