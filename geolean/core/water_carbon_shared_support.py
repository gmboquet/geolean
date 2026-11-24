"""Recover Water–Carbon support from an admitted v3 original publication."""

from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
import re

from . import spacetime_overlay
from .codec import canonical, decode, raw_digest
from .errors import require
from .water_carbon_signed_inputs import LIMITS, _fields, _object, _pin


_CODE = "WATER_CARBON_SHARED_SUPPORT"
_UNSUPPORTED = "UNSUPPORTED_WATER_CARBON_SUPPORT_GEOMETRY"
_LINK = "scicert-pilot-link-transfer-request/1"
_REQUEST = "scicert-unstructured-transfer-request/2"
_RECEIVER = "scicert-water-carbon-receiver-input/2"
_DOMAIN = "scicert-planar-spacetime-domain/1"
_GRID = "scicert-planar-spacetime-mesh/1"
_FIELD = "scicert-spacetime-cell-field/1"
_CANDIDATE = "scicert-spacetime-cell-candidate/1"
_BASIS = "scicert-water-carbon-donor-spatial-basis/1"
_PROFILE = "spacetime-tetrahedral-overlay-originals/v1"
_PROJECTION = "scicert-native-spacetime-overlay-projection/1"
_CLAIM = "scicert-native-spacetime-overlay-claim/1"
_NODE = "spacetime-remap-geometry"
_NATIVE_MAX_BYTES = 128_000
_MESH_ROLES = ("domain", "source_grid", "destination_grid")
_TRANSFER_ROLES = (*_MESH_ROLES, "field", "candidate")
_COORDINATES = ("axes", "frame", "time_datum", "space_unit", "time_unit")
_READING = ("quantity", "representation", "unit", "window")
_ALTERNATIVES = ("alternative_source_fields", "alternative_surrogate_witnesses", "weighted_functionals")
_PROOF_PINS = ("source_sha256", "claim_sha256", "proof_source_sha256", "proof_object_sha256")
_RATIONAL = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")


@dataclass(frozen=True)
class SharedSupport:
    """Selected Lean SourceIndex values and their checked host projections."""

    indices: dict
    geometry: bytes
    clock: dict
    time_slabs: bytes | None = None


def _qtext(value):
    try:
        return f"{value.numerator}/{value.denominator}"
    except ValueError:
        return f"{Decimal(value.numerator):f}/{Decimal(value.denominator):f}"


def _rational(text, budget, *, max_bits=None):
    budget.tick()
    bits = budget.limits.input_integer_bits if max_bits is None else max_bits
    digits = bits * 30103 // 100000 + 2
    code = _CODE + "_RATIONAL"
    require(type(text) is str and len(text) <= 2 * digits + 2 and _RATIONAL.fullmatch(text), code)
    numerator, denominator = text.split("/")
    require(len(numerator.lstrip("-")) <= digits and len(denominator) <= digits, code)
    try:
        n, d = int(numerator), int(denominator)
    except ValueError:
        n, d = int(Decimal(numerator)), int(Decimal(denominator))
    require(max(n.bit_length(), d.bit_length()) <= bits, code)
    value = Fraction(n, d)
    require(value.denominator == d, code)
    return value


def _context_matches(first, second, fields, budget):
    return all(canonical(first[name], budget.limits) == canonical(second[name], budget.limits)
               for name in fields)


def _check_coordinates(meshes, receiver, basis, window):
    for role, mesh in meshes.items():
        domain = role == "domain"
        require(mesh.get("format") == (_DOMAIN if domain else _GRID), _UNSUPPORTED)
        _fields(mesh, ("format", *_COORDINATES, "vertices", "elements" if domain else "cells"),
                _CODE + "_MESH")
    original = meshes["source_grid"]
    require(type(original["axes"]) is list and len(original["axes"]) == 2
            and all(type(axis) is str and axis.strip() for axis in original["axes"])
            and original["axes"][0] != original["axes"][1]
            and original["space_unit"] == "m" and original["time_unit"] == "s", _CODE + "_COORDINATES")
    for key, donor_key in (("frame", "source_frame_sha256"), ("time_datum", "source_time_datum_sha256")):
        pin = _pin(original[key], _CODE + "_CLOCK")
        require(all(mesh[key] == pin for mesh in meshes.values())
                and receiver[key] == basis[donor_key] == pin, _CODE + "_CLOCK", key)
    require(all(mesh[key] == original[key] for mesh in meshes.values()
                for key in ("axes", "space_unit", "time_unit")), _CODE + "_COORDINATES")
    scope = _fields(basis["scope"], ("frame", "vertical_datum", "time_epoch", "window_s"),
                    _CODE + "_CLOCK")
    require(scope["window_s"] == window and
            all(type(scope[key]) is str and scope[key].strip()
                for key in ("frame", "vertical_datum", "time_epoch")), _CODE + "_CLOCK")
    return {**{key: original[key] for key in _COORDINATES}, "window": window,
            "time_epoch": scope["time_epoch"]}


@dataclass
class _Partition:
    elements: list
    volume: dict
    period: dict
    times: set


def _partition(mesh, window, *, domain, budget):
    require(type(mesh["vertices"]) is list and len(mesh["vertices"]) >= 4, _CODE + "_VERTICES")
    vertices = []
    for row in mesh["vertices"]:
        require(type(row) is list and len(row) == 3, _CODE + "_VERTICES")
        vertex = tuple(_rational(value, budget) for value in row)
        require(window[0] <= vertex[2] <= window[1], _CODE + "_CLOCK")
        vertices.append(vertex)
    cells = [{"cell": "domain", "elements": mesh["elements"]}] if domain else mesh["cells"]
    require(type(cells) is list and cells, _CODE + "_CELLS")
    elements, volumes, periods, used = [], {}, {}, set()
    for row in cells:
        _fields(row, ("cell", "elements"), _CODE + "_CELLS")
        name = row["cell"]
        require(type(name) is str and name.strip() and name not in volumes
                and type(row["elements"]) is list and row["elements"], _CODE + "_CELLS")
        intervals = []
        volume = Fraction(0)
        for indices in row["elements"]:
            require(type(indices) is list and len(indices) == 4 and
                    all(type(i) is int and 0 <= i < len(vertices) for i in indices), _CODE + "_VERTICES")
            used.update(indices)
            element = spacetime_overlay.Element.from_vertices(name, [vertices[i] for i in indices], budget)
            elements.append(element)
            volume = budget.fraction(volume + element.volume)
            intervals.append((element.lower[2], element.upper[2]))
        intervals.sort()
        first, last = intervals[0]
        for start, end in intervals[1:]:
            budget.tick()
            require(start <= last, _CODE + "_CELL_TIME")
            last = max(last, end)
        volumes[name], periods[name] = volume, (first, last)
    require(len(used) == len(vertices), _CODE + "_VERTICES")
    if domain:
        require(periods["domain"] == window, _CODE + "_CLOCK")
    spacetime_overlay.disjoint(elements, budget)
    return _Partition(elements, volumes, periods, {vertex[2] for vertex in vertices})


def _cell_rows(rows, names, *, reconstruction, budget):
    code = _CODE + "_CELL_ROWS"
    require(type(rows) is list and len(rows) == len(names), code)
    fields = ("cell", "value", "density_deviation") if reconstruction else ("cell", "value")
    seen = set()
    for row in rows:
        _fields(row, fields, code)
        cell = row["cell"]
        require(type(cell) is str and cell in names and cell not in seen, code)
        seen.add(cell)
        _rational(row["value"], budget)
        if reconstruction:
            deviation = _rational(row["density_deviation"], budget)
            require(deviation >= 0 and (reconstruction == "cell-mean-with-pointwise-density-deviation"
                                       or deviation == 0), code)


def _cell_support(partition, budget):
    support = {}
    for name, amount in partition.volume.items():
        budget.tick()
        support[name] = {"area_time": _qtext(amount),
                         "time_interval": [_qtext(t) for t in partition.period[name]]}
    return support


def _geometry(request_pin, partitions, budget):
    domain, donors, receivers = partitions
    # Checking each independent partition against the declared region excludes
    # a gap shared by the two transfer grids.
    spacetime_overlay.overlay(domain.elements, donors.elements, budget)
    overlaps = spacetime_overlay.overlay(donors.elements, receivers.elements, budget)
    rows = []
    for (source, destination), amount in sorted(overlaps.items()):
        rows.append({"source": source, "destination": destination, "area_time": _qtext(amount),
                     "source_fraction": _qtext(budget.fraction(amount / donors.volume[source])),
                     "destination_fraction": _qtext(budget.fraction(amount / receivers.volume[destination]))})
    projection = {"format": _PROJECTION, "request_digest": request_pin,
                  "domain_area_time": _qtext(domain.volume["domain"]),
                  "source_support": _cell_support(donors, budget),
                  "destination_support": _cell_support(receivers, budget), "overlap_weights": rows}
    return projection, overlaps


def _add_area_time(totals, areas, budget):
    for key, amount in areas:
        totals[key] = budget.fraction(totals.get(key, 0) + amount)


def _slab_margins(overlaps, budget):
    source, destination = {}, {}
    for (donor, receiver), amount in overlaps.items():
        source[donor] = budget.fraction(source.get(donor, 0) + amount)
        destination[receiver] = budget.fraction(destination.get(receiver, 0) + amount)
    return source, destination


def _slab_areas(donors, receivers, overlaps, width, budget):
    source = {name: _qtext(budget.fraction(amount / width)) for name, amount in donors.items()}
    destination = {name: _qtext(budget.fraction(amount / width)) for name, amount in receivers.items()}
    edges = [{"donor": donor, "receiver": receiver, "area": _qtext(budget.fraction(amount / width))}
             for (donor, receiver), amount in sorted(overlaps.items())]
    return {"donor_areas": source, "receiver_areas": destination, "overlap_areas": edges}


def _time_slab_geometry(partitions, full_overlap, knots, context, budget):
    code = _CODE + "_SLAB"
    domain, donors, receivers = partitions
    volumes = [spacetime_overlay.measure_by_slab(partition.elements, knots, budget) for partition in partitions]
    overlaps = spacetime_overlay.overlap_by_slab(donors.elements, receivers.elements, knots, budget)
    context_pin = raw_digest(canonical(context, budget.limits))
    totals = ({}, {}, {}, {})
    slabs = []
    reference_areas = None
    reason = None
    for index, (start, end, region, source, destination, edges) in enumerate(
        zip(knots[:-1], knots[1:], *volumes, overlaps, strict=True)
    ):
        width = budget.fraction(end - start)
        require(width > 0 and region.get("domain", 0) > 0, code + "_COVERAGE")
        source_margin, destination_margin = _slab_margins(edges, budget)
        # Full-window admission checked common domain coverage. Here each
        # clipped pair must also cover the original cells on its own time slab.
        require(source == source_margin and destination == destination_margin
                and source_margin and destination_margin
                and sum(source.values()) == region["domain"] == sum(destination.values()), code + "_COVERAGE")
        for total, amounts in zip(totals, (region, source, destination, edges), strict=True):
            _add_area_time(total, amounts.items(), budget)

        row = {
            "support_context_sha256": context_pin,
            "index": index, "time_interval": [_qtext(start), _qtext(end)], "width": _qtext(width),
            "domain_area_time": _qtext(region["domain"]),
            "donor_area_time": {name: _qtext(amount) for name, amount in source.items()},
            "receiver_area_time": {name: _qtext(amount) for name, amount in destination.items()},
            "overlap_area_time": [{"donor": donor, "receiver": receiver, "area_time": _qtext(amount)}
                                  for (donor, receiver), amount in sorted(edges.items())],
        }
        row_pin = raw_digest(canonical(row, budget.limits))
        slabs.append({"sha256": row_pin, **row})
        if source.keys() != donors.volume.keys() or destination.keys() != receivers.volume.keys():
            reason = "CELL_ROSTER_VARIES_BY_SLAB"
        if reason is None:
            areas = _slab_areas(source, destination, edges, width, budget)
            if reference_areas is None:
                reference_areas = areas
            elif areas != reference_areas:
                reason = "NORMALIZED_AREAS_VARY_BY_SLAB"

    require(totals == (domain.volume, donors.volume, receivers.volume, full_overlap), code + "_FULL_WINDOW")
    fixed = ({"status": "UNAVAILABLE", "reason": reason} if reason else
             {"status": "AVAILABLE", **reference_areas})
    return canonical({"format": "geolean-water-carbon-time-slab-geometry/1", "context": context,
                      "context_sha256": context_pin, "slabs": slabs, "fixed_weight_factorization": fixed},
                     budget.limits)


def _check_receiver_support(receiver, geometry, budget):
    code = _CODE + "_RECEIVER_SUPPORT"
    supports = geometry["destination_support"]
    target = receiver["target"]
    require(type(target) is str and target in supports and receiver["target_support"] == supports[target], code)
    functional = _object(receiver["linear_functional"], code)
    coefficients = _object(functional.get("coefficients"), code)
    selected = {key for key, value in coefficients.items() if _rational(value, budget) != 0}
    require(selected <= supports.keys() and receiver["functional_target_supports"] ==
            {key: supports[key] for key in selected}, code)


def select_shared_support(inputs, *, budget, include_time_slabs=False):
    """Select one original tetrahedral overlap and measure its seven Lean indices.

    The projection is checked against the archived native geometry claim. Moving
    Cartesian, legacy and foreign-frame geometries have no supported conversion.
    Optionally, clip the original tetrahedra at their selected clock knots.
    A fixed area factorization describes integrated slab weights at those
    knots. Instantaneous geometry and prefix conservation are separate claims.
    """
    code = _CODE + "_LINEAGE"
    publication = inputs.publication
    scope = publication["scope"]

    def document(pin, size=LIMITS.bytes):
        measured = inputs.read_original(pin, min(size, budget.limits.bytes))
        return _object(decode(measured, budget.limits), code), measured

    selection, _ = document(publication["selection_sha256"])
    approval, _ = document(publication["approval_sha256"])
    replay, _ = document(publication["published_receipt_sha256"])
    finite = set(selection["w52"]["original_sha256s"])
    approved = set(approval["originals"]) - set(approval["released_field_sha256s"])
    roots = scope["input_roots"]
    donor = roots["donor_export"]
    link_pin = roots["w52"]["transfer_request_sha256"]
    receiver_pin = _pin(roots["receiver"].get("receiver_input_sha256"), code)
    basis_pin = _pin(donor.get("spatial_basis_sha256"), code)
    require({link_pin, receiver_pin} <= finite & approved and basis_pin in approved, code)

    link, link_raw = document(link_pin)
    remap_pin = _pin(link.get("transfer_request"), code)
    require(link == {"format": _LINK, "link_id": "L-WATER-CARBON", "source_case": "FLOODING",
                     "destination_case": "CARBON", "transfer_request": remap_pin, "receiver_input": receiver_pin},
            code)
    require(remap_pin in finite & approved, code)
    remap, _ = document(remap_pin, _NATIVE_MAX_BYTES)
    receiver, receiver_raw = document(receiver_pin)
    require(remap.get("format") == _REQUEST and receiver.get("format") == _RECEIVER, _UNSUPPORTED)
    optional = (*_ALTERNATIVES, "surrogate_witness")
    _fields(remap, ("format", *_TRANSFER_ROLES, *_READING, "target", "maximum_absolute_error",
                    "linear_functional", *(name for name in optional if name in remap)), code)
    _fields(receiver, ("format", "candidate", "destination_grid", "target_support", *_READING, "frame",
                       "time_datum", "target", "linear_functional", "functional_target_supports",
                       "alternative_source_fields", "source_mean_error_basis",
                       *(name for name in optional if name != "alternative_source_fields" and name in receiver)),
            code)

    pins = {name: _pin(remap[name], code) for name in _TRANSFER_ROLES}
    require(set(pins.values()) <= finite & approved and donor.get("source_grid_sha256") == pins["source_grid"]
            and donor.get("source_field_sha256") == pins["field"], code)
    require(receiver["destination_grid"] == pins["destination_grid"]
            and receiver["candidate"] == pins["candidate"], _CODE + "_RECEIVER_GRID")
    receiver_replay = _object(replay.get("receiver"), code)
    donor_replay = _object(replay.get("donor_export"), code)
    require(receiver_replay.get("receiver_input_sha256") == receiver_pin
            and donor_replay.get("transfer_request_sha256") == link_pin
            and all(donor_replay.get(name) == donor.get(name)
                    for name in ("source_grid_sha256", "source_field_sha256", "spatial_basis_sha256")), code)
    require(_context_matches(remap, receiver, (*_READING, "target", "linear_functional"), budget)
            and all(canonical(remap.get(name, {}), budget.limits) ==
                    canonical(receiver.get(name, {}), budget.limits) for name in _ALTERNATIVES)
            and ("surrogate_witness" in remap) == ("surrogate_witness" in receiver)
            and canonical(remap.get("surrogate_witness"), budget.limits) ==
            canonical(receiver.get("surrogate_witness"), budget.limits), _CODE + "_RECEIVER_CONTEXT")
    require(remap["quantity"] == "lateral-water-discharge"
            and remap["representation"] == "time-mean-extensive-amount"
            and canonical(remap["unit"]) == canonical([3, 0, -1, 0, 0, 0, 0]), _CODE + "_UNITS")
    window = remap["window"]
    require(type(window) is list and len(window) == 2, _CODE + "_CLOCK")
    period = tuple(_rational(time, budget) for time in window)
    require(period[0] < period[1] and _rational(remap["maximum_absolute_error"], budget) >= 0, _CODE + "_CLOCK")

    node_roots = _object(scope["derived_roots"].get("proof_nodes"), _CODE + "_OVERLAP")
    projection = _fields(node_roots.get(_NODE), _PROOF_PINS, _CODE + "_OVERLAP")
    replay_nodes = _object(replay.get("proof_nodes"), _CODE + "_OVERLAP")
    require(replay_nodes.get(_NODE) == {"profile": _PROFILE, **projection}
            and projection["source_sha256"] == remap_pin, _CODE + "_OVERLAP")
    for pin in projection.values():
        _pin(pin, _CODE + "_OVERLAP")

    basis, basis_raw = document(basis_pin)
    _fields(basis, ("format", "hydraulic_mesh_sha256", "source_grid_sha256", "scope", "source_frame_sha256",
                    "source_time_datum_sha256", "orientation", "outward_boundary_faces"), code)
    require(basis["format"] == _BASIS and basis["source_grid_sha256"] == pins["source_grid"]
            and basis["orientation"] == "OUTWARD_FROM_FLOODING_INTO_CARBON", code)
    require(all(donor_replay.get(name) == basis[name] for name in
                ("scope", "source_frame_sha256", "source_time_datum_sha256")), _CODE + "_CLOCK")
    mesh_files = {role: document(pins[role], _NATIVE_MAX_BYTES) for role in _MESH_ROLES}
    meshes = {role: pair[0] for role, pair in mesh_files.items()}
    clock = _check_coordinates(meshes, receiver, basis, window)

    field, field_raw = document(pins["field"])
    candidate, _ = document(pins["candidate"])
    _fields(field, ("format", "source_grid", "density_unit", "reconstruction", "rows", *_READING), code)
    _fields(candidate, ("format", "destination_grid", "source_field", "rows", *_READING), code)
    require(field["format"] == _FIELD and field["source_grid"] == pins["source_grid"]
            and candidate["format"] == _CANDIDATE and candidate["destination_grid"] == pins["destination_grid"]
            and candidate["source_field"] == pins["field"] and _context_matches(remap, field, _READING, budget)
            and _context_matches(remap, candidate, _READING, budget), _CODE + "_FIELD_CONTEXT")
    require(canonical(field["density_unit"]) == canonical([1, 0, -1, 0, 0, 0, 0]), _CODE + "_UNITS")
    reconstruction = field["reconstruction"]
    require(reconstruction in ("constant-density-on-each-cell-support", "cell-mean-with-pointwise-density-deviation"),
            _CODE + "_FIELD_CONTEXT")

    partitions = tuple(_partition(meshes[role], period, domain=role == "domain", budget=budget)
                       for role in _MESH_ROLES)
    _cell_rows(field["rows"], partitions[1].volume, reconstruction=reconstruction, budget=budget)
    _cell_rows(candidate["rows"], partitions[2].volume, reconstruction=None, budget=budget)
    geometry, overlaps = _geometry(remap_pin, partitions, budget)
    _check_receiver_support(receiver, geometry, budget)
    geometry_raw = canonical(geometry, budget.limits)
    require(len(geometry_raw) <= _NATIVE_MAX_BYTES, "BYTE_LIMIT", _CODE + "_OVERLAP")
    claim = {"format": _CLAIM, "originals": {"request": remap_pin, "geometry": raw_digest(geometry_raw),
                                           **{name: pins[name] for name in _MESH_ROLES}}}
    require(projection["claim_sha256"] == raw_digest(canonical(claim, budget.limits)), _CODE + "_OVERLAP")

    knots = sorted(set().union(*(partition.times for partition in partitions)))
    clock["vertex_times"] = [_qtext(t) for t in knots]
    originals = {"transferRequest": link_raw, "donorField": field_raw, "donorMesh": mesh_files["source_grid"][1],
                 "receiverMesh": mesh_files["destination_grid"][1], "overlapAreas": geometry_raw,
                 "commonClock": basis_raw, "receiverDeclaration": receiver_raw}
    indices = {name: {"digest": raw_digest(raw), "bytes": len(raw)} for name, raw in originals.items()}
    time_slabs = None
    if include_time_slabs:
        signed_roots = inputs.request["inputs"]
        context = {"publication_sha256": signed_roots["publication"], "link_graph_sha256": signed_roots["link_graph"],
                   "support": indices, "clock": clock}
        time_slabs = _time_slab_geometry(partitions, overlaps, knots, context, budget)
    return SharedSupport(indices, geometry_raw, clock, time_slabs)
