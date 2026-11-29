"""Reconstruct the two W42 mortar proof sources from their original inputs."""

from bisect import bisect_left, bisect_right
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from math import isfinite
import re
from xml.etree import ElementTree

from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import require


PUBLICATION = "scicert-w42-native-mortar-publication/1"
SELECTION = "scicert-w42-native-mortar-selection/1"
MANIFEST = "w42-native-mortar.json"
FORMAL_TASK = "GL-W42-SCI01-HANDOFF"
SOURCE_ROLES = ("capture", "domain_mesh", "fault_mesh", "conforming_mesh", "conforming_interface")
PROOF_ROLES = {"pressure": "pressure_proof_source", "facets": "facet_proof_source"}
_ROLES = {*SOURCE_ROLES, "selection", "comparison", *PROOF_ROLES.values()}
_MARKER = b"W42_MORTAR_FACE_V1"
_SIDES = {b"domain_2": 1, b"fault_0": -1}
_Y = Fraction(17, 20)
_SUPPORT = (Fraction(29, 40), Fraction(31, 40))
_CODE = "W42_NATIVE_MORTAR"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_BINARY = re.compile(rb"-?0x[01](?:\.[0-9a-f]{1,13})?p[+-][0-9]{1,4}")
_DECIMAL = re.compile(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE]([+-]?[0-9]{1,3}))?")
_RATIO = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")
PRESSURE_DECLARATIONS = tuple("GeoLean.SciCertSpatialExchangeInput." + name for name in (
    "selection_admitted", "delivered_means_match", "delivered_integral_matches",
    "original_integral_on_receiver", "real_integral_conserved",
))


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _q(value):
    return f"{value.numerator}/{value.denominator}"


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _decimal(value):
    match = _DECIMAL.fullmatch(value) if len(value) <= 128 else None
    require(match is not None and abs(int(match[1] or "0")) <= 324, _CODE + "_DECIMAL")
    return Fraction(value)


def _binary(value):
    require(_BINARY.fullmatch(value) is not None, _CODE + "_BINARY")
    exponent = int(value.rsplit(b"p", 1)[1])
    require(-1022 <= exponent <= 1023, _CODE + "_BINARY")
    result = float.fromhex(value.decode("ascii"))
    require(isfinite(result)
            and (not result or not value.lstrip(b"-").startswith(b"0x0") or exponent == -1022), _CODE + "_BINARY")
    return Fraction.from_float(result)


def _array(piece, xpath, components, convert):
    found = piece.findall(xpath)
    require(len(found) == 1 and found[0].get("format") == "ascii"
            and found[0].get("NumberOfComponents", "1") == str(components), _CODE + "_VTK_ARRAY", xpath)
    return list(map(convert, (found[0].text or "").split()))


def _vtk(raw):
    data = ElementTree.fromstring(raw)
    pieces = data.findall("UnstructuredGrid/Piece")
    require(data.tag == "VTKFile" and data.get("type") == "UnstructuredGrid" and len(pieces) == 1,
            _CODE + "_VTK")
    piece = pieces[0]
    coords = iter(_array(piece, "Points/DataArray", 3, _decimal))
    points = [(x, y) for x, y, z in zip(coords, coords, coords, strict=True) if z == 0]
    require(len(points) == int(piece.attrib["NumberOfPoints"]) and len(set(points)) == len(points),
            _CODE + "_VTK_POINTS")
    connectivity = iter(_array(piece, "Cells/DataArray[@Name='connectivity']", 1, int))
    cells = list(zip(connectivity, connectivity, connectivity, strict=True))
    offsets = _array(piece, "Cells/DataArray[@Name='offsets']", 1, int)
    types = _array(piece, "Cells/DataArray[@Name='types']", 1, int)
    pressures = _array(piece, "CellData/DataArray[@Name='p']", 1, _decimal)
    n = len(cells)
    require(0 < n == int(piece.attrib["NumberOfCells"]) == len(pressures)
            and types == [5] * n and offsets == list(range(3, 3 * n + 1, 3)),
            _CODE + "_VTK_CELLS")
    require(all(len(set(cell)) == 3 and all(0 <= i < len(points) for i in cell) for cell in cells),
            _CODE + "_VTK_CELLS")
    triangles = {tuple(sorted(points[i] for i in cell)): pressure
                 for cell, pressure in zip(cells, pressures, strict=True)}
    require(len(triangles) == n and all(_det(vertices) != 0 for vertices in triangles), _CODE + "_VTK_CELLS")
    return points, triangles


def _det(points):
    (x1, y1), (x2, y2), (x3, y3) = points
    return (x2 - x1) * (y3 - y1) - (y2 - y1) * (x3 - x1)


class _Mesh:
    def __init__(self, raw, tolerance):
        points, self.triangles = _vtk(raw)
        self.tolerance = tolerance
        self.by_x = defaultdict(list)
        for x, y in points:
            self.by_x[x].append(y)
        self.x = sorted(self.by_x)
        self.projection = {}
        self.used = {}
        self.labels = set()
        self.covered = set()

    def vertex(self, point):
        if point not in self.projection:
            x, y = point
            first = bisect_left(self.x, x - self.tolerance)
            end = bisect_right(self.x, x + self.tolerance)
            matches = [(u, v) for u in self.x[first:end] for v in self.by_x[u] if abs(v - y) <= self.tolerance]
            require(len(matches) == 1 and self.used.setdefault(matches[0], point) == point, _CODE + "_CUSTODY")
            self.projection[point] = matches[0]
        return self.projection[point]


def _boundary_cell(mesh, side, number, line, columns):
    code = _CODE + "_FACETS"
    element = int(columns[2])
    require(element >= 0 and element not in mesh.labels and int(columns[3]) == 0, code)
    mesh.labels.add(element)
    vertices = tuple(sorted((_binary(columns[i]), _binary(columns[i + 1])) for i in (4, 6, 8)))
    determinant = _det(vertices)
    mapped = tuple(sorted(mesh.vertex(point) for point in vertices))
    require(determinant != 0 and mapped in mesh.triangles and mapped not in mesh.covered, code)
    mesh.covered.add(mapped)
    facets = {}
    for i in (10, 16, 22):
        index = int(columns[i])
        edge = tuple(sorted(((_binary(columns[i + 1]), _binary(columns[i + 2])),
                             (_binary(columns[i + 3]), _binary(columns[i + 4])))))
        require(edge not in facets and 0 <= index < 3, code)
        facets[edge] = (index, _binary(columns[i + 5]))
    require(set(facets) == set(combinations(vertices, 2)) and len({index for index, _ in facets.values()}) == 3, code)
    interface = [(edge, tuple(sorted(mesh.vertex(point) for point in edge))) for edge in facets
                 if all(mesh.vertex(point)[1] == _Y for point in edge)]
    if not interface:
        return None
    edge, ((lo, _), (hi, _)) = interface[0]
    opposite = next(point for point in vertices if point not in edge)
    if hi <= _SUPPORT[0] or _SUPPORT[1] <= lo or side * (mesh.vertex(opposite)[1] - _Y) <= 0:
        return None
    require(_SUPPORT[0] <= lo < hi <= _SUPPORT[1], code)
    first, second, third = vertices if determinant > 0 else (vertices[0], vertices[2], vertices[1])
    ordered = [facets[tuple(sorted(pair))] for pair in ((second, third), (first, third), (first, second))]
    return {
        "cell": element, "number": number, "line": line, "vertices": (first, second, third),
        "facets": ordered, "local_facet": facets[edge][0], "moment": facets[edge][1],
        "span": (lo, hi), "pressure": mesh.triangles[mapped],
    }


def read_mortar(capture, domain, fault, tolerance, *, budget):
    """Match phase-zero facet records to the two exact planar VTK partitions."""
    require(Fraction() <= tolerance <= Fraction(1, 1_000_000), _CODE + "_TOLERANCE")
    meshes = dict(zip(_SIDES, (_Mesh(domain, tolerance), _Mesh(fault, tolerance)), strict=True))
    interface = {name: [] for name in meshes}
    for number, line in enumerate(capture.splitlines(), 1):
        budget.tick()
        if not line.startswith(_MARKER):
            continue
        columns = line.split(b"\t")
        require(len(columns) == 28 and columns[0] == _MARKER and columns[1], _CODE + "_CAPTURE")
        name = columns[1]
        if name in meshes:
            cell = _boundary_cell(meshes[name], _SIDES[name], number, line, columns)
            if cell is not None:
                interface[name].append(cell)
    for name, rows in interface.items():
        require(meshes[name].covered == meshes[name].triangles.keys() and rows, _CODE + "_CAPTURE_COVERAGE")
        rows.sort(key=lambda row: row["span"])
        require((rows[0]["span"][0], rows[-1]["span"][1]) == _SUPPORT
                and all(a["span"][1] == b["span"][0] for a, b in pairwise(rows)), _CODE + "_PARTITION")
    return interface


def _source_index(raw):
    return f'⟨"{raw_digest(raw)}", {len(raw)}⟩'


def _lean_q(value):
    return f"({value.numerator} : ℚ) / {value.denominator}"


def _pressure_source(report, domain, fault, donors, receivers, means, integral):
    def grid(rows, original):
        spans = ", ".join("⟨" + ", ".join(f"({_lean_q(q)})" for q in row["span"]) + "⟩" for row in rows)
        return f"⟨{_source_index(original)}, [{spans}]⟩"

    def qlist(values):
        return "[" + ", ".join(f"({_lean_q(q)})" for q in values) + "]"

    return f"""import GeoLean.FEM.ConservativeCellTransfer

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace GeoLean.SciCertSpatialExchangeInput

open GeoLean.FEM.ConservativeCellTransfer MeasureTheory
open scoped BigOperators

/-- The selected comparison binds the original mortar capture and conforming reference.
The checked receiver means integrate the original printed donor pressures. -/
def selected : Selection :=
  ⟨{_source_index(report)}, {grid(donors, domain)}, {grid(receivers, fault)}, {_source_index(domain)}, {qlist(row["pressure"] for row in donors)}⟩

def deliveredMeans : List ℚ := {qlist(means)}

theorem selection_admitted : (CheckedTransfer.check selected selected).isSome = true := by
  decide +kernel

def checked : CheckedTransfer selected selected :=
  (CheckedTransfer.check selected selected).get selection_admitted

theorem delivered_means_match : deliveredMeans = List.ofFn checked.remap :=
  (checked.matchesReceiver_exact deliveredMeans).mp (by decide +kernel)

theorem delivered_integral_matches :
    (∑ i : Fin selected.receiver.cells.length,
      selected.weights.destinationVolume i * checked.remap i) = ({_lean_q(integral)}) := by
  decide +kernel

theorem original_integral_on_receiver (receiver : Fin selected.receiver.cells.length) :
    (∫ point in (selected.receiver.cell receiver).domain,
      selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) =
    volume.real (selected.receiver.cell receiver).domain * (checked.remap receiver : ℝ) :=
  checked.receiver_integrates_donor receiver

theorem real_integral_conserved :
    (∫ point, selected.receiver.piecewiseConstant (fun cell => (checked.remap cell : ℝ)) point) =
    (∫ point, selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) :=
  checked.conserves_real_integral

#print axioms selection_admitted
#print axioms delivered_means_match
#print axioms delivered_integral_matches
#print axioms original_integral_on_receiver
#print axioms real_integral_conserved

end GeoLean.SciCertSpatialExchangeInput
""".encode("utf-8")


def _facet_cell_source(name, cell):
    label = f'{name}_{cell["cell"]}'
    vertices = ["⟨" + ", ".join(map(_lean_q, point)) + "⟩" for point in cell["vertices"]]
    indices = ", ".join(str(facet) for facet, _ in cell["facets"])
    moments = ", ".join(_lean_q(moment) for _, moment in cell["facets"])
    original = ",".join(map(str, cell["line"]))
    return f"""def {label}_line : Nat := {cell["number"]}

def {label}_raw : List UInt8 := [{original}]

def {label} : FacetMomentCell :=
  ⟨"{name}", {cell["cell"]}, {", ".join(vertices)}, {indices}, {moments}⟩

theorem {label}_decoded : decode {label}_raw = some {label} := by decide +kernel

theorem {label}_positive_orientation : 0 < {label}.orientedDeterminant := by decide +kernel

theorem {label}_nondegenerate : (rationalEdges {label}.vertices).det ≠ 0 := by
  rw [FacetMomentCell.determinant_vertices]
  exact ne_of_gt {label}_positive_orientation

theorem {label}_integrals : OriginalFacetIntegrals {label}_raw {label} {label}_nondegenerate :=
  checked_native_facet_integrals {label}_decoded {label}_nondegenerate

#print axioms {label}_integrals
"""


def _facet_source(originals, interface):
    source = [
        "import GeoLean.FEM.NativeRT0FacetSource",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 4000000",
        "namespace W42NativeFacetProof",
        "open GeoLean.FEM.NativeRT0FacetSource GeoLean.FEM.SimplexIntegration",
        f'def captureSHA256 : String := "{raw_digest(originals["capture"])}"',
    ]
    declarations = []
    for name, mesh_role in zip(interface, ("domain_mesh", "fault_mesh"), strict=True):
        name_string = name.decode("ascii")
        source.extend((f'def {name_string}_meshSHA256 : String := "{raw_digest(originals[mesh_role])}"', ""))
        for cell in sorted(interface[name], key=lambda row: row["cell"]):
            source.append(_facet_cell_source(name_string, cell))
            declarations.append(f'W42NativeFacetProof.{name_string}_{cell["cell"]}_integrals')
    source.append("end W42NativeFacetProof\n")
    return "\n".join(source).encode("utf-8"), declarations


def _comparison(originals, raw, tolerance, interface, budget):
    code = _CODE + "_COMPARISON"
    limits = budget.limits
    report = decode(raw, limits)
    require(type(report) is dict and canonical(report, limits) == raw
            and report.get("format") == "scicert-w42-native-mortar-comparison/1"
            and report.get("status") == "FINITE_REFERENCE_COMPARED"
            and report.get("originals") == {role: raw_digest(originals[role]) for role in SOURCE_ROLES}
            and report.get("coordinate_tolerance") == _q(tolerance)
            and report.get("interface_support") == list(map(_q, _SUPPORT))
            and all(report.get(flag) is False for flag in
                    ("receiver_delivery_observed", "physical_qualification_established", "formal_intake_complete")),
            code)
    donors, receivers = interface.values()
    rows = report.get("receiver_cells")
    require(type(rows) is list and len(rows) == len(receivers), code)
    mapped, volume_residual = [], Fraction()
    integral, overlaps, donor_index = Fraction(), 0, 0
    for receiver, row in zip(receivers, rows, strict=True):
        require(type(row) is dict, code)
        lo, hi = receiver["span"]
        pressure, flux = Fraction(), Fraction()
        while donor_index < len(donors):
            budget.tick()
            donor = donors[donor_index]
            first, last = donor["span"]
            if hi <= first:
                break
            width = min(hi, last) - max(lo, first)
            if width > 0:
                overlaps += 1
                pressure += width * donor["pressure"]
                flux -= width / (last - first) * donor["moment"]
            if hi < last:
                break
            donor_index += 1
        width = hi - lo
        mean = pressure / width
        discrepancy = receiver["moment"] - flux
        expected = {
            "native_facet": [receiver["cell"], receiver["local_facet"]],
            "interval": list(map(_q, receiver["span"])),
            "weight": 1 if (lo + hi) / 2 <= Fraction(3, 4) else -1,
            "projected_mean_pressure": _q(mean),
            "captured_fault_pressure": _q(receiver["pressure"]),
            "projected_outward_volume": _q(flux),
            "captured_fault_outward_volume": _q(receiver["moment"]),
            "signed_observed_volume_residual": _q(discrepancy),
        }
        require(all(row.get(key) == value for key, value in expected.items()), code)
        mapped.append(mean)
        integral += pressure
        volume_residual += discrepancy
    total = report.get("pressure_integral")
    require(type(total) is dict and total.get("candidate") == _q(integral)
            and report.get("overlap_count") == overlaps and report.get("observed_exchange_residual") == _q(volume_residual),
            code)
    return mapped, integral


def reconstruct(originals, report, tolerance, *, budget):
    """Derive proof sources with exact custody, mesh correspondence and projection."""
    interface = read_mortar(
        originals["capture"], originals["domain_mesh"], originals["fault_mesh"], tolerance, budget=budget,
    )
    means, integral = _comparison(originals, report, tolerance, interface, budget)
    donors, receivers = interface.values()
    pressure = _pressure_source(report, originals["domain_mesh"], originals["fault_mesh"], donors, receivers,
                                means, integral)
    facets, names = _facet_source(originals, interface)
    return {"pressure": pressure, "facets": facets}, {"pressure": list(PRESSURE_DECLARATIONS), "facets": names}


def prepare_publication(raw, *, publication_sha256, selection_sha256, checker_sha256, read, budget=None):
    """Reopen the exact selected publication and stage two verifier-owned sources."""
    budget = budget or Budget()
    limits = budget.limits
    code = _CODE + "_PUBLICATION"
    require(all(map(_pin, (publication_sha256, selection_sha256, checker_sha256)))
            and type(raw) is bytes and raw_digest(raw) == publication_sha256 and callable(read), code)
    manifest = _fields(decode(raw, limits), (
        "format", "status", "formal_task", "checker_sha256", "roles", "files", "proof_declarations",
    ), code)
    require(canonical(manifest, limits) == raw and manifest["format"] == PUBLICATION
            and manifest["status"] == "NATIVE_MORTAR_INPUTS_PREPARED" and manifest["formal_task"] == FORMAL_TASK
            and manifest["checker_sha256"] == checker_sha256, code)
    roles = _fields(manifest["roles"], _ROLES, code)
    require(all(map(_pin, roles.values())) and roles["selection"] == selection_sha256
            and len(set(roles.values()) | {publication_sha256, checker_sha256}) == len(_ROLES) + 2, code)
    inventory = _fields(manifest["files"], roles.values(), code)
    sizes = {}
    for role, pin in roles.items():
        ref = _fields(inventory[pin], ("path", "bytes", "sha256"), code)
        size = ref["bytes"]
        cap = min(limits.bytes, 64 * 1024 * 1024 if role == "capture" else 4 * 1024 * 1024)
        require(ref["path"] == "objects/" + pin[7:] and ref["sha256"] == pin
                and type(size) is int and 0 < size <= cap, code)
        sizes[role] = size
    require(sum(sizes.values()) <= 128 * 1024 * 1024, code)

    def fetch(role):
        blob = read(roles[role], sizes[role])
        require(type(blob) is bytes and len(blob) == sizes[role] and raw_digest(blob) == roles[role], code, role)
        return blob

    selection_raw = fetch("selection")
    selection = _fields(decode(selection_raw, limits), ("format", "checker_sha256", "coordinate_tolerance", "originals"),
                        code)
    require(canonical(selection, limits) == selection_raw and selection["format"] == SELECTION
            and selection["checker_sha256"] == checker_sha256, code)
    refs = _fields(selection["originals"], SOURCE_ROLES, code)
    for role, reference in refs.items():
        require(_fields(reference, ("path", "sha256"), code)["sha256"] == roles[role], code)
    value = selection["coordinate_tolerance"]
    require(type(value) is str and len(value) <= 128 and _RATIO.fullmatch(value) is not None, code)
    tolerance = Fraction(value)
    require(_q(tolerance) == value, code)
    originals = {role: fetch(role) for role in SOURCE_ROLES}
    report = fetch("comparison")
    sources, claims = reconstruct(originals, report, tolerance, budget=budget)
    require(manifest["proof_declarations"] == claims, _CODE + "_CLAIMS")
    for scope, role in PROOF_ROLES.items():
        require(sources[scope] == fetch(role), _CODE + "_PROOF_SOURCE", scope)
    return manifest, sources
