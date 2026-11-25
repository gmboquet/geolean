"""Exact archive controls for the Water–Carbon shared support selector."""

from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from geolean.core import spacetime_overlay
from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_shared_support import select_shared_support
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_signed_inputs import Packet, tagged


def _triangle_prism(lower, upper):
    return [[lower, lower + 1, lower + 2, upper + 2],
            [lower, lower + 1, upper + 1, upper + 2],
            [lower, upper, upper + 1, upper + 2]]


def _geometry_fixture(shape):
    window = ["0/1", "1/1"]
    base = [("0/1", "0/1"), ("1/1", "0/1"), ("0/1", "1/1")]
    triangle = [[x, y, "0/1"] for x, y in base]
    top = ["0/1", "0/1", "1/1"]
    vertices = [*triangle, top]
    elements = [[0, 1, 2, 3]]
    if shape in ("prism", "changing-roster"):
        # Independently partition the extruded area of 1/2 at 1/3 and 1/2 seconds.
        layers = ["0/1", "1/3", "1/2", "1/1"]
        vertices = [[x, y, t] for t in window for x, y in base]
        elements = _triangle_prism(0, 3)
        receiver_vertices = [[x, y, t] for t in layers for x, y in base]
        pieces = [tetra for level in range(0, 9, 3) for tetra in _triangle_prism(level, level + 3)]
        if shape == "changing-roster":
            receiver_cells = [{"cell": "down", "elements": pieces[:3]},
                              {"cell": "up", "elements": pieces[3:]}]
            return vertices, elements, receiver_vertices, receiver_cells, "1/2", {"down": "1/6", "up": "1/3"}
        receiver_cells = [{"cell": "down", "elements": pieces}]
        return vertices, elements, receiver_vertices, receiver_cells, "1/2", {"down": "1/2"}
    if shape == "tapered":
        # Split the unit simplex along the time edge. Both resulting elements
        # retain the same receiver cell. Its total area-time is still 1/6.
        receiver_vertices = [*vertices, ["0/1", "0/1", "1/2"]]
        receiver_cells = [{"cell": "down", "elements": [[0, 1, 2, 4], [4, 1, 2, 3]]}]
        return vertices, elements, receiver_vertices, receiver_cells, "1/6", {"down": "1/6"}
    receiver_vertices = [*vertices, ["1/2", "0/1", "0/1"]]
    receiver_cells = [{"cell": "down", "elements": [[4, 0, 3, 2]]},
                      {"cell": "up", "elements": [[1, 4, 2, 3]]}]
    return vertices, elements, receiver_vertices, receiver_cells, "1/6", {"down": "1/12", "up": "1/12"}


def _publication(folder, *, substitute=False, foreign_clock=False, wrong_overlap=False,
                 unsupported=False, gap=False, shape="split", candidate_values=None,
                 linear_coefficients=None, weighted_functionals=None, split_donors=False,
                 source_mean_errors=None, error_bases=None, approve_error_bases=True):
    packet = Packet(folder)
    manifest = packet.publication
    scope = manifest["scope"]
    roots = scope["input_roots"]
    finite = roots["w52"]

    frame, datum = tagged("adopted frame"), tagged("adopted clock")
    window = ["0/1", "1/1"]
    context = {"axes": ["x", "y"], "frame": frame, "time_datum": datum, "space_unit": "m", "time_unit": "s"}
    vertices, elements, rx_vertices, rx_cells, area_time, expected_receivers = _geometry_fixture(shape)
    domain = packet.add({"format": "scicert-planar-spacetime-domain/1", **context,
                         "vertices": vertices, "elements": elements})
    mesh = {"format": "scicert-planar-spacetime-mesh/1", **context}
    source_cells = [{"cell": "west", "elements": elements}]
    source_vertices = vertices
    if split_donors:
        source_cells = [{**cell, "cell": "west-" + cell["cell"]} for cell in rx_cells]
        source_vertices = rx_vertices
    source = packet.add({**mesh, "vertices": source_vertices, "cells": source_cells})
    destination_doc = {**mesh, "vertices": rx_vertices, "cells": rx_cells}
    if gap:
        destination_doc["vertices"] = [vertices[i] for i in (0, 2, 3)] + [["1/2", "0/1", "0/1"]]
        destination_doc["cells"] = [{"cell": "down", "elements": [[0, 3, 1, 2]]}]
    if foreign_clock:
        destination_doc["time_datum"] = tagged("different epoch")
    if unsupported:
        destination_doc["format"] = "scicert-moving-grid/1"
    destination = packet.add(destination_doc)
    decoy = packet.add({**destination_doc,
                        "vertices": [*destination_doc["vertices"][:-1], ["1/3", "0/1", "0/1"]]})
    basis = {"format": "scicert-water-carbon-donor-spatial-basis/1", "source_grid_sha256": source,
             "source_frame_sha256": frame, "source_time_datum_sha256": datum,
             "hydraulic_mesh_sha256": tagged("hydraulic mesh"), "orientation": "OUTWARD_FROM_FLOODING_INTO_CARBON",
             "outward_boundary_faces": ["outlet"],
             "scope": {"frame": "registered frame", "vertical_datum": "registered height",
                       "time_epoch": "registered epoch", "window_s": window}}
    basis_pin = packet.add(basis)
    reading = {"quantity": "lateral-water-discharge", "representation": "time-mean-extensive-amount",
               "unit": [3, 0, -1, 0, 0, 0, 0], "window": window}
    field = packet.add({"format": "scicert-spacetime-cell-field/1", **reading,
                        "source_grid": source, "density_unit": [1, 0, -1, 0, 0, 0, 0],
                        "reconstruction": "constant-density-on-each-cell-support",
                        "rows": [{"cell": cell["cell"], "value": "-6/1", "density_deviation": "0/1"}
                                 for cell in source_cells]})
    candidate_values = {} if candidate_values is None else candidate_values
    candidate = packet.add({"format": "scicert-spacetime-cell-candidate/1", **reading,
                            "destination_grid": destination, "source_field": field,
                            "rows": [{"cell": cell["cell"], "value": candidate_values.get(cell["cell"], "-1/2")}
                                     for cell in destination_doc["cells"]]})
    coefficients = linear_coefficients if linear_coefficients is not None else {
        name: "1/1" if name == "down" else "0/1" for name in expected_receivers
    }
    functional = {"coefficients": coefficients,
                  "maximum_absolute_error": "0/1",
                  "source_mean_errors": source_mean_errors or {}}
    extra = {} if weighted_functionals is None else {"weighted_functionals": weighted_functionals}
    remap = packet.add({"format": "scicert-unstructured-transfer-request/2", **reading,
                        "domain": domain, "source_grid": source, "destination_grid": destination, "field": field,
                        "candidate": candidate, "target": "down", "maximum_absolute_error": "0/1",
                        "linear_functional": functional, **extra})
    receiver_support = {name: {"area_time": amount, "time_interval": window}
                        for name, amount in expected_receivers.items()}
    if shape == "changing-roster":
        receiver_support["down"]["time_interval"] = ["0/1", "1/3"]
        receiver_support["up"]["time_interval"] = ["1/3", "1/1"]
    basis_pins = {name: packet.add(raw) for name, raw in (error_bases or {}).items()}
    cell = receiver_support["down"]
    receiver = packet.add({"format": "scicert-water-carbon-receiver-input/2", **reading, "target": "down",
                           "destination_grid": decoy if substitute else destination, "candidate": candidate,
                           "frame": frame, "time_datum": destination_doc["time_datum"], "target_support": cell,
                           "linear_functional": functional,
                           "functional_target_supports": {name: receiver_support[name] for name in coefficients
                                                          if coefficients[name] != "0/1"},
                           "alternative_source_fields": {}, "source_mean_error_basis": basis_pins, **extra})
    link = packet.add({"format": "scicert-pilot-link-transfer-request/1", "link_id": "L-WATER-CARBON",
                       "source_case": "FLOODING", "destination_case": "CARBON",
                       "transfer_request": remap, "receiver_input": receiver})
    overlap_rows = []
    for name, amount in expected_receivers.items():
        fraction = Fraction(1) if split_donors else Fraction(amount) / Fraction(area_time)
        donor_cell = "west-" + name if split_donors else "west"
        overlap_rows.append({"source": donor_cell, "destination": name, "area_time": amount,
                             "source_fraction": f"{fraction.numerator}/{fraction.denominator}",
                             "destination_fraction": "1/1"})
    source_support = ({"west-" + name: row for name, row in receiver_support.items()} if split_donors
                      else {"west": {"area_time": area_time, "time_interval": window}})
    geometry = canonical({"format": "scicert-native-spacetime-overlay-projection/1", "request_digest": remap,
                          "domain_area_time": "1/5" if wrong_overlap else area_time,
                          "source_support": source_support,
                          "destination_support": receiver_support,
                          "overlap_weights": overlap_rows})
    claim = {"format": "scicert-native-spacetime-overlay-claim/1",
             "originals": {"request": remap, "domain": domain, "source_grid": source,
                           "destination_grid": destination, "geometry": raw_digest(geometry)}}
    proof = {"source_sha256": remap, "claim_sha256": raw_digest(canonical(claim)),
             "proof_source_sha256": tagged("native proof source"), "proof_object_sha256": tagged("native object")}
    node = "spacetime-remap-geometry"

    old_link = finite["transfer_request_sha256"]
    finite["transfer_request_sha256"] = link
    roots["receiver"]["receiver_input_sha256"] = receiver
    roots["donor_export"] = {"source_grid_sha256": source, "source_field_sha256": field,
                             "spatial_basis_sha256": basis_pin}
    scope["derived_roots"]["proof_nodes"] = {node: proof}

    old_approval, old_receipt, old_selection = (
        manifest[name] for name in ("approval_sha256", "published_receipt_sha256", "selection_sha256")
    )
    approval, receipt, selection = (decode(packet.originals[pin]) for pin in (old_approval, old_receipt, old_selection))
    new_finite = {link, remap, receiver, domain, source, destination, decoy, field, candidate}
    error_pins = set(basis_pins.values())
    approval["originals"].update(packet.references(new_finite | {basis_pin} | (error_pins if approve_error_bases else set())))
    new_finite.update(error_pins)
    approval["transfer_request_sha256"] = link
    approval_pin = packet.add(approval)
    receipt.pop("result_sha256")
    receipt.update(approval_sha256=approval_pin, transfer_request_sha256=link,
                   proof_nodes={node: {"profile": "spacetime-tetrahedral-overlay-originals/v1", **proof}},
                   receiver={"receiver_input_sha256": receiver},
                   donor_export={"transfer_request_sha256": link, **roots["donor_export"],
                                 **{name: basis[name] for name in
                                ("scope", "source_frame_sha256", "source_time_datum_sha256")}})
    result_pin = raw_digest(canonical(receipt))
    receipt_pin = packet.add({**receipt, "result_sha256": result_pin})
    selection.update(approval_sha256=approval_pin, receipt_sha256=result_pin)
    selection["originals"] = packet.references(
        (set(selection["originals"]) - {old_link, old_approval}) | new_finite | {approval_pin}
    )
    selection["w52"]["original_sha256s"] = sorted(
        (set(selection["w52"]["original_sha256s"]) - {old_link}) | new_finite
    )
    selection_pin = packet.add(selection)
    scope["approval_sha256"] = approval_pin
    manifest.update(approval_sha256=approval_pin, receipt_sha256=result_pin, published_receipt_sha256=receipt_pin,
                    selection_sha256=selection_pin)
    for old in (old_link, old_approval, old_selection, old_receipt):
        (packet.objects / old[7:]).unlink()
        del packet.originals[old]
    manifest["files"] = {pin: packet.inventory(pin) for pin in packet.originals}
    packet.write_publication()
    pins = {"transferRequest": link, "donorField": field, "donorMesh": source, "receiverMesh": destination,
            "overlapAreas": raw_digest(geometry), "commonClock": basis_pin, "receiverDeclaration": receiver}
    return packet, geometry, pins


class WaterCarbonSharedSupportTest(unittest.TestCase):
    def fixture(self, **options):
        root = Path(self.enterContext(TemporaryDirectory()))
        return _publication(root, **options)

    def test_selects_the_original_geometry_clock_and_all_seven_support_indices(self):
        packet, geometry, pins = self.fixture()
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            result = select_shared_support(inputs, budget=budget)
        self.assertEqual(result.geometry, geometry)
        self.assertEqual(result.indices, {
            role: {"digest": pin, "bytes": len(geometry if role == "overlapAreas" else packet.originals[pin])}
            for role, pin in pins.items()
        })
        self.assertNotIn(pins["overlapAreas"], packet.originals)
        self.assertEqual(result.clock["vertex_times"], ["0/1", "1/1"])
        self.assertEqual(result.clock["time_datum"], tagged("adopted clock"))
        self.assertEqual(result.clock["time_epoch"], "registered epoch")
        self.assertEqual(result.clock["window"], ["0/1", "1/1"])
        self.assertEqual(result.clock["time_unit"], "s")
        self.assertEqual(result.clock["space_unit"], "m")

    def refuses(self, code, *, before_overlay=False, **options):
        packet, _, _ = self.fixture(**options)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            if before_overlay:
                self.enterContext(patch("geolean.core.water_carbon_shared_support._geometry",
                                        side_effect=AssertionError("unselected support reached geometry")))
            with self.assertRaisesRegex(VerificationError, code):
                select_shared_support(inputs, budget=budget)

    def test_refuses_an_inventoried_destination_substituted_in_the_receiver(self):
        self.refuses("WATER_CARBON_SHARED_SUPPORT_RECEIVER_GRID", before_overlay=True, substitute=True)

    def test_refuses_a_re_pinned_destination_and_receiver_on_a_foreign_clock(self):
        self.refuses("WATER_CARBON_SHARED_SUPPORT_CLOCK", before_overlay=True, foreign_clock=True)

    def test_refuses_a_re_pinned_false_archived_overlap_claim(self):
        self.refuses("WATER_CARBON_SHARED_SUPPORT_OVERLAP", wrong_overlap=True)

    def test_refuses_unsupported_grid_geometry(self):
        self.refuses("UNSUPPORTED_WATER_CARBON_SUPPORT_GEOMETRY", before_overlay=True, unsupported=True)

    def test_refuses_a_gap_in_the_receiving_domain(self):
        self.refuses("SPACETIME_DOMAIN_COVERAGE", gap=True)

    def slabs(self, shape):
        packet, _, _ = self.fixture(shape=shape)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            selected = select_shared_support(inputs, budget=budget, include_time_slabs=True)
        witness = decode(selected.time_slabs)
        self.assertEqual(witness["context"], {
            "publication_sha256": packet.request["inputs"]["publication"],
            "link_graph_sha256": packet.request["inputs"]["link_graph"],
            "support": selected.indices, "clock": selected.clock,
        })
        context_pin = raw_digest(canonical(witness["context"]))
        self.assertEqual(witness["context_sha256"], context_pin)
        for index, row in enumerate(witness["slabs"]):
            self.assertEqual(row["index"], index)
            self.assertEqual(row["support_context_sha256"], context_pin)
            self.assertEqual(row["sha256"], raw_digest(canonical({k: v for k, v in row.items() if k != "sha256"})))
        return witness

    def test_prism_on_uneven_slabs_recovers_the_fixed_area_weights(self):
        witness = self.slabs("prism")
        rows = witness["slabs"]
        self.assertEqual([row["time_interval"] for row in rows], [["0/1", "1/3"], ["1/3", "1/2"], ["1/2", "1/1"]])
        self.assertEqual([row["width"] for row in rows], ["1/3", "1/6", "1/2"])
        for row, area_time in zip(rows, ("1/6", "1/12", "1/4"), strict=True):
            self.assertEqual(row["domain_area_time"], area_time)
            self.assertEqual(row["donor_area_time"], {"west": area_time})
            self.assertEqual(row["receiver_area_time"], {"down": area_time})
            self.assertEqual(row["overlap_area_time"], [{"donor": "west", "receiver": "down", "area_time": area_time}])
        self.assertEqual(witness["fixed_weight_factorization"], {
            "status": "AVAILABLE", "donor_areas": {"west": "1/2"}, "receiver_areas": {"down": "1/2"},
            "overlap_areas": [{"donor": "west", "receiver": "down", "area": "1/2"}],
        })

    def test_tapered_support_retains_nonuniform_area_time_without_fixed_weights(self):
        witness = self.slabs("tapered")
        rows = witness["slabs"]
        # The upper half is a simplex at half scale in all three dimensions.
        self.assertEqual([row["domain_area_time"] for row in rows], ["7/48", "1/48"])
        self.assertEqual([row["overlap_area_time"][0]["area_time"] for row in rows], ["7/48", "1/48"])
        self.assertEqual(witness["fixed_weight_factorization"], {
            "status": "UNAVAILABLE", "reason": "NORMALIZED_AREAS_VARY_BY_SLAB",
        })

    def test_time_indexed_cell_roster_keeps_each_slab_but_refuses_one_fixed_matrix(self):
        witness = self.slabs("changing-roster")
        rows = witness["slabs"]
        self.assertEqual([row["receiver_area_time"] for row in rows],
                         [{"down": "1/6"}, {"up": "1/12"}, {"up": "1/4"}])
        self.assertEqual(witness["fixed_weight_factorization"], {
            "status": "UNAVAILABLE", "reason": "CELL_ROSTER_VARIES_BY_SLAB",
        })

    def test_missing_clipped_overlap_refuses_at_the_slab_coverage_gate(self):
        with patch.object(spacetime_overlay, "overlap_by_slab", return_value=[{}, {}, {}]):
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SHARED_SUPPORT_SLAB_COVERAGE"):
                self.slabs("prism")

    def test_balanced_but_understated_clips_refuse_at_the_full_window_gate(self):
        def halve(function):
            return lambda *args: [{key: value / 2 for key, value in row.items()} for row in function(*args)]

        with patch.multiple(spacetime_overlay, measure_by_slab=halve(spacetime_overlay.measure_by_slab),
                            overlap_by_slab=halve(spacetime_overlay.overlap_by_slab)):
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SHARED_SUPPORT_SLAB_FULL_WINDOW"):
                self.slabs("prism")
