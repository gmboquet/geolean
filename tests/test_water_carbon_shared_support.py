"""Exact archive controls for the Water–Carbon shared support selector."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_shared_support import select_shared_support
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_signed_inputs import Packet, tagged


def _publication(folder, *, substitute=False, foreign_clock=False, wrong_overlap=False,
                 unsupported=False, gap=False):
    packet = Packet(folder)
    manifest = packet.publication
    scope = manifest["scope"]
    roots = scope["input_roots"]
    finite = roots["w52"]

    # A unit simplex is split halfway along its x edge. The donor covers the
    # whole simplex (1/6) while the receiving grid has two cells (1/12 each).
    frame, datum = tagged("adopted frame"), tagged("adopted clock")
    window = ["0/1", "1/1"]
    context = {"axes": ["x", "y"], "frame": frame, "time_datum": datum, "space_unit": "m", "time_unit": "s"}
    vertices = [["0/1", "0/1", "0/1"], ["1/1", "0/1", "0/1"], ["0/1", "1/1", "0/1"], ["0/1", "0/1", "1/1"]]
    domain = packet.add({"format": "scicert-planar-spacetime-domain/1", **context,
                         "vertices": vertices, "elements": [[0, 1, 2, 3]]})
    mesh = {"format": "scicert-planar-spacetime-mesh/1", **context}
    source = packet.add({**mesh, "vertices": vertices, "cells": [{"cell": "west", "elements": [[0, 1, 2, 3]]}]})
    destination_doc = {**mesh, "vertices": [*vertices, ["1/2", "0/1", "0/1"]],
                       "cells": [{"cell": "down", "elements": [[4, 0, 3, 2]]},
                                 {"cell": "up", "elements": [[1, 4, 2, 3]]}]}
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
                        "rows": [{"cell": "west", "value": "-6/1", "density_deviation": "0/1"}]})
    candidate = packet.add({"format": "scicert-spacetime-cell-candidate/1", **reading,
                            "destination_grid": destination, "source_field": field,
                            "rows": [{"cell": cell["cell"], "value": "-1/2"} for cell in destination_doc["cells"]]})
    functional = {"coefficients": {"down": "1/1", "up": "0/1"}, "maximum_absolute_error": "0/1",
                  "source_mean_errors": {}}
    remap = packet.add({"format": "scicert-unstructured-transfer-request/2", **reading,
                        "domain": domain, "source_grid": source, "destination_grid": destination, "field": field,
                        "candidate": candidate, "target": "down", "maximum_absolute_error": "0/1",
                        "linear_functional": functional})
    cell = {"area_time": "1/12", "time_interval": window}
    receiver = packet.add({"format": "scicert-water-carbon-receiver-input/2", **reading, "target": "down",
                           "destination_grid": decoy if substitute else destination, "candidate": candidate,
                           "frame": frame, "time_datum": destination_doc["time_datum"], "target_support": cell,
                           "linear_functional": functional, "functional_target_supports": {"down": cell},
                           "alternative_source_fields": {}, "source_mean_error_basis": {}})
    link = packet.add({"format": "scicert-pilot-link-transfer-request/1", "link_id": "L-WATER-CARBON",
                       "source_case": "FLOODING", "destination_case": "CARBON",
                       "transfer_request": remap, "receiver_input": receiver})
    geometry = canonical({"format": "scicert-native-spacetime-overlay-projection/1", "request_digest": remap,
                          "domain_area_time": "1/5" if wrong_overlap else "1/6",
                          "source_support": {"west": {"area_time": "1/6", "time_interval": window}},
                          "destination_support": {"down": cell, "up": cell},
                          "overlap_weights": [{"source": "west", "destination": name, "area_time": "1/12",
                                               "source_fraction": "1/2", "destination_fraction": "1/1"}
                                              for name in ("down", "up")]})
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
    approval["originals"].update(packet.references(new_finite | {basis_pin}))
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
