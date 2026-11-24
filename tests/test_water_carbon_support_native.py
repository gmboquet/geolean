"""Staged signed support statements and their independent original selection."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from geolean.core.water_carbon_support_native import DECLARATION, ROLE, select_support_statement, statement_context
from test_water_carbon_shared_support import _publication
from test_water_carbon_signed_inputs import tagged


def _fixture(folder, *, changed_index=False, foreign_graph=False, bundle=None):
    packet, geometry, pins = _publication(folder)
    if bundle is not None:
        packet.request["proof_environment_sha256"] = raw_digest((bundle / "manifest.json").read_bytes())
        packet.request["compiler_sha256"] = raw_digest((bundle / "data/toolchain/bin/lean").read_bytes())
        packet.write_request()
    budget = Budget()
    with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
        data = statement_context(inputs)
    expected = {role: {"digest": pin, "bytes": len(geometry if role == "overlapAreas" else packet.originals[pin])}
                for role, pin in pins.items()}
    data["support"] = expected.copy()
    if changed_index:
        # This original exists in the same archive and has a well-formed index.
        data["support"]["receiverMesh"] = expected["donorMesh"]
    if foreign_graph:
        data["link_graph_sha256"] = tagged("foreign Water-Carbon graph")
    raw = canonical(data)
    filename = f"claim-{ROLE}"
    (folder / filename).write_bytes(raw)
    packet.request["claims"][ROLE] = {"declaration": DECLARATION, "statement_sha256": raw_digest(raw)}
    packet.request["statements"][ROLE] = {"file": filename, "sha256": raw_digest(raw)}
    packet.write_request()
    return packet, raw, expected


class WaterCarbonNativeSupportTest(unittest.TestCase):
    def fixture(self, **options):
        return _fixture(Path(self.enterContext(TemporaryDirectory())), **options)

    def test_keeps_original_statement_and_independent_measured_indices(self):
        for modified in (False, True):
            with self.subTest(modified=modified):
                packet, raw, expected = self.fixture(changed_index=modified)
                budget = Budget()
                with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
                    selected = select_support_statement(inputs, budget=budget)
                self.assertEqual(selected.original, raw)
                self.assertEqual(selected.support.indices, expected)

    def test_foreign_statement_context_fails_host_admission(self):
        packet, _, _ = self.fixture(foreign_graph=True)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_SIGNED_SUPPORT_STATEMENT"):
                select_support_statement(inputs, budget=budget)
