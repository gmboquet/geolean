"""Original signed nominal statements and their independently selected operands."""

from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core import water_carbon_mapped_checkpoint_native as nominal
from geolean.core.water_carbon_signed_inputs import open_signed_replay_inputs
from test_water_carbon_nominal_inputs import _fixture as _nominal_fixture
from test_water_carbon_signed_inputs import tagged


def _fixture(folder, case="scheduled", *, environment=None, compiler=None):
    adverse = case in ("adverse", "wrong-residual")
    packet = _nominal_fixture(folder, "adverse" if adverse else "exact")
    if environment is not None:
        packet.request.update(proof_environment_sha256=environment, compiler_sha256=compiler)
    publication = packet.publication
    receipt = decode(packet.originals[publication["published_receipt_sha256"]])
    retained = receipt["nominal_lateral_water_volumes"]
    projection = retained["projection"]
    receiver = publication["scope"]["input_roots"]["receiver"]
    statement = {
        "format": nominal.STATEMENT_FORMAT,
        "role": nominal.STATEMENT_ROLE,
        "declaration": nominal.STATEMENT_DECLARATION,
        "publication_sha256": packet.request["inputs"]["publication"],
        "proof_request_sha256": packet.request["inputs"]["proof_request"],
        "link_graph_sha256": packet.request["inputs"]["link_graph"],
        "published_approval_sha256": publication["approval_sha256"],
        "candidate": packet.request["candidate"],
        "stock_configuration_sha256": receiver["configuration_sha256"],
        "stock_output_sha256": receiver["output_sha256"],
        "native_projection": {"digest": retained["projection_sha256"], "bytes": len(canonical(projection))},
        "projection": projection,
        "all_nominal_amounts_conserved": retained["all_nominal_amounts_conserved"],
    }
    if case == "foreign-graph":
        statement["link_graph_sha256"] = tagged("a different signed link graph")
    elif case == "wrong-residual":
        statement["projection"]["checkpoints"][0]["candidate_minus_mapped_m3"] = "1/1"
    elif case not in ("scheduled", "adverse"):
        raise ValueError(case)
    raw = canonical(statement)
    pin = raw_digest(raw)
    (folder / nominal.STATEMENT_FILE).write_bytes(raw)
    packet.request["claims"][nominal.STATEMENT_ROLE] = {
        "declaration": nominal.STATEMENT_DECLARATION, "statement_sha256": pin,
    }
    packet.request["statements"][nominal.STATEMENT_ROLE] = {"file": nominal.STATEMENT_FILE, "sha256": pin}
    packet.write_request()
    return packet


class WaterCarbonNominalStatementTest(unittest.TestCase):
    def select(self, case):
        root = Path(self.enterContext(TemporaryDirectory()))
        packet = _fixture(root, case)
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            return nominal.select_nominal_statement(inputs, budget=budget)

    def test_selects_adverse_statement_and_independently_measured_projection(self):
        selected = self.select("adverse")
        statement = decode(selected.original)
        self.assertEqual(raw_digest(selected.original), selected.digest)
        self.assertFalse(statement["all_nominal_amounts_conserved"])
        self.assertEqual(canonical(statement["projection"]), selected.mapped.projection)
        self.assertEqual(tuple(statement["native_projection"][key] for key in ("digest", "bytes")),
                         selected.mapped.projection_index)

    def test_repinned_statement_changes_do_not_change_selected_operands(self):
        for baseline, changed in (("scheduled", "foreign-graph"), ("adverse", "wrong-residual")):
            with self.subTest(changed=changed):
                selected, altered = (self.select(case) for case in (baseline, changed))
                self.assertEqual(altered.context, selected.context)
                self.assertEqual(altered.mapped, selected.mapped)
                self.assertNotEqual(altered.digest, selected.digest)
                self.assertEqual(raw_digest(altered.original), altered.digest)

    def test_request_cannot_select_an_unrelated_declaration(self):
        root = Path(self.enterContext(TemporaryDirectory()))
        packet = _fixture(root)
        packet.request["claims"][nominal.STATEMENT_ROLE]["declaration"] = "Fixture.OtherClaim"
        packet.write_request()
        budget = Budget()
        with open_signed_replay_inputs(packet.request_path, budget=budget) as inputs:
            with self.assertRaisesRegex(VerificationError, "WATER_CARBON_NOMINAL_STATEMENT"):
                nominal.select_nominal_statement(inputs, budget=budget)
