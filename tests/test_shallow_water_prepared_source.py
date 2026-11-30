"""Check the exact cross-repository request and selected publication bindings."""

from copy import deepcopy
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
from unittest import TestCase

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import render_scicert_shallow_water_input as stager


_ROOT = Path(__file__).resolve().parents[1]
_ARCHIVE = (_ROOT / "release/formal-handoffs/GL-W43-LANG01"
            / "nonlinear-shallow-water-authored-source-development-artifacts.tar.gz")


def _publication(folder):
    with tarfile.open(_ARCHIVE) as originals:
        raw = originals.extractfile("forward/publication/shallow-water-originals.json").read()
        manifest = decode(raw)
        (folder / "objects").mkdir()
        for role, ref in manifest["roles"].items():
            name = "source.sci" if role == "source" else role + ".json"
            material = originals.extractfile("forward/" + name).read()
            (folder / ref["path"]).write_bytes(material)
        selected = originals.extractfile("forward/Proof.lean").read()
    marker = folder / "shallow-water-originals.json"
    marker.write_bytes(raw)
    return marker, raw_digest(raw), manifest, selected


def _request(publication_pin, manifest):
    statement = {
        "format": "scicert-w43-shallow-water-source-report-statement/1",
        "declaration": "W43ShallowWaterOriginalInput.originalShallowWaterSourceReport",
        "publication_sha256": publication_pin, "profile": manifest["profile"], "model": manifest["model"],
        "physical_model_digest": manifest["model_digest"], "local_decision": manifest["status"],
        "original_sha256": {role: row["sha256"] for role, row in manifest["roles"].items()},
        "condition": "The admitted closed SI source matches the typed model and the finite-volume calculation matches the original report.",
    }
    return {
        "format": "scicert-w43-shallow-water-source-report-proof-request/1",
        "task_id": "GL-W43-LANG01-HANDOFF", "status": "EXACT_SOURCE_REPORT_INPUTS_SELECTED",
        "publication_sha256": publication_pin, "originals": manifest["roles"],
        "statement": statement, "statement_sha256": raw_digest(canonical(statement)),
        "replay": {"renderer": "tools/render_scicert_shallow_water_input.py", "expectation": "source-report",
                   "required_named_axiom_audits": [statement["declaration"],
                     *("GeoLean.Dynamics.ShallowWaterFlux." + name for name in stager.AUDITS)]},
        "native_proof_established": False, "continuous_dynamics_enclosure_established": False,
        "field_qualification_established": False,
    }


class PreparedShallowWaterSourceTest(TestCase):
    def test_original_request_reproduces_the_checked_source_and_preserves_report_only(self):
        with TemporaryDirectory(prefix="shallow-water-prepared-") as directory:
            folder = Path(directory).resolve()
            marker, publication_pin, manifest, expected = _publication(folder)
            selection = _request(publication_pin, manifest)
            raw = canonical(selection)
            request = folder / "request.json"
            request.write_bytes(raw)
            self.assertEqual(stager.render_prepared_request(request, raw_digest(raw), marker, publication_pin), expected)
            output = folder / "Prepared.lean"
            self.assertEqual(stager.main([
                "--prepared-request", str(request), "--prepared-request-sha256", raw_digest(raw),
                "--publication", str(marker), "--publication-sha256", publication_pin, "--output", str(output),
            ]), 0)
            self.assertEqual(output.read_bytes(), expected)
            self.assertIn(b"originalShallowWaterReport", stager.render_publication(marker, publication_pin))

    def test_rebound_request_is_refused_before_opening_objects(self):
        with TemporaryDirectory(prefix="shallow-water-prepared-") as directory:
            folder = Path(directory).resolve()
            marker, publication_pin, manifest, _ = _publication(folder)
            selection = _request(publication_pin, manifest)
            request = folder / "request.json"
            # An unopened objects directory lets the requested diagnostic distinguish the earlier guard.
            (folder / "objects").rename(folder / "sealed")
            for role in ("statement", "originals", "replay"):
                with self.subTest(role=role):
                    changed = deepcopy(selection)
                    if role == "statement":
                        changed[role]["condition"] = "Only the typed model and finite report agree."
                        changed["statement_sha256"] = raw_digest(canonical(changed[role]))
                    elif role == "originals":
                        changed[role]["source"]["sha256"] = raw_digest(b"foreign source")
                    else:
                        changed[role]["expectation"] = "exact-report"
                    raw = canonical(changed)
                    request.write_bytes(raw)
                    with self.assertRaisesRegex(VerificationError, "_PREPARED_REQUEST"):
                        stager.render_prepared_request(request, raw_digest(raw), marker, publication_pin)
