"""Controls for staging original W38 publications in the GeoLean producer."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools.prepare_scicert_physical_chart_publication import _stage_publication


def publication_fixture(tmp_path, variational, first_module, proof_file):
    objects = tmp_path / "objects"
    objects.mkdir()
    files = {}

    def original(raw):
        pin = raw_digest(raw)
        path = objects / pin[7:]
        path.write_bytes(raw)
        files[pin] = {"path": "objects/" + path.name, "sha256": pin, "bytes": len(raw)}
        return pin

    source = f"import GeoLean.Scientific.{first_module}\n"
    names = ("geometry", "weak_form", "variational_target") if variational else ("geometry", "weak_form")
    method = "GeoLean.General.PhysicalChartSource.OriginalPhysicalChart"
    methods = []
    cases, statements = {}, {}
    for role, dimension, suffix in (("2d", "TwoD", ""), ("3d", "ThreeD", "3")):
        methods.extend(f"{method}{suffix}Certificate.{name}" for name in ("rectangle_geometry", "rectangle_weakForm"))
        source += f"namespace {dimension}\n"
        for name in names:
            statement = f"theorem {name} : True"
            source += statement + " :=\n  True.intro\n"
            statements[f"GeoLean.SciCertPhysicalChart.{dimension}.{name}"] = original(statement.encode())
        source += f"end {dimension}\n"
        references = {}
        for name in ("measure", "gradient", "diffusion"):
            data = f"Controlled original {role} {name}".encode()
            references[name] = {"sha256": original(data), "bytes": len(data)}
        cases[role] = {"references": references}
    if variational:
        methods.extend(f"{method}{suffix}Certificate.rectangle_variationalTransport" for suffix in ("", "3"))
        methods.extend("GeoLean.Scientific.VariationalTransport.Transport." + name
                       for name in ("solutionSet", "outputTarget_image"))
    profile = "scicert-w38-physical-chart"
    kind = "-variational" if variational else ""
    reference = original(b"Controlled reference selection")
    source_pin = original(source.encode())
    roster = original(canonical({"format": profile + "-statements/1", "statements": statements}))
    unrelated = original(b"Original needed in the replay workspace only")
    document = {
        "format": profile + kind + "-proof-inputs/1", "status": "OPEN", "formal_intake": "GEOLEAN-IN-W38-A05",
        "producer": "GL-W38-A05-HANDOFF", "proof_file": proof_file,
        "reference_selection_sha256": reference, "proof_source_sha256": source_pin, "statement_sha256": roster,
        "statements": statements, "required_theorems": methods, "cases": cases, "files": files,
        "kernel_checked": False, "empirical_calibration_established": False,
    }
    raw = canonical(document)
    publication = tmp_path / f"w38-physical-chart{kind}-proof-inputs.json"
    publication.write_bytes(raw)
    return publication, raw_digest(raw), source.encode(), files, unrelated


class PhysicalChartPublicationTest(TestCase):
    def test_staging_retains_exact_statements_and_return_originals(self):
        for variational, first_module, proof_file in (
            (False, "PhysicalChartReplay", "SelectedPhysicalCharts.lean"),
            (True, "PhysicalChartVariational", "SelectedPhysicalChartVariational.lean"),
        ):
            with self.subTest(variational=variational), TemporaryDirectory() as tmp:
                folder = Path(tmp).resolve()
                publication, pin, source, files, unrelated = publication_fixture(
                    folder, variational, first_module, proof_file,
                )
                workspace = folder / "stage"
                workspace.mkdir()
                _, _, staged_source, modules, _, retained = _stage_publication(publication, pin, workspace)
                self.assertEqual(staged_source.read_bytes(), source)
                self.assertEqual(modules[0], f"GeoLean.Scientific.{first_module}")
                self.assertEqual(set(retained), files.keys() - {unrelated})
                self.assertTrue((workspace / files[unrelated]["path"]).is_file())

                (folder / files[raw_digest(source)]["path"]).write_bytes(b"x" * len(source))
                damaged_workspace = folder / "damaged-stage"
                damaged_workspace.mkdir()
                with self.assertRaisesRegex(VerificationError, "W38_PHYSICAL_CHART_REPLAY_ORIGINAL"):
                    _stage_publication(publication, pin, damaged_workspace)
