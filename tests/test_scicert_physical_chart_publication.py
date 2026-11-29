"""Controls for staging original W38 publications in the GeoLean producer."""

from pathlib import Path
from tempfile import TemporaryDirectory
from unittest import TestCase
from unittest.mock import patch

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_physical_chart_publication as replay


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
                _, _, staged_source, modules, _, retained = replay._stage_publication(publication, pin, workspace)
                self.assertEqual(staged_source.read_bytes(), source)
                self.assertEqual(modules[0], f"GeoLean.Scientific.{first_module}")
                self.assertEqual(set(retained), files.keys() - {unrelated})
                self.assertTrue((workspace / files[unrelated]["path"]).is_file())

                (folder / files[raw_digest(source)]["path"]).write_bytes(b"x" * len(source))
                damaged_workspace = folder / "damaged-stage"
                damaged_workspace.mkdir()
                with self.assertRaisesRegex(VerificationError, "W38_PHYSICAL_CHART_REPLAY_ORIGINAL"):
                    replay._stage_publication(publication, pin, damaged_workspace)

    def test_target_world_prepare_preserves_scope_and_separates_original_inputs(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            objects = folder / "objects"
            objects.mkdir()
            files = {}

            def keep(raw):
                pin = raw_digest(raw)
                name = pin[7:]
                (objects / name).write_bytes(raw)
                files[pin] = {"path": "objects/" + name, "sha256": pin, "bytes": len(raw)}
                return pin

            family = "scicert-w38-target-world"
            method = "GeoLean.General.ScientificTypeSource.Original"
            theorem = "GeoLean.SciCertTargetWorld.selected_observed_target"
            proposition = b"theorem selected_observed_target : True"
            source = 'import GeoLean.Scientific.VariationalObservedTarget\n'
            records, methods = {}, []
            for role, kind in (("model", "Model"), ("target", "Target"), ("qoi", "Qoi"), ("world", "World")):
                methods.append(f"{method}{kind}Certificate.source_meaning")
                records[role] = {
                    "identifier": f"{role}:source", "requested_target": raw_digest(role.encode()),
                    "request_authority": "mathematical",
                }
                for name in ("source", "request"):
                    raw = f"original {role} {name}".encode()
                    pin = keep(raw)
                    records[role][name] = {"sha256": pin, "bytes": len(raw)}
                    source += f'private def {role}{name} := include_str "objects/{pin[7:]}"\n'
            methods.append(method + "WorldCertificate.RealizesSelectedObservation.distinctObservedValues_force_setValued")
            source += proposition.decode() + " := by trivial\n"
            statement_pin = keep(proposition)
            statements = {theorem: statement_pin}
            proof_source_pin = keep(source.encode())
            roster_pin = keep(canonical({"format": family + "-statements/1", "statements": statements}))
            scope = {
                "candidate": {"source_digest": raw_digest(b"candidate")}, "trust_snapshot": raw_digest(b"trust snapshot"),
                "target_world_selection_sha256": raw_digest(b"world selection"), "context": raw_digest(b"context"),
                "target_binding": {"identity": raw_digest(b"target binding")}, "records": records,
                "functional": "state-l2-squared/v1", "output_unit": [2, 0, 0, 0, 2, 0, 0],
                "world_authority": "empirical", "request_assumptions": [],
                "remaining_premises": ["Independent realization needed"], "host_preparation_sha256": raw_digest(b"prep"),
                "statement_sha256": roster_pin, "statements": statements, "required_theorems": methods,
            }
            manifest = {
                **scope, "format": family + "-proof-inputs/1", "status": "OPEN",
                "proof_file": "SelectedTargetWorld.lean", "producer": "GL-W38-A02-HANDOFF",
                "formal_intake": "GEOLEAN-IN-W38-A02", "kernel_checked": False,
                "empirical_applicability_established": False, "proof_source_sha256": proof_source_pin, "files": files,
            }
            path = folder / "w38-target-world-proof-inputs.json"
            raw = canonical(manifest)
            path.write_bytes(raw)
            publication_pin = raw_digest(raw)
            bundle = folder / "bundle"
            bundle.mkdir()
            (bundle / "manifest.json").write_bytes(b"mocked GeoLean environment")
            environment_pin = raw_digest(b"mocked GeoLean environment")
            revision = "a" * 40
            output = folder / "result"
            mock_proof = {"proof_object_sha256": raw_digest(b"mocked proof result")}
            with patch.object(replay, "ProofEnvironment"), patch.object(replay, "_checked_proof", return_value=mock_proof):
                handoff_pin = replay.prepare(path, publication_pin, bundle, environment_pin,
                                             revision, "producer", "reviewer", output, seconds=5)
            selection = decode((output / "selection-fields.json").read_bytes())
            self.assertEqual(selection, {
                "format": family + "-geolean-selection/1", "geolean_revision": revision,
                "publication_sha256": publication_pin, "proof_environment_sha256": environment_pin,
                "handoff_sha256": handoff_pin,
            })
            handoff = decode((output / "objects" / handoff_pin[7:]).read_bytes())
            self.assertEqual(handoff["task_id"], "GL-W38-A02-HANDOFF")
            self.assertEqual(handoff["scope"], {
                **scope, "publication_sha256": publication_pin, "geolean_revision": revision,
                "proof_environment_sha256": environment_pin,
            })
            self.assertEqual({item.name for item in (output / "objects").iterdir()},
                             {pin[7:] for pin in (statement_pin, proof_source_pin, roster_pin, handoff_pin,
                                                   publication_pin, environment_pin)})

    def test_variational_transport_prepares_only_selected_conditional_scope(self):
        with TemporaryDirectory() as tmp:
            folder = Path(tmp).resolve()
            (folder / "objects").mkdir()
            files = {}

            def keep(raw):
                pin = raw_digest(raw)
                path = "objects/" + pin[7:]
                (folder / path).write_bytes(raw)
                files[pin] = {"path": path, "sha256": pin, "bytes": len(raw)}
                return pin

            def record(name):
                result = {"identifier": name}
                for role in ("source", "request"):
                    raw = (name + " " + role).encode()
                    result[role] = keep(raw)
                    result[role + "_bytes"] = len(raw)
                return result

            family = "scicert-w38-variational-transport"
            context = raw_digest(b"selected context")
            candidate = {"source_digest": raw_digest(b"candidate revision")}
            declaration = record("transport:original")
            matrix_pin = keep(canonical({"candidate": candidate, "variational_transports": [{
                "context": context, "transport": declaration["identifier"],
            }]}))
            endpoints = {}
            for side in ("source", "destination"):
                endpoints[side] = {
                    **{role: record(role + ":" + side)
                       for role in ("model", "space", "target", "qoi", "frame", "domain", "law", "boundary")},
                    "functional": "state-integral/v1", "mode": "unique", "output_unit": [2, 0, 0, 0, 1, 0, 0],
                }
            roles = {role: {"role": role, "checked_scope_sha256": raw_digest(role.encode()),
                            "witness_sha256": keep((role + " witness").encode()),
                            "source": endpoints["source"][role]["source"],
                            "destination": endpoints["destination"][role]["source"]}
                     for role in ("frame", "domain", "law", "boundary")}
            scope = {"candidate": candidate, "trust_snapshot": raw_digest(b"trust"), "context": context,
                     "matrix_selection_sha256": matrix_pin, "transport": declaration, **endpoints, "roles": roles,
                     "remaining_premises": ["The form and load still require application evidence"]}
            prepared = {**scope, "formal_intake": "GEOLEAN-IN-W38-A03", "whole_space_transport_established": False,
                        "role_checks": {}}
            prep_pin = keep(canonical(prepared))
            source = f"import GeoLean.Scientific.VariationalTransportSource\n-- Exact host preparation {prep_pin}\n"
            inputs = [declaration, *(endpoint[role] for endpoint in endpoints.values() for role in ("model", "qoi", "target"))]
            for index, row in enumerate(inputs):
                for role in ("source", "request"):
                    source += f'private def {role}{index} := include_str "objects/{row[role][7:]}"\n'
            source += "\n".join("-- " + role["checked_scope_sha256"] for role in roles.values()) + "\n"
            proposition = b"theorem selected_target_transport : True"
            source += proposition.decode() + " := by trivial\n"
            statements = {"GeoLean.SciCertVariationalTransport.selected_target_transport": keep(proposition)}
            method = "GeoLean.General.ScientificTypeSource.Original"
            methods = [f"{method}{kind}Certificate.source_meaning" for kind in ("Transport", "Model", "Target", "Qoi")]
            methods += [method + "TargetCertificate.resolveVariational_exact",
                        method + "TransportCertificate.CheckedModels.transportToOriginalTarget_exact",
                        "GeoLean.Scientific.VariationalTransport.Transport.solutionSet"]
            manifest = {**prepared, "format": family + "-proof-inputs/1", "status": "OPEN",
                        "producer": "GL-W38-A03-HANDOFF", "proof_file": "SelectedVariationalTransport.lean",
                        "proof_source_sha256": keep(source.encode()), "host_preparation_sha256": prep_pin,
                        "statement_sha256": keep(canonical({"format": family + "-statements/1", "statements": statements})),
                        "statements": statements, "required_theorems": methods, "kernel_checked": False, "files": files}
            path = folder / "w38-variational-transport-proof-inputs.json"
            raw = canonical(manifest)
            path.write_bytes(raw)
            bundle = folder / "bundle"
            bundle.mkdir()
            (bundle / "manifest.json").write_bytes(b"controlled environment")
            output = folder / "return"
            with patch.object(replay, "ProofEnvironment"), patch.object(replay, "_checked_proof", return_value={}) as proof:
                returned = replay.prepare(path, raw_digest(raw), bundle, raw_digest(b"controlled environment"),
                                          "b" * 40, "producer", "reviewer", output, seconds=5)
            options = proof.call_args
            self.assertEqual(options.args[2][0], "GeoLean.Scientific.VariationalTransportSource")
            self.assertEqual(options.kwargs["wire_format"], family + "-geolean")
            selection = decode((output / "selection-fields.json").read_bytes())
            self.assertEqual(selection["context"], context)
            self.assertEqual(selection["transport"], declaration["identifier"])
            self.assertNotIn("reference_selection_sha256", selection)
            handoff = decode((output / "objects" / returned[7:]).read_bytes())
            self.assertEqual(handoff["task_id"], "GL-W38-A03-HANDOFF")
            self.assertEqual(handoff["scope"]["roles"], roles)
            self.assertNotIn("whole_space_transport_established", handoff["scope"])

            altered = canonical({**manifest, "whole_space_transport_established": True})
            path.write_bytes(altered)
            workspace = folder / "altered"
            workspace.mkdir()
            with self.assertRaisesRegex(VerificationError, "W38_PHYSICAL_CHART_REPLAY_PUBLICATION"):
                replay._stage_publication(path, raw_digest(altered), workspace)
