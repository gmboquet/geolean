"""Controls for the Time–Geology installed-consumer request."""

import json
from pathlib import Path, PurePosixPath
import tarfile
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import render_time_geology_material_law as materials
from tools import replay_scicert_time_geology_publication as replay


ROOT = Path(__file__).resolve().parents[1]
HANDOFFS = ROOT / "release/formal-handoffs/GL-L-TIME-GEOLOGY"
FIXTURES = HANDOFFS / "receiver-input-development-fixtures.tar.gz"
FIXTURES_V2 = HANDOFFS / "fit-chronology-development-artifacts.tar.gz"


def prepare_request(folder, environment_bytes, imports_bytes, compiler_pin, *, member="positive", revision="1" * 40,
                    version=1):
    """Materialize a development request on the same wire as the installed caller."""
    folder.mkdir()
    publication = folder / "publication"
    request_format = replay.REQUEST if version == 1 else replay.REQUEST_V2
    profile = replay._PROFILES[request_format]
    archive_path = FIXTURES if version == 1 else FIXTURES_V2
    prefix = (member,) if version == 1 else (member, "publication")
    with tarfile.open(archive_path) as archive:
        for row in archive.getmembers():
            path = PurePosixPath(row.name)
            if path.parts[:len(prefix)] != prefix or not row.isfile():
                continue
            target = publication.joinpath(*path.parts[len(prefix):])
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(archive.extractfile(row).read())
    published_path = publication / replay.MANIFEST
    published = json.loads(published_path.read_bytes())
    candidate = {key: raw_digest(key.encode()) for key in replay._CANDIDATE}
    decisions = {"time_geology_transfer": "OPEN", "onestrata_r04": "UNRESOLVED"}
    published.update(candidate=candidate, case_id=replay.CASE, regime_cell=replay.REGIME,
                     evaluated_at=100, conditional_link_status="OPEN")
    donor = published["endpoints"]["PILOT-ONESTRATA-R04-NATIVE"]["r04"]
    donor["r04_conditional_endpoint_status"] = decisions["onestrata_r04"]
    published_path.write_bytes(canonical(published))
    common = {"publication_sha256": raw_digest(published_path.read_bytes()), **{
        role: published[role] for role in ("proof_request_sha256", "case_id", "regime_cell")
    }}
    context = {**common, "candidate": candidate, "conditional_decisions": decisions, "evidence_available_at": 100}
    scope, originals = replay._published_scope(published, context)

    def ref(filename, raw):
        path = folder / filename
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return {"path": filename, "sha256": raw_digest(raw)}

    def document(filename, body):
        return ref(filename, canonical(body))

    endpoint = document("endpoint-report.json", {"format": replay.PREFIX + "-endpoint-original/1", **common, "scope": scope})
    context["endpoint_report_sha256"] = endpoint["sha256"]
    regime = document("regime-root.json", {"format": replay.PREFIX + "-regime-root/1", **context, "scope": scope})
    context["regime_root_sha256"] = regime["sha256"]
    premises = ["Development fixture for selected fitted support and receiver input correspondence."]
    statements, claims = {}, {}
    for role, declaration in profile.declarations.items():
        statements[role] = document("statements/" + role, {
            **context, "format": f"{replay.PREFIX}-claim-original/{version}", "role": role, "declaration": declaration,
            "originals": originals, "obligation": profile.obligations[role], "remaining_premises": premises,
        })
        claims[role] = {"declaration": declaration, "statement_sha256": statements[role]["sha256"]}
    inputs = {
        "publication": {"path": f"publication/{replay.MANIFEST}", "sha256": common["publication_sha256"]},
        "proof_request": {"path": "publication/objects/" + common["proof_request_sha256"][7:],
                          "sha256": common["proof_request_sha256"]},
        "endpoint_report": endpoint, "regime_root": regime,
        "fixture": document("fixture.json", {
            "format": f"{replay.PREFIX}-fixture/{version}", "task_id": replay.TASK, "context": context,
            "claims": claims, "originals": originals, "required_upstream_tasks": list(replay.UPSTREAM),
        }),
        "proof_environment": ref("proof-environment.json", environment_bytes),
        "import_inventory": ref("import-inventory.json", imports_bytes),
    }
    upstream = {task: {role: ref(f"upstream/{task}/{role}", f"development {task} {role}\n".encode())
                       for role in replay._UPSTREAM_PINS} for task in replay.UPSTREAM}
    request = {
        "format": request_format, "task_id": replay.TASK, "context": context, "geolean_revision": revision,
        "compiler_sha256": compiler_pin, "proof_environment_sha256": inputs["proof_environment"]["sha256"],
        "import_inventory_sha256": inputs["import_inventory"]["sha256"], "claims": claims,
        "upstream": {task: {role: pin["sha256"] for role, pin in refs.items()} for task, refs in upstream.items()},
        "remaining_premises": {role: premises for role in claims},
        "inputs": inputs, "statements": statements, "upstream_artifacts": upstream,
        "compiler": {"path": "toolchain/bin/lean", "sha256": compiler_pin},
    }
    ref("request.json", canonical(request))
    (folder / "output").mkdir()
    return request


class TimeGeologySignedReplayTest(unittest.TestCase):
    def test_selected_replay_authenticates_publication_and_derived_claim_context(self):
        for change in ("none", "changed_statement", "repinned_receiver_fixture", "swapped_upstream"):
            with self.subTest(change=change), TemporaryDirectory() as directory:
                self._check_request(Path(directory).resolve(), change)

    def _check_request(self, tmp_path, change):
        compiler = tmp_path / "toolchain/bin/lean"
        compiler.parent.mkdir(parents=True)
        compiler.write_bytes(b"compiler pin")
        root = tmp_path / "request"
        request = prepare_request(root, b"environment pin", b"import inventory", raw_digest(compiler.read_bytes()))
        if change == "changed_statement":
            (root / next(iter(request["statements"].values()))["path"]).write_bytes(b"other statement")
        elif change == "repinned_receiver_fixture":
            path = root / "fixture.json"
            fixture = json.loads(path.read_bytes())
            rows = fixture["originals"]["receivers"]
            first, second = (rows[f"PILOT-RESERVOIR_FORMATION-R{index:02}-NATIVE"] for index in (1, 2))
            first["inputs"]["baseline"], second["inputs"]["baseline"] = second["inputs"]["baseline"], first["inputs"]["baseline"]
            path.write_bytes(canonical(fixture))
            request["inputs"]["fixture"]["sha256"] = raw_digest(path.read_bytes())
        elif change == "swapped_upstream":
            first, second = replay.UPSTREAM
            request["upstream_artifacts"][first], request["upstream_artifacts"][second] = (
                request["upstream_artifacts"][second], request["upstream_artifacts"][first],
            )
        checked = replay._request(canonical(request))
        if change == "none":
            paths = replay._stage_inputs(root, checked, tmp_path)
            self.assertEqual(paths["publication"], root / "publication" / replay.MANIFEST)
        else:
            with self.assertRaisesRegex(VerificationError, "TIME_GEOLOGY_SIGNED_REPLAY_ORIGINALS"):
                replay._stage_inputs(root, checked, tmp_path)


class TimeGeologySignedReplayV2Test(unittest.TestCase):
    def test_both_profiles_keep_their_claim_inventory_and_fixture_version(self):
        with TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            compiler = root / "toolchain/bin/lean"
            compiler.parent.mkdir(parents=True)
            compiler.write_bytes(b"development compiler identity")
            for version, request_format in ((1, replay.REQUEST), (2, replay.REQUEST_V2)):
                with self.subTest(version=version):
                    selection = root / str(version)
                    request = prepare_request(selection, b"development env", b"development imports",
                                              raw_digest(compiler.read_bytes()), version=version)
                    profile = replay._PROFILES[request_format]
                    validated = replay._request(canonical(request))
                    inputs = replay._stage_inputs(selection, validated, root)
                    source = profile.render(inputs["publication"].parent, request["context"]["publication_sha256"])["Proof.lean"].decode()
                    self.assertEqual(source.count("#print axioms "), len(profile.declarations))
                    self.assertEqual("receiverMaterialLaw :" in source, version == 2)
                    self.assertEqual("receiverFitChronology :" in source, version == 2)
                    wrong_format = replay.REQUEST if version == 2 else replay.REQUEST_V2
                    with self.assertRaisesRegex(VerificationError, "TIME_GEOLOGY_SIGNED_REPLAY_REQUEST"):
                        replay._request(canonical({**request, "format": wrong_format}))
                    path = selection / "fixture.json"
                    fixture = json.loads(path.read_bytes())
                    fixture["format"] = f"{replay.PREFIX}-fixture/{3-version}"
                    path.write_bytes(canonical(fixture))
                    request["inputs"]["fixture"]["sha256"] = raw_digest(path.read_bytes())
                    with self.assertRaisesRegex(VerificationError, "TIME_GEOLOGY_SIGNED_REPLAY_ORIGINALS"):
                        replay._stage_inputs(selection, replay._request(canonical(request)), root)

    def test_v2_excludes_material_and_assumptions_declared_as_withheld(self):
        for protected_role in ("historical", "assumptions"):
            with self.subTest(protected_role=protected_role), TemporaryDirectory() as directory:
                selection = Path(directory).resolve() / "request"
                prepare_request(selection, b"development env", b"development imports", "sha256:" + "0"*64, version=2)
                publication = selection / "publication"
                path = publication / replay.MANIFEST
                manifest = json.loads(path.read_bytes())

                def read(pin):
                    return json.loads((publication / manifest["files"][pin]["path"]).read_bytes())

                def store(document):
                    raw = canonical(document)
                    pin = raw_digest(raw)
                    relative = "objects/" + pin[7:]
                    (publication / relative).write_bytes(raw)
                    manifest["files"][pin] = {"path": relative, "bytes": len(raw), "sha256": pin}
                    return pin

                w52 = manifest["w52"]
                plan = read(w52["request_sha256"])
                protected = plan["materials_sha256"] if protected_role == "historical" else (
                    read(plan["present_transport_sha256"])["assumptions_sha256"]
                )
                for role, pin in plan["chronologies"].items():
                    chronology = read(pin)
                    for control in chronology["controls"]:
                        if control["role"] == "withheld":
                            control["source"] = protected
                    new_pin = store(chronology)
                    plan["chronologies"][role] = new_pin
                    w52["original_sha256s"].remove(pin)
                    w52["original_sha256s"].append(new_pin)
                w52["request_sha256"] = store(plan)
                path.write_bytes(canonical(manifest))
                with patch.object(materials, "_read", wraps=materials._read) as read_material:
                    with self.assertRaisesRegex(ValueError, "Withheld or tuned identity aliases a selected material"):
                        replay.select_replay_files_v2(publication, raw_digest(path.read_bytes()))
                    touched = {call.args[2] for call in read_material.call_args_list}
                    self.assertNotIn(protected, touched)
                    self.assertNotIn(plan["materials_sha256"], touched)
