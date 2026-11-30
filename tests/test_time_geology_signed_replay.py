"""Controls for the Time–Geology installed-consumer request."""

import json
from pathlib import Path, PurePosixPath
import tarfile
from tempfile import TemporaryDirectory
import unittest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import replay_scicert_time_geology_publication as replay


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "release/formal-handoffs/GL-L-TIME-GEOLOGY/receiver-input-development-fixtures.tar.gz"


def prepare_request(folder, environment_bytes, imports_bytes, compiler_pin, *, member="positive", revision="1" * 40):
    """Materialize a development request on the same wire as the installed caller."""
    folder.mkdir()
    publication = folder / "publication"
    with tarfile.open(FIXTURES) as archive:
        for row in archive.getmembers():
            path = PurePosixPath(row.name)
            if path.parts[0] != member or not row.isfile():
                continue
            target = publication.joinpath(*path.parts[1:])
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
    for role, declaration in replay.DECLARATIONS.items():
        statements[role] = document("statements/" + role, {
            **context, "format": replay.PREFIX + "-claim-original/1", "role": role, "declaration": declaration,
            "originals": originals, "obligation": replay.OBLIGATIONS[role], "remaining_premises": premises,
        })
        claims[role] = {"declaration": declaration, "statement_sha256": statements[role]["sha256"]}
    inputs = {
        "publication": {"path": f"publication/{replay.MANIFEST}", "sha256": common["publication_sha256"]},
        "proof_request": {"path": "publication/objects/" + common["proof_request_sha256"][7:],
                          "sha256": common["proof_request_sha256"]},
        "endpoint_report": endpoint, "regime_root": regime,
        "fixture": document("fixture.json", {
            "format": replay.PREFIX + "-fixture/1", "task_id": replay.TASK, "context": context,
            "claims": claims, "originals": originals, "required_upstream_tasks": list(replay.UPSTREAM),
        }),
        "proof_environment": ref("proof-environment.json", environment_bytes),
        "import_inventory": ref("import-inventory.json", imports_bytes),
    }
    upstream = {task: {role: ref(f"upstream/{task}/{role}", f"development {task} {role}\n".encode())
                       for role in replay._UPSTREAM_PINS} for task in replay.UPSTREAM}
    request = {
        "format": replay.REQUEST, "task_id": replay.TASK, "context": context, "geolean_revision": revision,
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
