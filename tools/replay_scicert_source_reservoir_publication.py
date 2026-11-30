#!/usr/bin/env python3
"""Reconstruct a host-approved Source-to-Reservoir publication in GeoLean."""

import argparse
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.proof_environment import MAX_MANIFEST, ProofEnvironment
from tools.approved_publication_replay import compile_approved, read_original
from tools.render_source_reservoir_original_charge import LINK, MAP, NAMESPACE, PROOF_REQUEST, PUBLISHED
from tools.render_source_reservoir_original_charge import select_replay_files
from tools.render_source_reservoir_well_release_fixture import MODULE as WELL_MODULE, ROLES as WELL_ROLES
from tools.render_source_reservoir_well_release_fixture import render_release_sources
from tools.render_time_geology_receiver_input import MAX_GENERATED, _open_directory, _pin

TASK = "GL-L-SOURCE-TO-RESERVOIR-HANDOFF"
REQUEST = "geolean-source-reservoir-replay-approval/1"
IMPORTS = "geolean-source-reservoir-imports/1"
REPORT = "geolean-source-reservoir-local-replay/1"
LINK_MODULE = "SourceReservoirCandidateInput"
WELL_NAMESPACE = "SourceReservoirCandidateWellInput"
UPSTREAM = ("GL-W43-PIL01", "GL-W44-PIL01")
SCIENTIFIC = {
    "finite_charge": f"{NAMESPACE}.checkedOriginalCharge",
    "fitted_events": f"{NAMESPACE}.checkedFittedEvents",
    "kinetic_charge": f"{NAMESPACE}.checkedKineticCharge",
    "inherited_material": f"{NAMESPACE}.checkedInheritedMaterial",
    "present_geometry": f"{NAMESPACE}.checkedPresentGeometry",
    "component_retention": f"{NAMESPACE}.checkedPresentRetention",
    "whole_well_forecast": f"{NAMESPACE}.checkedWholeWellForecast",
    "calibrated_release": f"{WELL_NAMESPACE}.checkedCalibratedWell",
    "composed_link": f"{LINK_MODULE}.checkedSourceToReservoir",
}
LEMMA_AUDITS = (
    "GeoLean.Coupling.SourceReservoirOriginalCharge.allocation_conserves",
    "GeoLean.Coupling.SourceReservoirKinetics.rounds_outward",
    "GeoLean.Coupling.TimeGeologyMaterialLaw.inherited_exact",
    "GeoLean.Coupling.TimeGeologyMaterialLaw.continuation_exact",
    "GeoLean.Coupling.SourceReservoirPresent.component_conserves",
)
CLAIMS = (
    f"(GeoLean.Coupling.SourceReservoirOriginalCharge.replay {NAMESPACE}.selected).isSome = true",
    f"{NAMESPACE}.fittedCharge.isSome = true",
    f"{NAMESPACE}.kineticCharge.isSome = true",
    f"{NAMESPACE}.inherited.isSome = true",
    f"{NAMESPACE}.presentGeometry.isSome = true",
    f"{NAMESPACE}.presentRetention.isSome = true",
    f"{NAMESPACE}.wellForecast.isSome = true",
    f"{WELL_NAMESPACE}.result.isSome = true",
)
PREMISES = (
    "The independent host approved the original native endpoints and authenticated the prospective well release under current trust.",
    "W43 and W44 selected originals are the independent prerequisite handoffs on the same approved support.",
    "Physical correspondence, adequacy of measurement and model assumptions, field qualification, and extrapolation authority remain open.",
)
LIMITS = Limits(bytes=4_194_304, depth=40, nodes=250_000, string_chars=8192)
MAX_ORIGINAL = 64 * 1024 * 1024
MAX_PAYLOAD_BYTES = 64 * 1024 * 1024
CODE = "SOURCE_RESERVOIR_CANDIDATE_REPLAY"


def _keys(value, keys, diagnostic):
    require(type(value) is dict and value.keys() == set(keys), CODE + diagnostic)
    return value


def _document(raw, diagnostic):
    value = decode(raw, LIMITS)
    require(type(value) is dict and canonical(value, LIMITS) == raw, CODE + diagnostic)
    return value


def _load(path, pin, limit=LIMITS.bytes):
    raw = read_original(path, limit, CODE + "_INPUT")
    require(raw_digest(raw) == _pin(pin), CODE + "_INPUT", str(path))
    return raw


def _selection(raw):
    fields = ("format", "task_id", "publication_sha256", "proof_request_sha256", "map_sha256", "candidate",
              "geolean_revision", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256",
              "upstream", "endpoints", "well_originals", "trust_snapshot_sha256")
    selected = _keys(_document(raw, "_APPROVAL"), fields, "_APPROVAL")
    require((selected["format"], selected["task_id"], selected["proof_request_sha256"], selected["map_sha256"]) ==
            (REQUEST, TASK, PROOF_REQUEST, MAP), CODE + "_APPROVAL")
    candidate = _keys(selected["candidate"], ("source_digest", "build_digest", "registry_digest"), "_APPROVAL")
    for pin in (*candidate.values(), *(selected[key] for key in (
            "publication_sha256", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256",
            "trust_snapshot_sha256"))):
        _pin(pin)
    require(type(selected["geolean_revision"]) is str and re.fullmatch(r"[a-f0-9]{40}", selected["geolean_revision"]),
            CODE + "_REVISION")
    upstream = _keys(selected["upstream"], UPSTREAM, "_UPSTREAM")
    for proof in upstream.values():
        for pin in _keys(proof, ("handoff_sha256", "proof_root_sha256"), "_UPSTREAM").values():
            _pin(pin)
    well = _keys(selected["well_originals"], WELL_ROLES, "_WELL_SELECTION")
    require(len({_pin(pin) for pin in well.values()}) == len(well), CODE + "_WELL_ALIAS")
    require(type(selected["endpoints"]) is dict and len(selected["endpoints"]) == 8, CODE + "_ENDPOINTS")
    for row in selected["endpoints"].values():
        for pin in _keys(row, ("scope_sha256", "result_sha256", "graph_sha256", "charter_sha256"),
                         "_ENDPOINTS").values():
            _pin(pin)
    return selected


def _open_upstream(root, approved):
    for task, proof in approved.items():
        for role, pin in proof.items():
            _load(root / "upstream" / task / role, pin, MAX_ORIGINAL)


def _publication(raw, selected):
    finite = _document(raw, "_PUBLICATION")
    require((finite["format"], finite["publication_task"], finite["status"], finite["link_id"]) ==
            ("scicert-source-reservoir-geolean-publication/1", LINK + "-INPUTS",
             "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN", LINK), CODE + "_PUBLICATION")
    for key in ("candidate", "proof_request_sha256", "map_sha256", "proof_environment_sha256", "trust_snapshot_sha256"):
        require(finite[key] == selected[key], CODE + "_PUBLICATION", key)
    require(finite["geolean_binding"] == {"task": "GL-L-SOURCE-TO-RESERVOIR-BIND-REQUEST", "handoff": TASK,
                                         "intake": "GEOLEAN-IN-L-SOURCE-TO-RESERVOIR"}
            and finite["native_endpoint_originals_published"] is True and finite["adopted_wells_published"] is True
            and finite["candidate_proof_binding_established"] is False and finite["field_qualification_established"] is False
            and finite["conditional_link_status"] in ("OPEN", "REJECTED"), CODE + "_PUBLICATION")
    published = finite["native_endpoint_obligations"]
    require(published.keys() == selected["endpoints"].keys(), CODE + "_ENDPOINTS")
    for task, endpoint in published.items():
        pins = {key: endpoint[key] for key in ("scope_sha256", "result_sha256", "graph_sha256")}
        pins["charter_sha256"] = endpoint["adoption"]["charter_sha256"]
        require(endpoint["status"] == "NATIVE_REPLAYED" and pins == selected["endpoints"][task],
                CODE + "_ENDPOINTS", task)
    well = _keys(finite["well"], (
        "well_protocol_sha256", "measurement_method_sha256", "source_partition_sha256", "release_sha256",
        "observation_sha256", "worksheet_sha256", "review_sha256", "status",
        *(key + suffix for key in ("protocol", "forecast", "release")
          for suffix in ("_attestation_sha256", "_attested_at")),
    ), "_WELL_SELECTION")
    selected_well = selected["well_originals"]
    role_keys = {"well":"well_protocol_sha256", "method":"measurement_method_sha256",
                 "partition":"source_partition_sha256", **{name:name + "_sha256" for name in
                 ("release", "observation", "worksheet", "review")}}
    require(all(selected_well[role] == well[key] for role, key in role_keys.items())
            and well["well_protocol_sha256"] == finite["roles"]["well_protocol_sha256"]
            and well["status"] == finite["conditional_link_status"], CODE + "_WELL_SELECTION")
    instants = [well[key + "_attested_at"] for key in ("protocol", "forecast", "release")]
    attestations = [_pin(well[key + "_attestation_sha256"]) for key in ("protocol", "forecast", "release")]
    require(all(type(instant) is int for instant in instants)
            and 0 <= instants[0] < instants[1] < instants[2] < 2**63, CODE + "_WELL_CLOCK")
    restricted = set(selected_well.values()) | set(attestations)
    closure = {_pin(pin) for pin in finite["transfer"]["original_sha256s"]}
    all_pins = closure | {finite["transfer"][key] for key in ("request_sha256", "result_sha256")} | {MAP, PROOF_REQUEST}
    require(len(restricted) == len(selected_well) + 3 and restricted.isdisjoint(all_pins), CODE + "_WELL_ALIAS")
    require(restricted.union(all_pins) <= finite["files"].keys(), CODE + "_INVENTORY")
    return finite, attestations, instants


class _ReleaseReader:
    """Open only measured files and reject inode aliases before reading protected bytes."""

    def __init__(self, objects, protected, inventory):
        self.inventory = inventory
        self.protected = {pin: self._identity(os.stat(pin[7:], dir_fd=objects, follow_symlinks=False))
                          for pin in protected}
        require(len(set(self.protected.values())) == len(protected), CODE + "_FILE_ALIAS")
        self.total = 0
        self.cache = {}
        self.released = False

    @staticmethod
    def _identity(info):
        require(stat.S_ISREG(info.st_mode), CODE + "_FILE_TYPE")
        return info.st_dev, info.st_ino

    def read(self, objects, name, pin, size=None):
        require(name == _pin(pin)[7:], CODE + "_INVENTORY")
        ref = _keys(self.inventory[pin], ("path", "sha256", "bytes"), "_INVENTORY")
        expected = ref["bytes"]
        require(ref["path"] == "objects/" + name and ref["sha256"] == pin and type(expected) is int
                and 0 < expected <= LIMITS.bytes and (size is None or expected == size), CODE + "_INVENTORY")
        require(pin not in self.protected or self.released, CODE + "_PROTECTED")
        if pin in self.cache:
            return self.cache[pin]
        require(self.total + expected <= MAX_PAYLOAD_BYTES, CODE + "_BOUNDS")
        fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=objects)
        with os.fdopen(fd, "rb") as stream:
            info = os.fstat(stream.fileno())
            identity = self._identity(info)
            if pin in self.protected:
                require(identity == self.protected[pin], CODE + "_FILE_ALIAS")
            else:
                require(identity not in self.protected.values(), CODE + "_FILE_ALIAS")
            require(info.st_size == expected, CODE + "_INVENTORY")
            raw = stream.read(expected + 1)
        require(len(raw) == expected and raw_digest(raw) == pin, CODE + "_IDENTITY")
        self.total += expected
        self.cache[pin] = raw
        return raw

    def release(self):
        self.released = True


def _bind_endpoints(finite, objects, reader):
    """Bind the exact published native results and selected adopted graph identities."""
    def document(pin):
        return _document(reader.read(objects, _pin(pin)[7:], pin), "_ENDPOINT")
    for task, row in finite["native_endpoint_obligations"].items():
        scope = document(row["scope_sha256"])
        result = document(row["result_sha256"])
        require((scope["format"], scope["candidate"], scope["case_id"], scope["regime_cell"], scope["graph_sha256"]) ==
                ("scicert-pilot-native-graph-scope/1", finite["candidate"], row["case_id"], row["regime_cell"],
                 row["graph_sha256"])
                and result["format"] == "scicert-pilot-native-graph-result/1" and result["scope"] == scope
                and result["scope_sha256"] == row["scope_sha256"] and result["trust_snapshot"] == finite["trust_snapshot_sha256"]
                and result["graph"]["graph_sha256"] == row["graph_sha256"]
                and result["graph"]["kernel_checked"] is True and result["graph"]["host_fallback_used"] is False
                and result["all_selected_dependencies_replayed"] is True, CODE + "_ENDPOINT", task)
        reader.read(objects, _pin(row["graph_sha256"])[7:], row["graph_sha256"])
        adoption = row["adoption"]
        reader.read(objects, _pin(adoption["charter_sha256"])[7:], adoption["charter_sha256"])


def _bind_well_summary(finite, raw_review):
    review = _document(raw_review, "_WELL_REVIEW")
    well = finite["well"]
    summary = {key: value for key, value in well.items() if key != "review_sha256"}
    require(all(review[key] == value for key, value in summary.items())
            and review["finite_report_sha256"] == finite["transfer"]["result_sha256"]
            and review["trust_snapshot_sha256"] == finite["trust_snapshot_sha256"]
            and review["well_observation_origin_authenticated"] is True
            and review["original_field_worksheet_reconstruction_established"] is True
            and review["field_qualification_established"] is False, CODE + "_WELL_REVIEW")
    return review


def _bind_release_attestations(finite, objects, reader, well, attestations, instants):
    """Check certified custody originals against the selected release before opening it."""
    request = finite["transfer"]["request_sha256"]
    protocol = finite["roles"]["transfer_protocol_sha256"]
    well_pin = finite["well"]["well_protocol_sha256"]
    release = finite["well"]["release_sha256"]
    pins = {request, protocol, well_pin, release, *attestations}
    signers = (well["domain_reviewer"], well["forecast_reviewer"], well["well_custodian"])
    require(len(set(signers)) == 3 and all(type(signer) is str and signer for signer in signers),
            CODE + "_WELL_AUTHORITY")
    prefix = "scicert-source-reservoir-"
    for pin, instant, subject, signer, purpose, body in zip(
        attestations, instants, (protocol, request, release), signers, ("review", "review", "origin"),
        ({"format": prefix + "well-protocol-statement/1", "protocol_sha256": protocol, "well_protocol_sha256": well_pin},
         {"format": prefix + "forecast-commitment/1", "request_sha256": request},
         {"format": prefix + "well-release-statement/1", "release_sha256": release, "request_sha256": request}),
        strict=True,
    ):
        raw = reader.read(objects, pin[7:], pin)
        envelope = _keys(_document(raw, "_WELL_AUTHORITY"),
                         ("subject", "purpose", "signer_id", "issued_at", "payload", "signature"), "_WELL_AUTHORITY")
        require((envelope["subject"], envelope["purpose"], envelope["signer_id"], envelope["issued_at"]) ==
                (subject, purpose, signer, instant), CODE + "_WELL_AUTHORITY")
        payload = canonical(body, LIMITS)
        material = (("payload", "application/json", len(payload)), ("signature", "application/octet-stream", 64))
        for role, mime, size in material:
            ref = _keys(envelope[role], ("sha256", "bytes", "media_type"), "_WELL_AUTHORITY")
            pinned = _pin(ref["sha256"])
            require(pinned not in pins and ref["media_type"] == mime and type(ref["bytes"]) is int
                    and ref["bytes"] == size, CODE + "_WELL_AUTHORITY")
            pins.add(pinned)
            original = reader.read(objects, pinned[7:], pinned, size)
            require(role == "signature" or original == payload, CODE + "_WELL_AUTHORITY")


def compose_source(finite_source, release_source):
    # Compose through the prior declarations and one common selected original.
    prefix = f"import Proof\nimport {WELL_MODULE}\n".encode()
    require(release_source.startswith(prefix), CODE + "_SOURCE")
    charge_and_well = f"import {WELL_MODULE}\n".encode() + finite_source + release_source[len(prefix):]
    terms = ", ".join(list(SCIENTIFIC.values())[:-1])
    combined = f"""
namespace {LINK_MODULE}
theorem checkedSourceToReservoir : {' ∧ '.join(CLAIMS)} := ⟨{terms}⟩
#print axioms checkedSourceToReservoir
end {LINK_MODULE}
""".encode()
    source = charge_and_well + combined
    require(len(source) <= MAX_GENERATED, CODE + "_SOURCE_LIMIT")
    return source


def prepare_candidate(root, selected):
    """Reopen the selected archive only after the caller verifies its approval pin."""
    directory = root / "publication"
    publication = selected["publication_sha256"]
    raw = _load(directory / PUBLISHED, publication)
    finite, attestations, instants = _publication(raw, selected)
    _open_upstream(root, selected["upstream"])
    objects = _open_directory(directory / "objects")
    try:
        well = selected["well_originals"]
        protected = {well[role] for role in ("observation", "worksheet", "review")}
        reader = _ReleaseReader(objects, protected, finite["files"])
        staged = select_replay_files(directory, PUBLISHED, publication, well_forecast=True, read_object=reader.read)
        _bind_endpoints(finite, objects, reader)

        def authorize_release(protocol):
            _bind_release_attestations(finite, objects, reader, protocol, attestations, instants)
            reader.release()

        well_staged = render_release_sources(objects, finite, well, attestations, instants,
                                             read_object=reader.read, authorize_release=authorize_release)
        review = _bind_well_summary(finite, well_staged["review.json"])
    finally:
        os.close(objects)
    scoped = {
        "publication_sha256": publication, "proof_request_sha256": PROOF_REQUEST, "map_sha256": MAP,
        "candidate": finite["candidate"], "source_revision": finite["source_revision"],
        "trust_snapshot_sha256": finite["trust_snapshot_sha256"],
        "transfer_request_sha256": finite["transfer"]["request_sha256"],
        "transfer_result_sha256": finite["transfer"]["result_sha256"],
        "well_release_sha256": well["release"], "well_review_sha256": well["review"],
        "conditional_link_status": review["status"],
        "well_decisions": {name: row["decision"] for name, row in review["endpoints"].items()},
        "endpoints": selected["endpoints"],
    }
    return compose_source(staged["Proof.lean"], well_staged["Well.lean"]), scoped


def replay(request, approval_pin, output, environment_root):
    """Retain fresh proof, compiler audit and original-bound replay statements."""
    deadline = monotonic() + 420
    request = Path(request)
    request = request.parent.resolve(strict=True) / request.name
    raw = _load(request, approval_pin)
    selected = _selection(raw)
    root = request.parent
    environment = Path(environment_root).resolve(strict=True)
    output = Path(output)
    output = output.parent.resolve(strict=True) / output.name
    require(output.resolve(strict=True) == output and output.is_dir() and not any(output.iterdir())
            and not output.is_relative_to(environment) and not output.is_relative_to(root / "publication"),
            CODE + "_OUTPUT")
    paths = {"proof_environment": root / "proof-environment.json", "import_inventory": root / "import-inventory.json"}
    _load(paths["proof_environment"], selected["proof_environment_sha256"], MAX_MANIFEST)
    _load(paths["import_inventory"], selected["import_inventory_sha256"])
    configuration = {"compiler_sha256": selected["compiler_sha256"],
                     **{role: {"sha256": selected[role + "_sha256"]} for role in paths},
                     "audit_declarations": (*SCIENTIFIC.values(), *LEMMA_AUDITS)}
    measured = ProofEnvironment(environment, paths["proof_environment"], selected["proof_environment_sha256"])
    compiler = measured.manifest["compiler"]["relative_path"]
    require(measured.manifest["inventory"][compiler]["sha256"] == selected["compiler_sha256"], CODE + "_COMPILER")
    measured.verify(tick=lambda: require(monotonic() < deadline, CODE + "_TIMEOUT"))
    source, context = prepare_candidate(root, selected)
    with TemporaryDirectory(prefix=".reservoir-replay-", dir=output.parent) as scratch:
        scratch = Path(scratch)
        path = scratch / "Proof.lean"
        path.write_bytes(source)
        proof, log = compile_approved(configuration, paths, environment, path, source, imports_format=IMPORTS,
                                      deadline=deadline, diagnostic=CODE)
        require(_load(request, approval_pin) == raw and prepare_candidate(root, selected) == (source, context),
                CODE + "_ORIGINALS_CHANGED")
        observed = audit(log.decode(), SCIENTIFIC.values())
        statements = {}
        for role, declaration in SCIENTIFIC.items():
            statements[role] = canonical({"format": "geolean-source-reservoir-claim/1", "task_id": TASK,
                                          "context": context, "declaration": declaration,
                                          "remaining_premises": list(PREMISES),
                                          "role": role}, LIMITS)
        report = {
            "format": REPORT, "task_id": TASK, "status": "COMPLETED_LOCAL_KERNEL_REPLAY",
            "approval_sha256": approval_pin, "context": context,
            **{key: selected[key] for key in ("geolean_revision", "proof_environment_sha256", "compiler_sha256",
                                              "import_inventory_sha256", "upstream")},
            "field_qualification_established": False,
            "proof_source_sha256": raw_digest(source), "proof_object_sha256": raw_digest(proof),
            "axiom_log_sha256": raw_digest(log),
            "claims": {role: {"declaration": declaration, "statement_sha256": raw_digest(statements[role]),
                              **observed[declaration]} for role, declaration in SCIENTIFIC.items()},
            "remaining_premises": list(PREMISES),
        }
        result = scratch / "result"
        result.mkdir(mode=0o700)
        statement_dir = result / "statements"
        statement_dir.mkdir(mode=0o700)
        for role, statement in statements.items():
            (statement_dir / role).write_bytes(statement)
        for name, payload in {"proof.lean": source, "proof.olean": proof, "axioms.log": log,
                              "report.json": canonical(report, LIMITS)}.items():
            (result / name).write_bytes(payload)
        require(output.resolve(strict=True) == output and output.is_dir() and not any(output.iterdir()), CODE + "_OUTPUT")
        result.rename(output)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--approval", type=Path, required=True)
    parser.add_argument("--approval-sha256", required=True, help="Digest from the independent host approval.")
    parser.add_argument("--proof-environment", type=Path, required=True)
    parser.add_argument("--output-directory", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        replay(args.approval, args.approval_sha256, args.output_directory, args.proof_environment)
    except (OSError, ValueError, VerificationError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")


if __name__ == "__main__":
    main()
