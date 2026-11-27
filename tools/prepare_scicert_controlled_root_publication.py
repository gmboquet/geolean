#!/usr/bin/env python3
"""Stage exact W48 original publication bytes for the GeoLean root binder."""

import argparse
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.store import ContentStore


FORMAT = "scicert-w48-controlled-study-root-originals/1"
REQUEST_FORMAT = "scicert-w48-controlled-study-root-request/1"
SELECTION_FORMAT = "scicert-w48-controlled-study-root-publication-selection/1"
MARKER = "controlled-root-preparation.json"
PROOF = "SelectedRootRequest.lean"
_CODE = "SCICERT_CONTROLLED_ROOT"
_MANIFEST_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=120_000)
_REQUEST_LIMITS = Limits(bytes=1024 * 1024, depth=24, nodes=100_000)
_ORIGINAL_LIMIT = 64 * 1024 * 1024
_TOTAL_LIMIT = 512 * 1024 * 1024
_SHA256 = re.compile(r"sha256:[0-9a-f]{64}")
_SCOPE = ("candidate", "protocol", "law", "target", "environment", "trust_snapshot")
_BRANCHES = ("solver_fem", "coupled_dynamics", "chronology", "fossil_likelihood", "forward_uq",
             "inverse_uq", "identification", "statistical_coverage")
_BRANCH_FILES = ("request", "proof_source", "proof_object", "receipt")


def _digest(pin):
    return type(pin) is str and _SHA256.fullmatch(pin) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _pin(value, code):
    ref = _fields(value, ("bytes", "sha256"), code)
    require(type(ref["bytes"]) is int and 0 < ref["bytes"] <= _ORIGINAL_LIMIT and _digest(ref["sha256"]), code)
    return ref


def _index(raw):
    return {"bytes": len(raw), "sha256": raw_digest(raw)}


def _scicert_identity(value):
    return raw_digest(b"scicert-core/0.2\0" + canonical(value))


def _inventory(rows, code):
    require(type(rows) is list and 0 < len(rows) <= _MANIFEST_LIMITS.nodes, code)
    result = {}
    for row in rows:
        pin = _pin(row, code)
        require(pin["sha256"] not in result, code)
        result[pin["sha256"]] = pin["bytes"]
    require(list(result) == sorted(result) and sum(result.values()) <= _TOTAL_LIMIT, code)
    return result


def _trust(raw, manifest):
    code = _CODE + "_TRUST"
    original = decode(raw, _MANIFEST_LIMITS)
    require(type(original) is dict and {"as_of", "expires_at", "issuers"} <= original.keys()
            <= {"as_of", "expires_at", "issuers", "withdrawn", "advisories"}, code)
    first, last, now, maximum = original["as_of"], original["expires_at"], manifest["evaluation_time"], manifest["max_age"]
    require(all(type(value) is int for value in (first, last, now, maximum))
            and 0 <= first <= now <= last and 0 <= now - first <= maximum and type(original["issuers"]) is dict, code)
    normalized = {**original}
    for role in ("withdrawn", "advisories"):
        rows = original.get(role, [])
        require(type(rows) is list and all(type(pin) is str for pin in rows), code)
        normalized[role] = sorted(set(rows))
    require(manifest["scope"]["trust_snapshot"] == _scicert_identity(normalized), code)
    return set(normalized["withdrawn"]) | set(normalized["advisories"])


def _selection(raw, manifest):
    code = _CODE + "_SELECTION"
    selected = _fields(decode(raw, _MANIFEST_LIMITS), ("format", "candidate", "scope", "request", "originals"), code)
    require(selected["format"] == SELECTION_FORMAT and selected["candidate"] == manifest["candidate"]
            and selected["scope"] == manifest["scope"], code)
    request_pin = manifest["request"]["sha256"]
    require(type(selected["originals"]) is dict and request_pin not in selected["originals"], code)
    refs = {**selected["originals"], request_pin: selected["request"]}
    for pin, value in refs.items():
        row = _fields(value, ("path", "sha256"), code)
        require(_digest(pin) and row["sha256"] == pin and type(row["path"]) is str and bool(row["path"]), code)
    # Archival reads refer only to the content store, regardless of former producer paths.
    return refs.keys()


def _request(raw, manifest):
    code = _CODE + "_REQUEST"
    request = _fields(decode(raw, _REQUEST_LIMITS),
                      ("format", "scope", "graph", "root", "branches", "inputs", "minimum_coverage"), code)
    require(request["format"] == REQUEST_FORMAT
            and all(request[key] == manifest[key] for key in ("scope", "graph", "root")), code)
    branch_rows = request["branches"]
    require(type(branch_rows) is list and len(branch_rows) == len(_BRANCHES), code)
    for name, row in zip(_BRANCHES, branch_rows, strict=True):
        _fields(row, ("branch", "goal", "upstream", *_BRANCH_FILES), code)
        require(row["branch"] == name, code)
        for role in _BRANCH_FILES:
            _pin(row[role], code)
    require(type(request["inputs"]) is list and bool(request["inputs"]), code)
    roles = set()
    for row in request["inputs"]:
        _fields(row, ("role", "bytes", "sha256"), code)
        _pin({"bytes": row["bytes"], "sha256": row["sha256"]}, code)
        require(type(row["role"]) is str and row["role"] and row["role"] not in roles, code)
        roles.add(row["role"])
    return request


def _graph_attachments(raw, root, restricted):
    code = _CODE + "_GRAPH"
    graph = _fields(decode(raw), ("format", "objects", "roots", "attachments"), code)
    require(graph["format"] == "scicert-bundle/0.2" and type(graph["roots"]) is list
            and type(graph["objects"]) is list and type(graph["attachments"]) is list, code)
    selector = _fields(root, ("index", "expected"), code)
    index = selector["index"]
    require(type(index) is int and 0 <= index < len(graph["roots"]) and graph["roots"][index] == selector["expected"], code)
    for entry in graph["objects"]:
        fields = _fields(entry, ("digest", "object"), code)
        require(_digest(fields["digest"]) and fields["digest"] not in restricted, code)
    attachments = []
    for row in graph["attachments"]:
        _fields(row, ("bytes", "sha256", "media_type"), code)
        require(type(row["media_type"]) is str and row["media_type"], code)
        attachments.append(_pin({"bytes": row["bytes"], "sha256": row["sha256"]}, code))
    return attachments


def _render(scope):
    values = ", ".join(json.dumps(scope[key]) for key in _SCOPE)
    return f'''import GeoLean.Proof.ControlledStudyRootIntake

namespace GeoLean.SelectedW48RootRequest

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Proof.ControlledStudy (Branch Handoff Scope)
open GeoLean.Proof.ControlledStudyOriginals (BranchFiles Hasher Selection)
open GeoLean.Proof.ControlledStudyCoupledRoot (Inputs RequestProjection)
open GeoLean.Proof.ControlledStudyRootIntake (bindPreparedRequest)
open GeoLean.Proof.ControlledStudyRootWire (interpret requestLimits)

set_option maxRecDepth 80000
set_option maxHeartbeats 60000000

def requestBytes : List UInt8 := (include_str "root-request.json").toUTF8.data.toList
def graphBytes : List UInt8 := (include_str "root-graph.json").toUTF8.data.toList
def expectedScope : Scope := ⟨{values}⟩
def projection := decodeBytes interpret requestBytes requestLimits

def bind (hash : Hasher) (selected : Selection) (branches : Branch → BranchFiles)
    (limits : Limits) (handoffs : List Handoff) (inputs : Inputs) :=
  bindPreparedRequest hash selected ⟨graphBytes, requestBytes, branches⟩ limits handoffs
    expectedScope.protocol inputs

theorem selected_request_document {{result : RequestProjection}} (accepted : projection = some result) :
    ∃ value, Grammar.ByteDocument requestBytes value ∧
      Grammar.Admissible requestLimits requestBytes value ∧ interpret value = some result :=
  GeoLean.Proof.ControlledStudyRootWire.original_document accepted

#eval show IO Unit from do
  match projection with
  | some result =>
    unless result.scope == expectedScope do
      throw (IO.userError "selected root request scope differs")
    IO.println "W48 staged original request decoded under the selected scope"
  | none => throw (IO.userError "selected root request refused")

#print axioms selected_request_document

end GeoLean.SelectedW48RootRequest
'''.encode()


def prepare_publication(raw, *, expected_publication, expected_request, expected_selection, expected_trust, original):
    """Measure the selected publication closure and render the owned wire entry point."""
    code = _CODE + "_MANIFEST"
    selection_pins = (expected_publication, expected_request, expected_selection, expected_trust)
    require(all(map(_digest, selection_pins)) and len(set(selection_pins)) == len(selection_pins)
            and type(raw) is bytes and raw_digest(raw) == expected_publication, code)
    manifest = _fields(decode(raw, _MANIFEST_LIMITS), (
        "format", "request", "scope", "graph", "root", "originals", "formal_binding", "scientific_qualification",
        "candidate", "selection_sha256", "trust_original_sha256", "evaluation_time", "max_age", "authority_originals",
    ), code)
    require(raw == canonical(manifest, _MANIFEST_LIMITS) and manifest["format"] == FORMAT
            and manifest["formal_binding"] == "PENDING" and manifest["scientific_qualification"] == "NOT_ESTABLISHED"
            and manifest["selection_sha256"] == expected_selection and manifest["trust_original_sha256"] == expected_trust,
            code)
    scope = _fields(manifest["scope"], _SCOPE, code)
    candidate = _fields(manifest["candidate"], ("source_digest", "build_digest", "registry_digest"), code)
    require(all(map(_digest, (*scope.values(), *candidate.values())))
            and scope["candidate"] == _scicert_identity(candidate), code)
    request_pin = _pin(manifest["request"], code)
    graph_pin = _pin(manifest["graph"], code)
    require(request_pin["sha256"] == expected_request and request_pin["bytes"] <= _REQUEST_LIMITS.bytes, code)
    roles = _inventory(manifest["originals"], code)
    authority = _inventory(manifest["authority_originals"], code)
    require(set(authority) == {expected_selection, expected_trust}
            and all(size <= _MANIFEST_LIMITS.bytes for size in authority.values())
            and roles.keys().isdisjoint({*authority, expected_publication})
            and roles.get(expected_request) == request_pin["bytes"] and roles.get(graph_pin["sha256"]) == graph_pin["bytes"],
            code)
    retained = {expected_publication: raw}

    def take(pin, size):
        if pin not in retained:
            try:
                contents = original(pin, size)
            except (KeyError, OSError) as error:
                raise VerificationError(_CODE + "_ORIGINAL", path=pin) from error
            require(type(contents) is bytes and len(contents) == size and raw_digest(contents) == pin,
                    _CODE + "_ORIGINAL", pin)
            retained[pin] = contents
        return retained[pin]

    blocked = _trust(take(expected_trust, authority[expected_trust]), manifest)
    require({*roles, *authority, expected_publication, *scope.values(), *candidate.values()}.isdisjoint(blocked),
            _CODE + "_RESTRICTED")
    refs = _selection(take(expected_selection, authority[expected_selection]), manifest)
    require(refs == roles.keys(), _CODE + "_INVENTORY")
    request_raw = take(expected_request, request_pin["bytes"])
    request = _request(request_raw, manifest)
    graph = take(graph_pin["sha256"], graph_pin["bytes"])
    attachments = _graph_attachments(graph, request["root"], blocked)
    required = {expected_request: request_pin["bytes"]}
    pins = [graph_pin, *attachments,
            *({key: row[key] for key in ("bytes", "sha256")} for row in request["inputs"]),
            *(row[role] for row in request["branches"] for role in _BRANCH_FILES)]
    for pin in pins:
        identifier, size = pin["sha256"], pin["bytes"]
        require(identifier != expected_request and roles.get(identifier) == size, _CODE + "_INVENTORY")
        required[identifier] = size
    require(required == roles, _CODE + "_INVENTORY")
    for pin, size in roles.items():
        take(pin, size)
    science = {row["role"]: row["sha256"] for row in request["inputs"]}
    protocol = decode(retained[scope["protocol"]]) if scope["protocol"] in retained else None
    require(science.get("inverse.protocol") == science.get("statistics.execution") == scope["protocol"]
            and type(protocol) is dict and protocol.get("format") == "scicert-e2e-geoscience-protocol/0.1"
            and type(protocol.get("statistics")) is dict
            and protocol["statistics"].get("minimum_joint_coverage") == request["minimum_coverage"],
            _CODE + "_COVERAGE")
    proof = _render(scope)
    return {
        "format": "geolean-scicert-controlled-root-preparation/1",
        "status": "PREPARED_ORIGINAL_REQUEST_AND_FILES",
        "publication": _index(raw), "request": request_pin, "candidate": candidate, "scope": scope,
        "authority_originals": manifest["authority_originals"], "graph": graph_pin, "root": request["root"],
        "branches": request["branches"], "inputs": request["inputs"], "graph_attachments": attachments,
        "minimum_coverage": request["minimum_coverage"], "generated_source": _index(proof),
        "declarations": ["GeoLean.SelectedW48RootRequest.selected_request_document"],
        "kernel_checked": False, "qualified_branch_proofs": False, "scientific_qualification_established": False,
    }, request_raw, proof, retained


def _read(path, maximum):
    require(path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path, _CODE + "_PATH")
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum, _CODE + "_LENGTH")
    return raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    for item in ("publication", "request", "selection", "trust"):
        parser.add_argument(f"--{item}-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        path = args.publication.absolute()
        attachment = path.parent / "store/attachment"
        require(attachment.is_dir() and attachment.resolve(strict=True) == attachment, _CODE + "_STORE")

        def original(pin, size):
            return _read(attachment / pin[7:9] / pin[9:], size)

        result, request, proof, retained = prepare_publication(
            _read(path, _MANIFEST_LIMITS.bytes), expected_publication=args.publication_sha256,
            expected_request=args.request_sha256, expected_selection=args.selection_sha256,
            expected_trust=args.trust_sha256, original=original,
        )
        destination = args.output.absolute()
        require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT")
        destination.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".controlled-root-", dir=destination.parent) as scratch:
            staged = Path(scratch) / "prepared"
            store = ContentStore(staged / "store")
            for value in retained.values():
                store.put_attachment(value)
            (staged / "root-request.json").write_bytes(request)
            (staged / "root-graph.json").write_bytes(retained[result["graph"]["sha256"]])
            (staged / PROOF).write_bytes(proof)
            (staged / MARKER).write_bytes(canonical(result, _MANIFEST_LIMITS))
            require(not destination.exists() and not destination.is_symlink(), _CODE + "_OUTPUT")
            staged.rename(destination)
        print(result["generated_source"]["sha256"])
        return 0
    except (VerificationError, OSError) as error:
        print(error, file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
