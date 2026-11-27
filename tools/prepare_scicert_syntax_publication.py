#!/usr/bin/env python3
"""Prepare an original-import proof from an independently selected SciCert publication."""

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


PUBLICATION = "scicert-w39-syntax-original-publication/1"
SELECTION = "scicert-w39-syntax-publication-selection/1"
RESULT = "geolean-w39-original-import-preparation/1"
MARKER = "import-source-preparation.json"
RECORD_RESULT = "geolean-w39-original-record-preparation/1"
RECORD_MARKER = "record-source-preparation.json"
_CODE = "SCICERT_W39_SYNTAX"
_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_PARSER_LIMITS = {
    "max_source_bytes": 1_000_000, "max_tokens": 100_000, "max_depth": 64, "max_numeric_digits": 128,
    "max_decimal_exponent": 4096, "max_string_bytes": 65536, "max_declarations": 4096,
}
_REQUEST_ROLES = ("original_source", "case_registration", "language_grammar", "acceptance_findings")
_SELECTED = ("proof_request", "logic_source", "module_lock", "provider_grammar")
_ROLES = {*_REQUEST_ROLES, *_SELECTED, "selection", "positioned_ast", "static_admission"}
_AUTHORITY = {"scientific_execution_established", "native_proof_established", "evidence_roles_authenticated",
              "empirical_qualification_established", "intended_use_approved"}
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_QUALIFIED = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")
_VERSION = re.compile(r"[A-Za-z0-9_.+-]{1,256}")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def _index(raw):
    return {"sha256": raw_digest(raw), "bytes": len(raw)}


def _role_refs(marker):
    code = _CODE + "_ROLES"
    roles = _fields(marker["roles"], _ROLES, code)
    for name, ref in roles.items():
        _fields(ref, ("sha256", "bytes"), code)
        limit = _PARSER_LIMITS["max_source_bytes"] if name in ("original_source", "logic_source") else _LIMITS.bytes
        require(_pin(ref["sha256"]) and type(ref["bytes"]) is int and 0 < ref["bytes"] <= limit, code, name)
    return roles


def _read_roles(roles, original):
    files, stored = {}, {}
    for role, ref in roles.items():
        pin, size = ref["sha256"], ref["bytes"]
        if pin not in stored:
            stored[pin] = original(pin, size)
        raw = stored[pin]
        require(type(raw) is bytes and _index(raw) == ref, _CODE + "_ORIGINAL", role)
        files[role] = raw
    return files, stored


def _request_scope(marker, files):
    code = _CODE + "_REQUEST"
    roles = marker["roles"]
    request = decode(files["proof_request"], _LIMITS)
    require(type(request) is dict and all(request.get(key) == item for key, item in {
        "format": "scicert-formal-proof-request/1", "task_id": "PROOF-REQUEST-W39-LANG01",
        "formal_task": "GL-W39-LANG01", "requested_handoff": "GL-W39-LANG01-HANDOFF",
        "original_publication_task": "W39-LANG01-PUBLISH-INPUTS", "scicert_intake_task": "GEOLEAN-IN-W39-LANG01",
    }.items()), code)
    scope = request.get("candidate")
    require(type(scope) is dict and scope.get("language_version") == "1.0", code)
    identity = _fields(scope.get("input_identities"), (
        *_REQUEST_ROLES, "module", "module_version", "required_import", "original_token_offsets",
    ), code)
    for name in _REQUEST_ROLES:
        ref = _fields(identity[name], ("revision", "path", "bytes", "sha256"), code)
        require(type(ref["bytes"]) is int and roles[name] == {key: ref[key] for key in ("bytes", "sha256")}, code, name)
    require(identity["module"] == "dogfood.relativity" and identity["module_version"] == "1.0"
            and identity["required_import"] == {"module": "scicert.logic", "version": "1.0", "alias": "logic"}, code)
    offsets = _fields(identity["original_token_offsets"],
                      ("import scicert.logic", "record Separation", "claim invariance", "study relativity_check"), code)
    original = files["original_source"]
    require(all(type(offset) is int and 0 <= offset < len(original)
                and original[offset:].startswith(token.encode("ascii")) for token, offset in offsets.items()), code)
    return identity


def _selection_scope(marker, files):
    code = _CODE + "_SELECTION"
    selected = _fields(decode(files["selection"], _LIMITS), ("format", "candidate", "source_commit", *_SELECTED), code)
    require(files["selection"] == canonical(selected, _LIMITS) and selected["format"] == SELECTION
            and selected["candidate"] == marker["candidate"] and selected["source_commit"] == marker["source_commit"], code)
    for role in _SELECTED:
        ref = _fields(selected[role], ("path", "sha256"), code)
        require(ref["sha256"] == marker["roles"][role]["sha256"], code, role)


def _module_material(marker, files, identity):
    code = _CODE + "_LOCK"
    lock = _fields(decode(files["module_lock"], _LIMITS), (
        "format", "root", "modules", "symbols", "linked_ast_sha256",
        "semantic_preservation_proved", "scientific_qualification_established",
    ), code)
    require(lock["format"] == "scicert-v1-local-module-lock/1"
            and lock["semantic_preservation_proved"] is False and lock["scientific_qualification_established"] is False
            and _pin(lock["linked_ast_sha256"]) and type(lock["symbols"]) is list, code)
    resolved = raw_digest(canonical(lock, _LIMITS))
    require(resolved == marker["module_lock_sha256"], code)
    rows = lock["modules"]
    require(type(rows) is list and len(rows) == 2, code)
    provider, owner = rows
    names = ((identity["required_import"]["module"], identity["required_import"]["version"], "logic_source"),
             (identity["module"], identity["module_version"], "original_source"))
    for row, (name, version, role) in zip(rows, names, strict=True):
        _fields(row, ("name", "version", "source_sha256", "source_bytes", "imports"), code)
        require((row["name"], row["version"], row["source_sha256"], row["source_bytes"]) ==
                (name, version, raw_digest(files[role]), len(files[role]))
                and type(row["source_bytes"]) is int, code, role)
    require(lock["root"] == {key: owner[key] for key in ("name", "version", "source_sha256")}
            and provider["imports"] == [] and owner["imports"] == [{
                "namespace": identity["required_import"]["alias"],
                **{key: provider[key] for key in ("name", "version", "source_sha256")},
            }], code)

    admission = decode(files["static_admission"], _LIMITS)
    code = _CODE + "_ADMISSION"
    require(type(admission) is dict and admission.get("format") == "scicert-df01-relativity-admission/1"
            and admission.get("status") == "OPEN" and admission.get("scope") == marker["scope"]
            and admission.get("authority") == marker["authority"]
            and admission.get("required_originals") == marker["required_originals"]
            and admission.get("module_lock") == {"reconstructed": lock, "resolved_sha256": resolved,
                  "selected_original_sha256": raw_digest(files["module_lock"]), "supplied_original_matches": True}, code)
    return rows


def _expected_import(files, owner, identity):
    code = _CODE + "_POSITIONED_IMPORT"
    ast = _fields(decode(files["positioned_ast"], _LIMITS), (
        "language", "name", "version", "source_sha256", "declarations",
    ), code)
    require(ast["language"] == "1.0" and all(ast[key] == owner[key] for key in ("name", "version", "source_sha256"))
            and type(ast["declarations"]) is list and len(ast["declarations"]) >= 2, code)
    require(all(type(row) is dict and type(row.get("kind")) is str for row in ast["declarations"]), code)
    imports = [row for row in ast["declarations"] if row["kind"] == "import"]
    require(len(imports) == 1 and imports[0] == ast["declarations"][0], code)
    item = _fields(imports[0], ("kind", "fields", "span"), code)
    wanted = identity["required_import"]
    require(item["fields"] == {"name": wanted["module"], "version": wanted["version"], "alias": wanted["alias"]}, code)
    span = _fields(item["span"], ("start", "end", "line", "column"), code)
    original = files["original_source"]
    offsets = identity["original_token_offsets"]
    require(all(type(value) is int for value in span.values())
            and span["start"] == offsets["import scicert.logic"]
            and span["start"] < span["end"] <= len(original)
            and span["line"] > 0 and span["column"] > 0
            and original[span["end"] - 1:span["end"]] == b";", code)
    following = ast["declarations"][1]
    require(following.get("kind") == "record" and type(following.get("span")) is dict
            and type(following["span"].get("start")) is int
            and following["span"]["start"] == offsets["record Separation"], code)
    return span, offsets["record Separation"], following


def _literal(value):
    require(type(value) is str and (_QUALIFIED.fullmatch(value) or _VERSION.fullmatch(value)), _CODE + "_IDENTIFIER")
    return json.dumps(value)


def _render(files, rows, span, body_start):
    def node(row):
        fields = {key: row[key] for key in ("name", "version", "source_sha256")}
        module_pin = raw_digest(canonical({"format": "scicert-v1-module-identity/1", "language": "1.0", **fields}, _LIMITS))
        edges = []
        for item in row["imports"]:
            edge = ", ".join(_literal(item[key]) for key in ("namespace", "name", "version"))
            edges.append(f"⟨{edge}, {json.dumps(item['source_sha256'])}, 0⟩")
        prefix = ", ".join(_literal(row[key]) for key in ("name", "version"))
        return (f'⟨{prefix}, "1.0", {json.dumps(row["source_sha256"])}, {json.dumps(module_pin)}, '
                f'{row["source_bytes"]}, [{", ".join(edges)}], []⟩')

    def bytes_value(role):
        return "[" + ", ".join(map(str, files[role])) + "]"

    rendered_rows = ",\n  ".join(map(node, rows))
    edge = rows[1]["imports"][0]
    location = ", ".join(str(span[key]) for key in ("start", "end", "line", "column"))
    return f'''import GeoLean.Language.V1.ImportSource

namespace GeoLean.W39PublishedImports

open GeoLean.Language.V1.Parser GeoLean.Language.V1.ImportSource
open GeoLean.Language.V1.ModulesNative (ModuleNode)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def nodes : List ModuleNode := [
  {rendered_rows}]

private def providerBytes : List UInt8 := {bytes_value("logic_source")}
private def ownerBytes : List UInt8 := {bytes_value("original_source")}

private def imports (value : SourceImports) :
    List (String × String × Option String × Span) :=
  value.declarations.map fun item => (item.name, item.version, item.namespaceAlias.map Prod.fst, item.location)

private def ownerMatches : Bool :=
  match checkOriginalImports defaultLimits ownerBytes nodes 1 with
  | .ok value =>
    imports value == [({_literal(edge["name"])}, {_literal(edge["version"])}, some {_literal(edge["namespace"])},
                       ⟨{location}⟩)] && value.bodyStart == {body_start}
  | .error _ => false

private def providerMatches : Bool :=
  match checkOriginalImports defaultLimits providerBytes nodes 0 with
  | .ok value => value.declarations.isEmpty
  | .error _ => false

theorem original_owner_import : ownerMatches = true := by decide +kernel

theorem original_provider_has_no_imports : providerMatches = true := by decide +kernel

#print axioms original_owner_import
#print axioms original_provider_has_no_imports

end GeoLean.W39PublishedImports
'''.encode("utf-8")


_RECORD_CODE = _CODE + "_POSITIONED_RECORD"


def _record_span(value, source_bytes):
    span = _fields(value, ("start", "end", "line", "column"), _RECORD_CODE)
    require(all(type(item) is int for item in span.values())
            and 0 <= span["start"] < span["end"] <= source_bytes
            and span["line"] > 0 and span["column"] > 0, _RECORD_CODE)
    return span


def _expected_record(record, source_bytes, body_start):
    fields = _fields(record.get("fields"), ("name", "generics", "members"), _RECORD_CODE)
    require(record.get("kind") == "record" and fields["generics"] == []
            and type(fields["members"]) is list, _RECORD_CODE)
    span = _record_span(record.get("span"), source_bytes)
    require(span["start"] == body_start, _RECORD_CODE)
    members = []
    for member in fields["members"]:
        _fields(member, ("kind", "fields", "span"), _RECORD_CODE)
        raw_field = _fields(member["fields"], ("name", "type"), _RECORD_CODE)
        raw_type = _fields(raw_field["type"], ("kind", "fields", "span"), _RECORD_CODE)
        annotation = _fields(raw_type["fields"], ("name", "args"), _RECORD_CODE)
        require(member["kind"] == "parameter" and raw_type["kind"] == "type" and annotation["args"] == [],
                _RECORD_CODE)
        members.append({
            "name": raw_field["name"], "span": _record_span(member["span"], source_bytes),
            "type": {"name": annotation["name"], "span": _record_span(raw_type["span"], source_bytes)},
        })
    return {"name": fields["name"], "span": span, "members": members}


def _render_record(original, record):
    def name(value):
        require(type(value) is str and _QUALIFIED.fullmatch(value) and "." not in value, _RECORD_CODE)
        return json.dumps(value)

    def span(view):
        return "⟨" + ", ".join(str(view[key]) for key in ("start", "end", "line", "column")) + "⟩"

    fields = []
    for field in record["members"]:
        annotation = field["type"]
        fields.append(f'⟨{span(field["span"])}, {name(field["name"])}, '
                      f'.primitive {span(annotation["span"])} {name(annotation["name"])}⟩')
    return f'''import GeoLean.Language.V1.RecordSource

namespace GeoLean.W39PublishedRecord

open GeoLean.Language.V1.Parser GeoLean.Language.V1.RecordSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 := [{", ".join(map(str, original))}]

private def expected : PositionedRecord :=
  ⟨{span(record["span"])}, {name(record["name"])}, [{", ".join(fields)}]⟩

theorem original_first_record : checkOriginalFirstRecord defaultLimits original expected = true := by
  decide +kernel

#print axioms original_first_record

end GeoLean.W39PublishedRecord
'''.encode("utf-8")


def prepare_publication(raw, *, expected_publication, expected_request, original, first_record=False):
    """Select the original publication and prepare its import or first-record proof."""
    code = _CODE + "_PUBLICATION"
    require(type(raw) is bytes and raw_digest(raw) == expected_publication and _pin(expected_request)
            and expected_publication != expected_request, code)
    marker = _fields(decode(raw, _LIMITS), (
        "format", "status", "candidate", "source_commit", "request_task", "formal_handoff", "roles",
        "parser_limits", "module_lock_sha256", "scope", "authority", "required_originals",
    ), code)
    candidate = _fields(marker["candidate"], ("source_digest", "build_digest", "registry_digest"), code)
    authority = _fields(marker["authority"], _AUTHORITY, code)
    require(raw == canonical(marker, _LIMITS) and marker["format"] == PUBLICATION
            and marker["status"] == "SCOPED_FRONT_END_ORIGINALS_PREPARED"
            and marker["request_task"] == "PROOF-REQUEST-W39-LANG01" and marker["formal_handoff"] == "GL-W39-LANG01-HANDOFF"
            and marker["scope"] == "SOURCE_BOUND_STATIC_TYPING" and all(value is False for value in authority.values())
            and marker["parser_limits"] == _PARSER_LIMITS and all(map(_pin, candidate.values()))
            and type(marker["source_commit"]) is str and re.fullmatch(r"[0-9a-f]{40}", marker["source_commit"]), code)
    roles = _role_refs(marker)
    require(roles["proof_request"]["sha256"] == expected_request, _CODE + "_REQUEST")
    files, stored = _read_roles(roles, original)
    identity = _request_scope(marker, files)
    _selection_scope(marker, files)
    rows = _module_material(marker, files, identity)
    span, body_start, first = _expected_import(files, rows[1], identity)
    if first_record:
        record = _expected_record(first, len(files["original_source"]), body_start)
        source = _render_record(files["original_source"], record)
        scoped = {"format": RECORD_RESULT, "status": "PREPARED_RECORD_SOURCE_PROOF",
                  "expected_first_record": record,
                  "declarations": ["GeoLean.W39PublishedRecord.original_first_record"]}
    else:
        source = _render(files, rows, span, body_start)
        scoped = {"format": RESULT, "status": "PREPARED_IMPORT_SOURCE_PROOF",
                  "root_owner": 1, "provider_owner": 0, "expected_import_span": span,
                  "declarations": ["GeoLean.W39PublishedImports.original_owner_import",
                                   "GeoLean.W39PublishedImports.original_provider_has_no_imports"]}
    result = {
        **scoped,
        "candidate": candidate, "source_commit": marker["source_commit"],
        "publication_sha256": expected_publication, "proof_request_sha256": expected_request,
        "roles": roles, "resolved_module_lock_sha256": marker["module_lock_sha256"],
        "generated_source": _index(source),
        "host_sha256_measurement_premise": True, "kernel_checked": False, "full_syntax_and_type_proof_established": False,
        "full_module_lock_linking_established": False, "scientific_qualification_established": False,
    }
    return result, source, {**stored, expected_publication: raw}


def _read_file(path, size):
    require(path.is_file() and path.resolve(strict=True) == path, _CODE + "_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(size + 1)
    require(0 < len(raw) <= size, _CODE + "_ORIGINAL_LIMIT", path.name)
    return raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--first-record", action="store_true", help="prepare the original first record proof")
    args = parser.parse_args(argv)
    try:
        publication = args.publication.absolute()
        directory = publication.parent / "store/attachment"
        require(directory.is_dir() and directory.resolve(strict=True) == directory, _CODE + "_STORE")

        def original(pin, size):
            return _read_file(directory / pin[7:9] / pin[9:], size)

        result, source, originals = prepare_publication(
            _read_file(publication, _LIMITS.bytes), expected_publication=args.publication_sha256,
            expected_request=args.request_sha256, original=original, first_record=args.first_record,
        )
        marker = canonical(result, _LIMITS)
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".w39-imports-", dir=output.parent) as temporary:
            staged = Path(temporary) / "prepared"
            store = ContentStore(staged / "store")
            for content in originals.values():
                store.put_attachment(content)
            (staged / ("RecordInput.lean" if args.first_record else "Input.lean")).write_bytes(source)
            (staged / (RECORD_MARKER if args.first_record else MARKER)).write_bytes(marker)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
            staged.rename(output)
    except (OSError, VerificationError, ValueError, TypeError, KeyError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    print(raw_digest(marker))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
