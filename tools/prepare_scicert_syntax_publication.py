#!/usr/bin/env python3
"""Prepare an original-import proof from an independently selected SciCert publication."""

import argparse
import ast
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
LINKED_PUBLICATION = "scicert-w39-syntax-original-publication/2"
OBSERVED_SCHEMA_PUBLICATION = "scicert-w39-protocol-schema-publication/2"
SELECTION = "scicert-w39-syntax-publication-selection/1"
RESULT = "geolean-w39-original-import-preparation/1"
MARKER = "import-source-preparation.json"
RECORD_RESULT = "geolean-w39-original-record-preparation/1"
RECORD_MARKER = "record-source-preparation.json"
FUNCTION_RESULT = "geolean-w39-original-function-header-preparation/1"
FUNCTION_MARKER = "function-header-preparation.json"
BODY_RESULT = "geolean-w39-original-function-body-preparation/1"
BODY_MARKER = "function-body-preparation.json"
SECOND_RESULT = "geolean-w39-original-second-function-preparation/1"
SECOND_MARKER = "second-function-preparation.json"
TYPED_LET_RESULT = "geolean-w39-original-first-typed-let-preparation/1"
TYPED_LET_MARKER = "first-typed-let-preparation.json"
CALL_LET_RESULT = "geolean-w39-original-call-let-preparation/1"
CALL_LET_MARKER = "call-let-preparation.json"
EQUALITY_LET_RESULT = "geolean-w39-original-equality-let-preparation/1"
EQUALITY_LET_MARKER = "equality-let-preparation.json"
CONJUNCTION_LET_RESULT = "geolean-w39-original-conjunction-let-preparation/1"
CONJUNCTION_LET_MARKER = "conjunction-let-preparation.json"
EVIDENCE_INPUTS_RESULT = "geolean-w39-original-evidence-inputs-preparation/1"
EVIDENCE_INPUTS_MARKER = "evidence-inputs-preparation.json"
CLAIM_RESULT = "geolean-w39-original-claim-preparation/1"
CLAIM_MARKER = "claim-preparation.json"
STUDY_RESULT = "geolean-w39-original-study-preparation/1"
STUDY_MARKER = "study-preparation.json"
PROVIDER_ENUM_RESULT = "geolean-w39-original-provider-enum-preparation/1"
PROVIDER_ENUM_MARKER = "provider-enum-preparation.json"
PROVIDER_RECORDS_RESULT = "geolean-w39-original-provider-records-preparation/1"
PROVIDER_RECORDS_MARKER = "provider-records-preparation.json"
PROVIDER_FUNCTIONS_RESULT = "geolean-w39-original-provider-functions-preparation/1"
PROVIDER_FUNCTIONS_MARKER = "provider-functions-preparation.json"
PROVIDER_LINKS_RESULT = "geolean-w39-provider-claim-links-preparation/1"
PROVIDER_LINKS_MARKER = "provider-claim-links-preparation.json"
SYMBOL_LOCK_RESULT = "geolean-w39-symbol-lock-preparation/1"
SYMBOL_LOCK_MARKER = "symbol-lock-preparation.json"
LINKED_CLAIM_RESULT = "geolean-w39-linked-claim-preparation/1"
LINKED_CLAIM_MARKER = "linked-claim-preparation.json"
LINKED_PROVIDER_RESULT = "geolean-w39-linked-provider-preparation/1"
LINKED_PROVIDER_MARKER = "linked-provider-preparation.json"
LINKED_TREE_RESULT = "geolean-w39-linked-tree-preparation/1"
LINKED_TREE_MARKER = "linked-tree-preparation.json"
PROVIDER_TYPES_RESULT = "geolean-w39-provider-types-preparation/1"
PROVIDER_TYPES_MARKER = "provider-types-preparation.json"
OWNER_FUNCTION_TYPES_RESULT = "geolean-w39-owner-function-types-preparation/1"
OWNER_FUNCTION_TYPES_MARKER = "owner-function-types-preparation.json"
OWNER_BINDING_TYPES_RESULT = "geolean-w39-owner-binding-types-preparation/1"
OWNER_BINDING_TYPES_MARKER = "owner-binding-types-preparation.json"
CLAIM_ROLE_TYPES_RESULT = "geolean-w39-claim-role-types-preparation/1"
CLAIM_ROLE_TYPES_MARKER = "claim-role-types-preparation.json"
STATEMENT_TYPES_RESULT = "geolean-w39-imported-statement-types-preparation/1"
STATEMENT_TYPES_MARKER = "imported-statement-types-preparation.json"
STUDY_TYPES_RESULT = "geolean-w39-study-property-types-preparation/1"
STUDY_TYPES_MARKER = "study-property-types-preparation.json"
LINKED_TYPES_RESULT = "geolean-w39-linked-types-preparation/1"
LINKED_TYPES_MARKER = "linked-types-preparation.json"
_CODE = "SCICERT_W39_SYNTAX"
_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_PARSER_LIMITS = {
    "max_source_bytes": 1_000_000, "max_tokens": 100_000, "max_depth": 64, "max_numeric_digits": 128,
    "max_decimal_exponent": 4096, "max_string_bytes": 65536, "max_declarations": 4096,
}
_REQUEST_ROLES = ("original_source", "case_registration", "language_grammar", "acceptance_findings")
_SELECTED = ("proof_request", "logic_source", "module_lock", "provider_grammar")
_ROLES = {*_REQUEST_ROLES, *_SELECTED, "selection", "positioned_ast", "static_admission"}
_LINK_PROJECTION_ROLES = {"provider_positioned_ast", "linked_positioned_ast"}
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
    expected = _ROLES | _LINK_PROJECTION_ROLES if marker["format"] == LINKED_PUBLICATION else _ROLES
    roles = _fields(marker["roles"], expected, code)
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
    return rows, lock


def _check_positioned_module(raw, module, maximum_span, code):
    ast = _fields(decode(raw, _LIMITS), (
        "language", "name", "version", "source_sha256", "declarations",
    ), code)
    declarations = ast["declarations"]
    require(raw == canonical(ast, _LIMITS) and ast["language"] == "1.0"
            and all(ast[key] == module[key] for key in ("name", "version", "source_sha256"))
            and type(declarations) is list and declarations, code)
    for node in declarations:
        _fields(node, ("kind", "fields", "span"), code)
        fields = node["fields"]
        require(type(node["kind"]) is str and node["kind"] and node["kind"] != "import"
                and type(fields) is dict and type(fields.get("name")) is str and fields["name"], code)
        _source_span(node["span"], maximum_span, code)
    return ast


def _check_link_projections(files, rows, lock):
    provider, owner = rows
    linked = files["linked_positioned_ast"]
    linked_code = _CODE + "_LINKED_AST"
    require(raw_digest(linked) == lock["linked_ast_sha256"], linked_code)
    provider_ast = _check_positioned_module(files["provider_positioned_ast"], provider, provider["source_bytes"],
                                          _CODE + "_PROVIDER_AST")
    # Linked declarations retain spans from both original modules.
    maximum_span = max(provider["source_bytes"], owner["source_bytes"])
    return provider_ast, _check_positioned_module(linked, owner, maximum_span, linked_code)


def _expected_import(files, owner, identity, *, require_canonical=False):
    code = _CODE + "_POSITIONED_IMPORT"
    ast = _fields(decode(files["positioned_ast"], _LIMITS), (
        "language", "name", "version", "source_sha256", "declarations",
    ), code)
    require(ast["language"] == "1.0" and all(ast[key] == owner[key] for key in ("name", "version", "source_sha256"))
            and type(ast["declarations"]) is list and len(ast["declarations"]) >= 2, code)
    if require_canonical:
        require(files["positioned_ast"] == canonical(ast, _LIMITS), _LINKED_TREE_CODE)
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
    return span, offsets["record Separation"], ast["declarations"][1:]


def _literal(value):
    require(type(value) is str and (_QUALIFIED.fullmatch(value) or _VERSION.fullmatch(value)), _CODE + "_IDENTIFIER")
    return json.dumps(value)


def _module_node_term(row, symbols=()):
    fields = {key: row[key] for key in ("name", "version", "source_sha256")}
    module_pin = raw_digest(canonical({"format": "scicert-v1-module-identity/1", "language": "1.0", **fields}, _LIMITS))
    edges = []
    for item in row["imports"]:
        edge = ", ".join(_literal(item[key]) for key in ("namespace", "name", "version"))
        edges.append(f"⟨{edge}, {json.dumps(item['source_sha256'])}, 0⟩")
    prefix = ", ".join(_literal(row[key]) for key in ("name", "version"))
    return (f'⟨{prefix}, "1.0", {json.dumps(row["source_sha256"])}, {json.dumps(module_pin)}, '
            f'{row["source_bytes"]}, [{", ".join(edges)}], [{", ".join(symbols)}]⟩')


def _render(files, rows, span, body_start):
    def bytes_value(role):
        return "[" + ", ".join(map(str, files[role])) + "]"

    rendered_rows = ",\n  ".join(map(_module_node_term, rows))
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
_FUNCTION_CODE = _CODE + "_POSITIONED_FUNCTION_HEADER"
_BODY_CODE = _CODE + "_POSITIONED_FUNCTION_BODY"
_SECOND_CODE = _CODE + "_POSITIONED_SECOND_FUNCTION"
_TYPED_LET_CODE = _CODE + "_POSITIONED_FIRST_TYPED_LET"
_CALL_LET_CODE = _CODE + "_POSITIONED_CALL_LET"
_EQUALITY_LET_CODE = _CODE + "_POSITIONED_EQUALITY_LET"
_CONJUNCTION_LET_CODE = _CODE + "_POSITIONED_CONJUNCTION_LET"
_EVIDENCE_INPUTS_CODE = _CODE + "_POSITIONED_EVIDENCE_INPUTS"
_CLAIM_CODE = _CODE + "_POSITIONED_CLAIM"
_STUDY_CODE = _CODE + "_POSITIONED_STUDY"
_PROVIDER_ENUM_CODE = _CODE + "_POSITIONED_PROVIDER_ENUM"
_PROVIDER_RECORDS_CODE = _CODE + "_POSITIONED_PROVIDER_RECORDS"
_PROVIDER_FUNCTIONS_CODE = _CODE + "_POSITIONED_PROVIDER_FUNCTIONS"
_PROVIDER_LINKS_CODE = _CODE + "_PROVIDER_LINK_TABLE"
_SYMBOL_LOCK_CODE = _CODE + "_SYMBOL_LOCK"
_LINKED_CLAIM_CODE = _CODE + "_LINKED_CLAIM"
_LINKED_PROVIDER_CODE = _CODE + "_LINKED_PROVIDER"
_LINKED_TREE_CODE = _CODE + "_LINKED_TREE"
_PROVIDER_TYPES_CODE = _CODE + "_PROVIDER_TYPES"
_STATEMENT_TYPES_CODE = _CODE + "_STATEMENT_TYPES"
_PROTOCOL_SCHEMA_CODE = _CODE + "_PROTOCOL_SCHEMA"
_PROTOCOL_SCHEMA_BYTES = 64 * 1024
_RETAINED_OWNER_CODE = _CODE + "_RETAINED_OWNER"


def _source_span(value, source_bytes, code):
    span = _fields(value, ("start", "end", "line", "column"), code)
    require(all(type(item) is int for item in span.values())
            and 0 <= span["start"] < span["end"] <= source_bytes
            and span["line"] > 0 and span["column"] > 0, code)
    return span


def _plain_annotation(raw_type, source_bytes, code):
    _fields(raw_type, ("kind", "fields", "span"), code)
    annotation = _fields(raw_type["fields"], ("name", "args"), code)
    require(raw_type["kind"] == "type" and annotation["args"] == [], code)
    return {"name": annotation["name"], "span": _source_span(raw_type["span"], source_bytes, code)}


def _plain_parameter(parameter, source_bytes, code):
    _fields(parameter, ("kind", "fields", "span"), code)
    fields = _fields(parameter["fields"], ("name", "type"), code)
    require(parameter["kind"] == "parameter", code)
    return {"name": fields["name"], "span": _source_span(parameter["span"], source_bytes, code),
            "type": _plain_annotation(fields["type"], source_bytes, code)}


def _expected_record(record, source_bytes, body_start):
    code = _RECORD_CODE
    fields = _fields(record.get("fields"), ("name", "generics", "members"), code)
    require(record.get("kind") == "record" and fields["generics"] == []
            and type(fields["members"]) is list, code)
    span = _source_span(record.get("span"), source_bytes, code)
    require(span["start"] == body_start, code)
    members = [_plain_parameter(member, source_bytes, code) for member in fields["members"]]
    return {"name": fields["name"], "span": span, "members": members}


def _expected_function_header(function, source_bytes, previous_end, code=_FUNCTION_CODE):
    function = _fields(function, ("kind", "fields", "span"), code)
    fields = _fields(function["fields"], ("name", "generics", "parameters", "result", "effects", "limit", "body"), code)
    require(function["kind"] == "function" and fields["generics"] == []
            and fields["effects"] == ["pure"] and fields["limit"] is None
            and type(fields["parameters"]) is list and len(fields["parameters"]) == 1, code)
    span = _source_span(function["span"], source_bytes, code)
    parameter = _plain_parameter(fields["parameters"][0], source_bytes, code)
    result = _plain_annotation(fields["result"], source_bytes, code)
    require(type(fields["body"]) is list and previous_end <= span["start"]
            < result["span"]["end"] < span["end"], code)
    header = {**span, "end": result["span"]["end"]}
    return {"name": fields["name"], "span": header, "parameter": parameter, "result": result}


def _name_term(value, code):
    require(type(value) is str and _QUALIFIED.fullmatch(value) and "." not in value, code)
    return json.dumps(value)


def _span_term(view):
    return "⟨" + ", ".join(str(view[key]) for key in ("start", "end", "line", "column")) + "⟩"


def _record_term(record):
    def name(value):
        return _name_term(value, _RECORD_CODE)

    fields = []
    for field in record["members"]:
        annotation = field["type"]
        fields.append(f'⟨{_span_term(field["span"])}, {name(field["name"])}, '
                      f'.primitive {_span_term(annotation["span"])} {name(annotation["name"])}⟩')
    return f'⟨{_span_term(record["span"])}, {name(record["name"])}, [{", ".join(fields)}]⟩'


def _render_record(original, record):
    return f'''import GeoLean.Language.V1.RecordSource

namespace GeoLean.W39PublishedRecord

open GeoLean.Language.V1.Parser GeoLean.Language.V1.RecordSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 := [{", ".join(map(str, original))}]

private def expected : PositionedRecord :=
  {_record_term(record)}

theorem original_first_record : checkOriginalFirstRecord defaultLimits original expected = true := by
  decide +kernel

#print axioms original_first_record

end GeoLean.W39PublishedRecord
'''.encode("utf-8")


def _function_header_term(header):
    def name(value):
        return _name_term(value, _FUNCTION_CODE)

    def annotation(view):
        return f'⟨{_span_term(view["span"])}, {name(view["name"])}⟩'

    parameter = header["parameter"]
    return (f'⟨{_span_term(header["span"])}, {name(header["name"])},\n'
            f'    ⟨{_span_term(parameter["span"])}, {name(parameter["name"])}, {annotation(parameter["type"])}⟩,\n'
            f'    {annotation(header["result"])}⟩')


def _render_function_header(original, record, header):
    return f'''import GeoLean.Language.V1.FunctionHeaderSource

namespace GeoLean.W39PublishedFunctionHeader

open GeoLean.Language.V1.Parser GeoLean.Language.V1.FunctionHeaderSource
open GeoLean.Language.V1.RecordSource (PositionedRecord)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 := [{", ".join(map(str, original))}]

private def record : PositionedRecord :=
  {_record_term(record)}

private def expected : PositionedFunctionHeader :=
  {_function_header_term(header)}

theorem original_following_function_header :
    checkOriginalFollowingFunctionHeader defaultLimits original record expected = true := by
  decide +kernel

#print axioms original_following_function_header

end GeoLean.W39PublishedFunctionHeader
'''.encode("utf-8")


def _expression_term(expression, source_bytes, code=_BODY_CODE):
    node = _fields(expression, ("kind", "fields", "span"), code)
    kind = node["kind"]
    location = _span_term(_source_span(node["span"], source_bytes, code))
    fields = node["fields"]
    if kind == "array":
        items = _fields(fields, ("items",), code)["items"]
        require(type(items) is list, code)
        values = [_expression_term(item, source_bytes, code) for item in items]
        return f'(.array {location} [{", ".join(values)}])'
    if kind == "record_value":
        members = _fields(fields, ("members",), code)["members"]
        require(type(members) is list, code)
        spans, names, values = [], [], []
        for member in members:
            _fields(member, ("kind", "fields", "span"), code)
            require(member["kind"] == "property", code)
            field = _fields(member["fields"], ("name", "value"), code)
            spans.append(_span_term(_source_span(member["span"], source_bytes, code)))
            names.append(_name_term(field["name"], code))
            values.append(_expression_term(field["value"], source_bytes, code))
        return f'(.record {location} [{", ".join(spans)}] [{", ".join(names)}] [{", ".join(values)}])'
    if kind == "binary":
        binary = _fields(fields, ("op", "left", "right"), code)
        require(binary["op"] in ("+", "-", "*", "/", "^", "==", "!=", "<", "<=", ">", ">=", "and", "or"), code)
        left = _expression_term(binary["left"], source_bytes, code)
        right = _expression_term(binary["right"], source_bytes, code)
        return f'(.binary {location} {json.dumps(binary["op"])} {left} {right})'
    if kind == "call":
        call = _fields(fields, ("callee", "arguments"), code)
        arguments = call["arguments"]
        require(type(arguments) is list, code)
        callee = _expression_term(call["callee"], source_bytes, code)
        spans, names, values = [], [], []
        for argument in arguments:
            _fields(argument, ("kind", "fields", "span"), code)
            require(argument["kind"] == "argument", code)
            entry = _fields(argument["fields"], ("name", "value"), code)
            spans.append(_span_term(_source_span(argument["span"], source_bytes, code)))
            name = entry["name"]
            names.append("none" if name is None else f"(some {_name_term(name, code)})")
            values.append(_expression_term(entry["value"], source_bytes, code))
        return f'(.call {location} {callee} [{", ".join(spans)}] [{", ".join(names)}] [{", ".join(values)}])'
    if kind == "field":
        field = _fields(fields, ("name", "value"), code)
        return (f'(.field {location} {_expression_term(field["value"], source_bytes, code)} '
                f'{_name_term(field["name"], code)})')
    if kind == "name":
        name = _fields(fields, ("name",), code)["name"]
        return f'(.name {location} {_name_term(name, code)})'
    if kind == "string":
        value = _fields(fields, ("value",), code)["value"]
        require(type(value) is str and _VERSION.fullmatch(value), code)
        return f'(.string {location} {json.dumps(value)})'
    require(kind == "number", code)
    number = _fields(fields, ("text",), code)["text"]
    require(type(number) is str and re.fullmatch(
        r"(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?(?:0|[1-9][0-9]*))?", number,
    ), code)
    return f'(.number {location} {json.dumps(number)})'


def _expected_function_body(function, source_bytes, value_kind="record_value", code=_BODY_CODE):
    statements = function["fields"]["body"]
    require(len(statements) == 1, code)
    statement = _fields(statements[0], ("kind", "fields", "span"), code)
    require(statement["kind"] == "return", code)
    declaration = _source_span(function["span"], source_bytes, code)
    span = _source_span(statement["span"], source_bytes, code)
    value = _fields(statement["fields"], ("value",), code)["value"]
    require(type(value) is dict and value.get("kind") == value_kind, code)
    term = f'⟨{_span_term(declaration)}, ⟨{_span_term(span)}, {_expression_term(value, source_bytes, code)}⟩⟩'
    return {"declaration_span": declaration, "return_statement": statement}, term


def _render_function_body(original, record, header, body_term):
    return f'''import GeoLean.Language.V1.FunctionBodySource

namespace GeoLean.W39PublishedFunctionBody

open GeoLean.Language.V1.Parser GeoLean.Language.V1.FunctionBodySource
open GeoLean.Language.V1.RecordSource (PositionedRecord)
open GeoLean.Language.V1.FunctionHeaderSource (PositionedFunctionHeader)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 := [{", ".join(map(str, original))}]

private def record : PositionedRecord :=
  {_record_term(record)}

private def header : PositionedFunctionHeader :=
  {_function_header_term(header)}

private def expected : PositionedFunctionBody :=
  {body_term}

theorem original_following_function_body :
    checkOriginalFollowingFunctionBody defaultLimits original record header expected = true := by
  decide +kernel

#print axioms original_following_function_body

end GeoLean.W39PublishedFunctionBody
'''.encode("utf-8")


def _render_function_pair(original, record, first_header, first_term, second_header, second_term, *,
                          method, namespace):
    return f'''import GeoLean.Language.V1.{method}

namespace {namespace}

open GeoLean.Language.V1.Parser GeoLean.Language.V1.{method}
open GeoLean.Language.V1.RecordSource (PositionedRecord)
open GeoLean.Language.V1.FunctionHeaderSource (PositionedFunctionHeader)
open GeoLean.Language.V1.FunctionBodySource (PositionedFunctionBody)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 := [{", ".join(map(str, original))}]

private def record : PositionedRecord :=
  {_record_term(record)}

private def firstHeader : PositionedFunctionHeader :=
  {_function_header_term(first_header)}

private def firstBody : PositionedFunctionBody :=
  {first_term}

private def secondHeader : PositionedFunctionHeader :=
  {_function_header_term(second_header)}

private def secondBody : PositionedFunctionBody :=
  {second_term}

'''


def _render_second_function(original, record, first_header, first_term, second_header, second_term):
    prefix = _render_function_pair(original, record, first_header, first_term, second_header, second_term,
                                   method="SecondFunctionSource", namespace="GeoLean.W39PublishedSecondFunction")
    return (prefix + '''theorem original_second_function :
    checkOriginalSecondFunction defaultLimits original record firstHeader firstBody secondHeader secondBody = true := by
  decide +kernel

#print axioms original_second_function

end GeoLean.W39PublishedSecondFunction
''').encode("utf-8")


_OWNER_FUNCTION_TYPES = (
    ("boost", "Separation", "Separation"),
    ("interval_value", "Separation", "Rational"),
)


def _render_owner_function_types(original, record, first_header, first_term, second_header, second_term):
    prefix = _render_function_pair(original, record, first_header, first_term, second_header, second_term,
                                   method="SecondFunctionSource", namespace="GeoLean.W39PublishedOwnerFunctionTypes")
    terms = ["⟨" + ", ".join(map(json.dumps, row)) + "⟩" for row in _OWNER_FUNCTION_TYPES]
    expected = ",\n  ".join(terms)
    return (prefix + f'''open GeoLean.Language.V1.FunctionBodySource (OwnerFunctionTyping)

private def expectedTypes : List OwnerFunctionTyping := [
  {expected}]

theorem original_owner_function_types :
    deriveOriginalOwnerFunctionReturns defaultLimits original record firstHeader firstBody
      secondHeader secondBody = some expectedTypes := by
  decide +kernel

#print axioms original_owner_function_types

end GeoLean.W39PublishedOwnerFunctionTypes
''').encode("utf-8")


def _expected_typed_let(declaration, source_bytes, previous_end):
    code = _TYPED_LET_CODE
    node = _fields(declaration, ("kind", "fields", "span"), code)
    fields = _fields(node["fields"], ("name", "type", "value"), code)
    require(node["kind"] == "let", code)
    span = _source_span(node["span"], source_bytes, code)
    require(previous_end <= span["start"], code)
    annotation = _plain_annotation(fields["type"], source_bytes, code)
    value = fields["value"]
    require(type(value) is dict and value.get("kind") == "record_value", code)
    name_term = _name_term(fields["name"], code)
    annotation_term = f'⟨{_span_term(annotation["span"])}, {_name_term(annotation["name"], code)}⟩'
    value_term = _expression_term(value, source_bytes, code)
    term = f'⟨{_span_term(span)}, {name_term}, {annotation_term}, {value_term}⟩'
    return {"name": fields["name"], "span": span, "type": annotation, "value": value}, term


def _render_typed_let_prefix(original, record, first_header, first_term, second_header, second_term, binding, *,
                             method, namespace):
    prefix = _render_function_pair(original, record, first_header, first_term, second_header, second_term,
                                   method=method, namespace=namespace)
    binding_type = ("PositionedTypedLet" if method == "TypedLetSource"
                    else "GeoLean.Language.V1.TypedLetSource.PositionedTypedLet")
    return prefix + f'''private def binding : {binding_type} :=
  {binding}

'''


def _render_first_typed_let(original, record, first_header, first_term, second_header, second_term, binding):
    prefix = _render_typed_let_prefix(
        original, record, first_header, first_term, second_header, second_term, binding,
        method="TypedLetSource", namespace="GeoLean.W39PublishedFirstTypedLet",
    )
    return (prefix + '''theorem original_first_typed_let :
    checkOriginalFirstTypedLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding = true := by
  decide +kernel

#print axioms original_first_typed_let

end GeoLean.W39PublishedFirstTypedLet
''').encode("utf-8")


def _expected_untyped_let(declaration, source_bytes, previous_end, value_kind, code):
    node = _fields(declaration, ("kind", "fields", "span"), code)
    fields = _fields(node["fields"], ("name", "type", "value"), code)
    require(node["kind"] == "let" and fields["type"] is None, code)
    span = _source_span(node["span"], source_bytes, code)
    require(previous_end <= span["start"], code)
    value = fields["value"]
    require(type(value) is dict and value.get("kind") == value_kind, code)
    name = _name_term(fields["name"], code)
    term = f'⟨{_span_term(span)}, {name}, {_expression_term(value, source_bytes, code)}⟩'
    return {"name": fields["name"], "span": span, "type": None, "value": value}, term


def _render_call_let_prefix(prefix, binding):
    return prefix + f'''private def transformed : PositionedUntypedLet :=
  {binding}

'''


def _render_call_let(prefix, binding):
    return (_render_call_let_prefix(prefix, binding) + '''theorem original_call_let :
    checkOriginalCallLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding
      transformed = true := by
  decide +kernel

#print axioms original_call_let

end GeoLean.W39PublishedCallLet
''').encode("utf-8")


def _render_equality_let_prefix(prefix, call_binding, equality_binding):
    prefix += "open GeoLean.Language.V1.CallLetSource (PositionedUntypedLet)\n\n"
    prefix = _render_call_let_prefix(prefix, call_binding)
    return prefix + f'''private def invariant : PositionedUntypedLet :=
  {equality_binding}

'''


def _render_equality_let(prefix, call_binding, equality_binding):
    return (_render_equality_let_prefix(prefix, call_binding, equality_binding) + '''theorem original_equality_let :
    checkOriginalEqualityLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding
      transformed invariant = true := by
  decide +kernel

#print axioms original_equality_let

end GeoLean.W39PublishedEqualityLet
''').encode("utf-8")


def _render_conjunction_let_prefix(prefix, call_binding, equality_binding, conjunction_binding):
    prefix = _render_equality_let_prefix(prefix, call_binding, equality_binding)
    return prefix + f'''private def ordering : PositionedUntypedLet :=
  {conjunction_binding}

'''


def _render_conjunction_let(prefix, call_binding, equality_binding, conjunction_binding):
    prefix = _render_conjunction_let_prefix(prefix, call_binding, equality_binding, conjunction_binding)
    return (prefix + '''theorem original_conjunction_let :
    checkOriginalConjunctionLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding
      transformed invariant ordering = true := by
  decide +kernel

#print axioms original_conjunction_let

end GeoLean.W39PublishedConjunctionLet
''').encode("utf-8")


_OWNER_BINDING_TYPES = (
    ("original", "Separation"),
    ("transformed", "Separation"),
    ("invariant_preserved", "Bool"),
    ("spacelike_order_changes", "Bool"),
)


def _render_owner_binding_types(prefix, call_binding, equality_binding, conjunction_binding):
    prefix = _render_conjunction_let_prefix(prefix, call_binding, equality_binding, conjunction_binding)
    terms = ["(" + ", ".join(map(json.dumps, entry)) + ")" for entry in _OWNER_BINDING_TYPES]
    expected = ",\n  ".join(terms)
    return (prefix + f'''private def expectedBindings : List (String × String) := [
  {expected}]

theorem original_owner_binding_types :
    deriveOriginalOwnerBindingTypes defaultLimits original record firstHeader firstBody secondHeader secondBody
      binding transformed invariant ordering = some expectedBindings := by
  decide +kernel

#print axioms original_owner_binding_types

end GeoLean.W39PublishedOwnerBindingTypes
''').encode("utf-8")


def _expected_evidence_inputs(declarations, source_bytes, previous_end):
    code = _EVIDENCE_INPUTS_CODE
    require(len(declarations) == 4, code)
    inputs, terms = [], []
    for declaration in declarations:
        node = _fields(declaration, ("kind", "fields", "span"), code)
        fields = _fields(node["fields"], ("name", "type"), code)
        require(node["kind"] == "input", code)
        span = _source_span(node["span"], source_bytes, code)
        require(previous_end <= span["start"], code)
        annotation = _plain_annotation(fields["type"], source_bytes, code)
        name = _name_term(fields["name"], code)
        annotation_name = _name_term(annotation["name"], code)
        annotation_term = f'⟨{_span_term(annotation["span"])}, {annotation_name}⟩'
        terms.append(f'⟨{_span_term(span)}, {name}, {annotation_term}⟩')
        inputs.append({"name": fields["name"], "span": span, "type": annotation})
        previous_end = span["end"]
    return inputs, terms


def _render_evidence_inputs_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs):
    prefix = _render_conjunction_let_prefix(prefix, call_binding, equality_binding, conjunction_binding)
    return prefix + f'''private def earlier : PositionedRelativityPrefix :=
  ⟨record, firstHeader, firstBody, secondHeader, secondBody, binding, transformed, invariant, ordering⟩

private def inputs : List PositionedEvidenceInput :=
  [{", ".join(inputs)}]

'''


def _render_evidence_inputs(prefix, call_binding, equality_binding, conjunction_binding, inputs):
    prefix = _render_evidence_inputs_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs)
    return (prefix + '''theorem original_evidence_inputs :
    checkOriginalEvidenceInputs defaultLimits original earlier inputs = true := by
  decide +kernel

#print axioms original_evidence_inputs

end GeoLean.W39PublishedEvidenceInputs
''').encode("utf-8")


def _expected_scientific_block(declaration, source_bytes, previous_end, category, code):
    node = _fields(declaration, ("kind", "fields", "span"), code)
    fields = _fields(node["fields"], ("name", "category", "members"), code)
    require(node["kind"] == "scientific" and fields["category"] == category
            and type(fields["members"]) is list, code)
    block_span = _source_span(node["span"], source_bytes, code)
    require(previous_end <= block_span["start"], code)
    terms = []
    for member in fields["members"]:
        _fields(member, ("kind", "fields", "span"), code)
        require(member["kind"] == "property", code)
        entry = _fields(member["fields"], ("name", "value"), code)
        span = _source_span(member["span"], source_bytes, code)
        name = _name_term(entry["name"], code)
        value = _expression_term(entry["value"], source_bytes, code)
        terms.append(f'⟨{_span_term(span)}, {name}, {value}⟩')
    name = _name_term(fields["name"], code)
    return {**fields, "span": block_span}, f'⟨{_span_term(block_span)}, {name}, [{", ".join(terms)}]⟩'


def _render_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim):
    prefix += "open GeoLean.Language.V1.EvidenceInputSource (PositionedRelativityPrefix PositionedEvidenceInput)\n\n"
    prefix = _render_evidence_inputs_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs)
    return prefix + f'''private def claim : PositionedScientificBlock :=
  {claim}

'''


def _render_claim(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim):
    prefix = _render_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim)
    return (prefix + '''theorem original_claim :
    checkOriginalClaim defaultLimits original earlier inputs claim = true := by
  decide +kernel

#print axioms original_claim

end GeoLean.W39PublishedClaim
''').encode("utf-8")


_CLAIM_INPUT_TYPES = (
    ("checked_evidence", "Certificate"),
    ("assumptions", "AssumptionSet"),
    ("assurance_plan", "AssurancePlan"),
    ("protocol", "ValidationProtocol"),
)
_CLAIM_ROLE_TYPES = (
    ("subject", "transformed", "Separation"),
    ("assumptions", "assumptions", "AssumptionSet"),
    ("evidence", "checked_evidence", "Certificate"),
)


def _render_claim_role_types(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim):
    prefix = _render_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim)
    input_terms = ", ".join("(" + ", ".join(map(json.dumps, row)) + ")" for row in _CLAIM_INPUT_TYPES)
    role_terms = ", ".join("⟨" + ", ".join(map(json.dumps, row)) + "⟩" for row in _CLAIM_ROLE_TYPES)
    return (prefix + f'''private def expectedRoles : RelativityClaimRoleTyping :=
  ⟨[{input_terms}], [{role_terms}]⟩

theorem original_claim_role_types :
    deriveOriginalRelativityClaimRoles defaultLimits original earlier inputs claim = some expectedRoles := by
  decide +kernel

#print axioms original_claim_role_types

end GeoLean.W39PublishedClaimRoleTypes
''').encode("utf-8")


def _render_study(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study):
    prefix += "open GeoLean.Language.V1.ClaimSource (PositionedScientificBlock)\n\n"
    prefix = _render_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim)
    return (prefix + f'''private def study : PositionedScientificBlock :=
  {study}

theorem original_study :
    checkOriginalStudy defaultLimits original earlier inputs claim study = true := by
  decide +kernel

#print axioms original_study

end GeoLean.W39PublishedStudy
''').encode("utf-8")


def _provider_span(source, start, finish):
    return {
        "start": start, "end": finish, "line": source.count(b"\n", 0, start) + 1,
        "column": start - source.rfind(b"\n", 0, start),
    }


def _expected_provider_enum(source):
    # The producer publishes a positioned root AST. The provider's witness
    # instead comes from the original bytes and is checked at the native cursor.
    text = b"enum Relation { Equal; Less; }"
    start = source.find(text)
    require(start >= 0 and source.find(text, start + 1) == -1, _PROVIDER_ENUM_CODE)

    cases = []
    for token in (b"Equal;", b"Less;"):
        position = start + text.index(token)
        cases.append({"name": token[:-1].decode("ascii"), "span": _provider_span(source, position, position + len(token))})
    return {"name": "Relation", "span": _provider_span(source, start, start + len(text)), "cases": cases}


def _provider_enum_term(enum):
    case_terms = [
        f'⟨{_span_term(case["span"])}, {_name_term(case["name"], _PROVIDER_ENUM_CODE)}⟩'
        for case in enum["cases"]
    ]
    name = _name_term(enum["name"], _PROVIDER_ENUM_CODE)
    return f'⟨{_span_term(enum["span"])}, {name}, [{", ".join(case_terms)}]⟩'


def _render_provider_enum(source, enum):
    return f'''import GeoLean.Language.V1.ProviderEnumSource

namespace GeoLean.W39PublishedProviderEnum

open GeoLean.Language.V1.Parser GeoLean.Language.V1.ProviderEnumSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def providerBytes : List UInt8 := [{", ".join(map(str, source))}]

private def expected : PositionedProviderEnum :=
  {_provider_enum_term(enum)}

theorem original_provider_enum : checkOriginalProviderEnum defaultLimits providerBytes expected = true := by
  decide +kernel

#print axioms original_provider_enum

end GeoLean.W39PublishedProviderEnum
'''.encode("utf-8")


def _expected_provider_records(source, previous_end):
    # The registered provider's two records have bare annotation names.
    signatures = (
        ("Comparison", (("relation", "Relation"), ("left", "Rational"), ("right", "Rational"))),
        ("Conjunction", (("left", "Comparison"), ("right", "Comparison"))),
    )
    records = []
    for name, fields in signatures:
        spellings = [f"{field}: {annotation}".encode("ascii") for field, annotation in fields]
        prefix = f"record {name} {{ ".encode("ascii")
        text = prefix + b"; ".join(spellings) + b"; }"
        start = source.find(text, previous_end)
        require(start >= 0 and source.find(text, start + 1) == -1, _PROVIDER_RECORDS_CODE)
        entries = []
        for (field, annotation), spelling in zip(fields, spellings, strict=True):
            field_start = start + text.index(spelling, len(prefix))
            field_end = field_start + len(spelling)
            entries.append({
                "name": field, "span": _provider_span(source, field_start, field_end),
                "type": {"name": annotation, "span": _provider_span(source, field_end - len(annotation), field_end)},
            })
        previous_end = start + len(text)
        records.append({"name": name, "span": _provider_span(source, start, previous_end), "fields": entries})
    return records


def _provider_annotation_term(annotation, code):
    return f'⟨{_span_term(annotation["span"])}, {_name_term(annotation["name"], code)}⟩'


def _provider_parameter_term(parameter, code):
    name = _name_term(parameter["name"], code)
    annotation = _provider_annotation_term(parameter["type"], code)
    return f'⟨{_span_term(parameter["span"])}, {name}, {annotation}⟩'


def _provider_record_term(record):
    code = _PROVIDER_RECORDS_CODE
    name = _name_term(record["name"], code)
    fields = [_provider_parameter_term(field, code) for field in record["fields"]]
    return f'⟨{_span_term(record["span"])}, {name}, [{", ".join(fields)}]⟩'


def _render_provider_records_prefix(source, enum, comparison, conjunction, *, method, namespace):
    record_type = ("PositionedProviderRecord" if method == "ProviderRecordSource"
                   else "GeoLean.Language.V1.ProviderRecordSource.PositionedProviderRecord")
    return f'''import GeoLean.Language.V1.{method}

namespace {namespace}

open GeoLean.Language.V1.Parser GeoLean.Language.V1.{method}
open GeoLean.Language.V1.ProviderEnumSource (PositionedProviderEnum)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def providerBytes : List UInt8 := [{", ".join(map(str, source))}]

private def relation : PositionedProviderEnum :=
  {_provider_enum_term(enum)}

private def comparison : {record_type} :=
  {_provider_record_term(comparison)}

private def conjunction : {record_type} :=
  {_provider_record_term(conjunction)}

'''


def _render_provider_records(source, enum, comparison, conjunction):
    prefix = _render_provider_records_prefix(
        source, enum, comparison, conjunction, method="ProviderRecordSource",
        namespace="GeoLean.W39PublishedProviderRecords",
    )
    return (prefix + '''theorem original_provider_records :
    checkOriginalProviderRecords defaultLimits providerBytes relation comparison conjunction = true := by
  decide +kernel

#print axioms original_provider_records

end GeoLean.W39PublishedProviderRecords
''').encode("utf-8")


def _expected_provider_function(source, previous_end, name, input_type, output_type, selector):
    parameters = [f"{parameter}: {input_type}".encode("ascii") for parameter in ("left", "right")]
    header = f"fn {name}(".encode("ascii") + b", ".join(parameters) + f") -> {output_type}".encode("ascii")
    constructor = output_type.encode("ascii")
    arguments = [selector.encode("ascii"), b"left", b"right"] if selector else [b"left", b"right"]
    expression = constructor + b"(" + b", ".join(arguments) + b")"
    statement = b"return " + expression + b";"
    document = header + b" {\n    " + statement + b"\n}"
    start = source.find(document, previous_end)
    require(start >= 0 and source.find(document, start + 1) == -1, _PROVIDER_FUNCTIONS_CODE)

    def span(position, fragment):
        return _provider_span(source, position, position + len(fragment))

    def node(kind, position, fragment, **fields):
        return {"kind": kind, "span": span(position, fragment), "fields": fields}

    parameter_views = []
    for label, parameter in zip(("left", "right"), parameters, strict=True):
        position = start + header.index(parameter)
        annotation_start = position + len(parameter) - len(input_type)
        parameter_views.append({
            "name": label, "span": span(position, parameter),
            "type": {"name": input_type, "span": span(annotation_start, input_type)},
        })

    statement_start = start + document.index(statement)
    expression_start = statement_start + len(b"return ")
    entry_views = []
    for argument in arguments:
        position = expression_start + expression.index(argument, len(constructor) + 1)
        if b"." in argument:
            owner, member = argument.split(b".")
            target = node("name", position, owner, name=owner.decode("ascii"))
            value = node("field", position, argument, name=member.decode("ascii"), value=target)
        else:
            value = node("name", position, argument, name=argument.decode("ascii"))
        entry_views.append(node("argument", position, argument, name=None, value=value))

    callee = node("name", expression_start, constructor, name=output_type)
    value = node("call", expression_start, expression, callee=callee, arguments=entry_views)
    return {
        "name": name, "span": span(start, header), "parameters": parameter_views,
        "result": {"name": output_type, "span": span(start + len(header) - len(output_type), output_type)},
        "body": {"declaration_span": span(start, document),
                 "return_statement": node("return", statement_start, statement, value=value)},
    }


def _expected_provider_functions(source, previous_end):
    signatures = (
        ("equal", "Rational", "Comparison", "Relation.Equal"),
        ("less", "Rational", "Comparison", "Relation.Less"),
        ("and", "Comparison", "Conjunction", None),
    )
    functions = []
    for signature in signatures:
        declaration = _expected_provider_function(source, previous_end, *signature)
        functions.append(declaration)
        previous_end = declaration["body"]["declaration_span"]["end"]
    return functions


def _provider_function_term(function, source_bytes):
    code = _PROVIDER_FUNCTIONS_CODE
    name = _name_term(function["name"], code)
    parameters = [_provider_parameter_term(parameter, code) for parameter in function["parameters"]]
    result = _provider_annotation_term(function["result"], code)
    body = function["body"]
    statement = body["return_statement"]
    value = _expression_term(statement["fields"]["value"], source_bytes, code)
    body_term = f'⟨{_span_term(body["declaration_span"])}, ⟨{_span_term(statement["span"])}, {value}⟩⟩'
    return f'⟨{_span_term(function["span"])}, {name}, [{", ".join(parameters)}], {result}, {body_term}⟩'


def _render_provider_functions(source, enum, comparison, conjunction, functions):
    prefix = _render_provider_records_prefix(
        source, enum, comparison, conjunction, method="ProviderFunctionSource",
        namespace="GeoLean.W39PublishedProviderFunctions",
    )
    terms = [_provider_function_term(function, len(source)) for function in functions]
    return (prefix + f'''private def functions : List PositionedProviderFunction :=
  [{", ".join(terms)}]

theorem original_provider_functions :
    checkOriginalProviderFunctions defaultLimits providerBytes relation comparison conjunction functions = true := by
  decide +kernel

#print axioms original_provider_functions

end GeoLean.W39PublishedProviderFunctions
''').encode("utf-8")


def _owned_symbol_rows(symbols, module, code):
    for row in symbols:
        _fields(row, ("module", "version", "source_sha256", "original_name", "linked_name", "kind", "span"), code)
        require((row["module"], row["version"], row["source_sha256"]) ==
                (module["name"], module["version"], module["source_sha256"]), code)
        _source_span(row["span"], module["source_bytes"], code)
    return symbols


def _selected_provider_symbols(raw_lock, provider, owner):
    code = _PROVIDER_LINKS_CODE
    symbols = decode(raw_lock, _LIMITS)["symbols"]
    require(len(symbols) >= 6, code)
    for row in symbols[6:]:
        require(type(row) is dict and row.get("module") == owner["name"], code)
    return _owned_symbol_rows(symbols[:6], provider, code)


def _selected_symbol_lock(lock, provider, owner):
    symbols = lock["symbols"]
    require(len(symbols) == 19, _SYMBOL_LOCK_CODE)
    return (_owned_symbol_rows(symbols[:6], provider, _SYMBOL_LOCK_CODE),
            _owned_symbol_rows(symbols[6:], owner, _SYMBOL_LOCK_CODE))


def _symbol_term(symbol, code):
    module = _literal(symbol["module"])
    version = _literal(symbol["version"])
    require(_pin(symbol["source_sha256"]), code)
    digest = json.dumps(symbol["source_sha256"])
    original = _name_term(symbol["original_name"], code)
    linked = _name_term(symbol["linked_name"], code)
    kind = _name_term(symbol["kind"], code)
    positions = ", ".join(str(symbol["span"][key]) for key in ("start", "end", "line", "column"))
    return f"⟨{module}, {version}, {digest}, {original}, {linked}, {kind}, {positions}⟩"


def _expected_provider_links(source_sha256):
    return [{"namespace": "logic", "name": name, "linked_name": f"__scl_import_{source_sha256[7:]}_{name}"}
            for name in ("and", "equal", "less")]


def _render_provider_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim,
                                  provider, enum, records, functions):
    prefix += ("open GeoLean.Language.V1.ClaimSource (PositionedScientificBlock)\n"
               "open GeoLean.Language.V1.ModulesNative (ModuleNode)\n\n")
    prefix = _render_claim_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim)
    function_terms = [_provider_function_term(function, len(provider)) for function in functions]
    return prefix + f'''private def providerBytes : List UInt8 := [{", ".join(map(str, provider))}]

private def provider : PositionedLogicProvider :=
  ⟨{_provider_enum_term(enum)}, {_provider_record_term(records[0])}, {_provider_record_term(records[1])},
    [{", ".join(function_terms)}]⟩

'''


def _render_provider_links(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim,
                           provider, enum, records, functions, rows, symbols, references):
    prefix = _render_provider_claim_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, provider, enum, records, functions,
    )
    provider_node = _module_node_term(rows[0], [_symbol_term(symbol, _PROVIDER_LINKS_CODE) for symbol in symbols])
    owner_node = _module_node_term(rows[1])
    references_term = ", ".join(_name_term(item["linked_name"], _PROVIDER_LINKS_CODE) for item in references)
    return (prefix + f'''private def nodes : List ModuleNode :=
  [{provider_node}, {owner_node}]

theorem original_provider_claim_links :
    resolveOriginalProviderClaim defaultLimits providerBytes original nodes provider earlier inputs claim =
      some [{references_term}] := by
  decide +kernel

#print axioms original_provider_claim_links

end GeoLean.W39PublishedProviderLinks
''').encode("utf-8")


def _symbol_lock_term(lock, rows, provider_symbols, owner_symbols):
    def node(row, symbols):
        return _module_node_term(row, [_symbol_term(symbol, _SYMBOL_LOCK_CODE) for symbol in symbols])

    root = lock["root"]
    provider = node(rows[0], provider_symbols)
    owner = node(rows[1], owner_symbols)
    return (f'⟨{json.dumps(lock["format"])}, {_literal(root["name"])}, {_literal(root["version"])}, '
            f'{json.dumps(root["source_sha256"])}, {json.dumps(lock["linked_ast_sha256"])}, false, false, '
            f'⟨true, .notEstablished⟩, [], [1, 0], [{provider}, {owner}]⟩')


def _render_symbol_lock_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                        provider, enum, records, functions, lock, rows, symbols):
    prefix += "open GeoLean.Language.V1.ModulesNative (Packet)\n\n"
    prefix = _render_provider_claim_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, provider, enum, records, functions,
    )
    return prefix + f'''private def study : PositionedScientificBlock :=
  {study}

private def packet : Packet :=
  {_symbol_lock_term(lock, rows, *symbols)}

'''


def _render_symbol_lock(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                        provider, enum, records, functions, lock, rows, symbols):
    prefix = _render_symbol_lock_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
        provider, enum, records, functions, lock, rows, symbols,
    )
    return (prefix + '''theorem original_symbol_lock :
    checkOriginalW39SymbolLock defaultLimits providerBytes original packet provider earlier inputs claim study = true := by
  decide +kernel

#print axioms original_symbol_lock

end GeoLean.W39PublishedSymbolLock
''').encode("utf-8")


def _expected_statement_types(symbols):
    provider, owner = ({(row["kind"], row["original_name"]): row for row in group} for group in symbols)
    required = {("function", "and"), ("function", "equal"), ("function", "less"),
                ("record", "Comparison"), ("record", "Conjunction")}
    require(required <= provider.keys() and ("record", "Separation") in owner, _STATEMENT_TYPES_CODE)
    calls = []
    for name, arguments, result in (
        ("and", ["Comparison", "Comparison"], "Conjunction"),
        ("equal", ["Rational", "Rational"], "Comparison"),
        ("less", ["Rational", "Rational"], "Comparison"),
    ):
        calls.append({"function": provider["function", name], "arguments": arguments,
                      "result": provider["record", result]})
    return {"owner_record": owner["record", "Separation"], "calls": calls}


def _render_statement_types(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                            provider, enum, records, functions, lock, rows, symbols, expected):
    prefix = _render_symbol_lock_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
        provider, enum, records, functions, lock, rows, symbols,
    )
    owner = _symbol_term(expected["owner_record"], _STATEMENT_TYPES_CODE)
    calls = []
    for row in expected["calls"]:
        function = _symbol_term(row["function"], _STATEMENT_TYPES_CODE)
        arguments = ", ".join(".rational" if name == "Rational" else f".record {json.dumps(name)}"
                              for name in row["arguments"])
        result = _symbol_term(row["result"], _STATEMENT_TYPES_CODE)
        calls.append(f'⟨{function}, [{arguments}], {result}⟩')
    expected_calls = ",\n    ".join(calls)
    return (prefix + f'''private def expectedTypes : RelativityStatementTyping :=
  ⟨{owner}, [
    {expected_calls}]⟩

theorem original_imported_statement_types :
    deriveOriginalRelativityStatementTypes defaultLimits providerBytes original packet provider earlier inputs
      claim study = some expectedTypes := by
  decide +kernel

#print axioms original_imported_statement_types

end GeoLean.W39PublishedStatementTypes
''').encode("utf-8")


def _protocol_schema_material(raw, expected):
    code = _PROTOCOL_SCHEMA_CODE
    require(type(raw) is bytes and 0 < len(raw) <= _PROTOCOL_SCHEMA_BYTES
            and _pin(expected) and raw_digest(raw) == expected, code + "_PIN")
    try:
        module = ast.parse(raw)
    except (SyntaxError, ValueError, RecursionError) as error:
        raise VerificationError(code, str(error)) from error
    classes = [node for node in module.body if isinstance(node, ast.ClassDef) and node.name == "ValidationProtocol"]
    require(len(classes) == 1, code)
    protocol = classes[0]
    fields = [node for node in protocol.body if isinstance(node, ast.AnnAssign)
              and isinstance(node.target, ast.Name) and node.target.id == "intended_use"]
    require(len(fields) == 1, code)
    field = fields[0]
    first_statement = protocol.body[0]
    require(isinstance(first_statement, ast.Expr) and isinstance(first_statement.value, ast.Constant)
            and type(first_statement.value.value) is str and len(protocol.body) >= 2
            and protocol.body[1] is field, code)
    require(field.simple == 1 and field.value is None and isinstance(field.annotation, ast.Name)
            and field.annotation.id == "str" and field.lineno == field.end_lineno == protocol.lineno + 3,
            code)
    lines = raw.splitlines(keepends=True)
    first = sum(map(len, lines[:protocol.lineno - 1]))
    end = sum(map(len, lines[:field.end_lineno]))
    excerpt = raw[first:end]
    excerpt_lines = excerpt.splitlines(keepends=True)
    require(len(excerpt_lines) == 4 and excerpt_lines[0] == b"class ValidationProtocol:\n"
            and excerpt_lines[2:] == [b"\n", b"    intended_use: str\n"], code)
    return excerpt, {
        "source": _index(raw),
        "excerpt": _index(excerpt),
        "start": first,
        "end": end,
        "class_line": protocol.lineno,
        "field_line": field.lineno,
        "class": "ValidationProtocol",
        "field": "intended_use",
        "annotation": "str",
    }


def _read_observed_protocol_schema(syntax_raw, raw, expected, original):
    """Bind a selected installed checker observation to the same syntax publication."""
    code = _PROTOCOL_SCHEMA_CODE + "_OBSERVATION"
    require(_pin(expected) and raw_digest(raw) == expected, code + "_PIN")
    syntax = decode(syntax_raw, _LIMITS)
    marker = _fields(decode(raw, _LIMITS), (
        "format", "status", "candidate", "source_commit", "installed_wheel_sha256", "syntax_proof_request",
        "schema_path", "roles", "native_replay_established", "scientific_qualification_established",
        "language_check",
    ), code)
    require(type(syntax) is dict and syntax.get("format") == LINKED_PUBLICATION
            and raw == canonical(marker, _LIMITS) and marker["format"] == OBSERVED_SCHEMA_PUBLICATION
            and marker["status"] == "ORIGINAL_SCHEMA_PUBLISHED"
            and marker["candidate"] == syntax.get("candidate") and marker["source_commit"] == syntax.get("source_commit")
            and marker["schema_path"] == "scicert/language/v1/observations.py"
            and marker["native_replay_established"] is marker["scientific_qualification_established"] is False
            and _pin(marker["installed_wheel_sha256"]), code)
    syntax_refs = _role_refs(syntax)
    shared = ("original_source", "logic_source", "module_lock", "positioned_ast")
    roles = _fields(marker["roles"], (
        "syntax_publication", "installed_build", "protocol_schema", *shared,
        "language_check_launcher", "language_check_stdout", "language_check_stderr",
    ), code + "_ROLES")
    require(marker["syntax_proof_request"] == syntax_refs["proof_request"]
            and roles["syntax_publication"] == _index(syntax_raw)
            and all(roles[role] == syntax_refs[role] for role in shared), code + "_SYNTAX")
    streams = ("language_check_stdout", "language_check_stderr")
    for role, ref in roles.items():
        _fields(ref, ("sha256", "bytes"), code + "_ROLES")
        minimum = 0 if role in streams else 1
        maximum = _PROTOCOL_SCHEMA_BYTES if role == "protocol_schema" else _LIMITS.bytes
        require(_pin(ref["sha256"]) and type(ref["bytes"]) is int and minimum <= ref["bytes"] <= maximum,
                code + "_ROLES", role)
    files, stored = _read_roles(roles, original)
    build = decode(files["installed_build"], _LIMITS)
    inventory = build.get("source_inventory") if type(build) is dict else None
    schema_pin = roles["protocol_schema"]["sha256"]
    require(type(inventory) is dict and build.get("wheel_sha256") == marker["installed_wheel_sha256"]
            and build.get("source_commit") == marker["source_commit"]
            and inventory.get(marker["schema_path"]) == schema_pin, code + "_BUILD")
    check = _fields(marker["language_check"], ("entry_point", "isolated_python_flags", "argv", "exit_code", "status"),
                    code + "_CHECK")
    argv = ["language", "check", "relativity.sci", "--dependency", "logic.sci", "--module-lock",
            "module-lock.json", "--module-lock-sha256", roles["module_lock"]["sha256"]]
    require(check["entry_point"] == "scicert.cli:main" and check["isolated_python_flags"] == ["-I", "-B", "-c"]
            and check["argv"] == argv and type(check["exit_code"]) is int, code + "_CHECK")
    stdout, stderr = (files[role] for role in streams)
    positioned = decode(files["positioned_ast"], _LIMITS)
    if check["status"] == "CHECKED":
        require(check["exit_code"] == 0 and stdout and not stderr, code + "_CHECK")
        output = decode(stdout, _LIMITS)
        front_end = output.get("front_end") if type(output) is dict else None
        authority = output.get("authority") if type(output) is dict else None
        require(type(front_end) is dict and output.get("status") == "CHECKED" and type(authority) is dict
                and authority.get("static_checking") is True and all(authority.get(key) is False for key in (
                    "verified_compilation", "general_semantic_preservation", "scientific_qualification",
                ))
                and front_end.get("source_sha256") == roles["original_source"]["sha256"]
                and front_end.get("original_syntax") == positioned
                and front_end.get("original_lock_sha256") == roles["module_lock"]["sha256"]
                and front_end.get("resolved_lock_sha256") == syntax.get("module_lock_sha256")
                and front_end.get("resolved_lock") == decode(files["module_lock"], _LIMITS), code + "_CHECK")
    else:
        require(check["status"] == "SCIENTIFIC_EXTERNAL_INPUT" and check["exit_code"] == 2 and stderr and not stdout,
                code + "_CHECK")
        output = decode(stderr, _LIMITS)
        diagnostic = output.get("diagnostic") if type(output) is dict else None
        declarations = positioned.get("declarations") if type(positioned) is dict else None
        require(type(declarations) is list, code + "_CHECK")
        first = next((row for row in declarations if type(row) is dict and row.get("kind") == "input"), {})
        span = _fields(first.get("span"), ("start", "end", "line", "column"), code + "_CHECK")
        source = files["original_source"]
        require(type(span["start"]) is int and type(span["end"]) is int and 0 <= span["start"] < span["end"] <= len(source)
                and source[span["start"]:span["end"]].startswith(b"input checked_evidence: Certificate")
                and type(diagnostic) is dict and output.get("status") == "ERROR"
                and diagnostic.get("source_sha256", roles["original_source"]["sha256"]) == roles["original_source"]["sha256"]
                and diagnostic.get("code") == check["status"] and diagnostic.get("span") == span, code + "_CHECK")
    return files["protocol_schema"], {"publication": _index(raw), "roles": roles, "language_check": check}, {
        **stored, expected: raw,
    }


_STUDY_PROPERTY_TYPES = {
    "assurance": {"reference": "assurance_plan", "type": "AssurancePlan"},
    "execute": {"execution_count": 0},
    "claims": {"references": ["invariance"]},
    "use": {"reference": "protocol", "field": "intended_use", "type": "String"},
    "report": {"value": "relativity-invariant", "type": "String"},
}


def _render_study_types(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                        provider, enum, records, functions, lock, rows, symbols, protocol_excerpt):
    prefix = _render_symbol_lock_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
        provider, enum, records, functions, lock, rows, symbols,
    )
    return (prefix + f'''open GeoLean.Language.V1.StudySource (RelativityStudyTyping)

private def protocolSchema : List UInt8 := [{", ".join(map(str, protocol_excerpt))}]

private def expectedStudyTypes : RelativityStudyTyping :=
  ⟨"assurance_plan", "AssurancePlan", 0, ["invariance"], "protocol", "intended_use", "String",
    "relativity-invariant"⟩

theorem original_study_property_types :
    deriveOriginalRelativityStudyTypes defaultLimits providerBytes original packet provider earlier inputs
      claim study protocolSchema = some expectedStudyTypes := by
  decide +kernel

#print axioms original_study_property_types

end GeoLean.W39PublishedStudyTypes
''').encode("utf-8")


def _expected_linked_claim(linked_ast, root_symbols, owner_bytes, previous_end):
    code = _LINKED_CLAIM_CODE
    declarations = linked_ast["declarations"]
    require(len(declarations) == 6 + len(root_symbols), code)
    claim = root_symbols[-2]
    require(claim["kind"] == "scientific" and claim["original_name"] == "invariance", code)
    block, term = _expected_scientific_block(declarations[-2], owner_bytes, previous_end, "claim", code)
    require(block["name"] == claim["linked_name"], code)
    return block, term


def _render_linked_claim(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                         provider, enum, records, functions, lock, rows, symbols, linked_claim):
    prefix = _render_symbol_lock_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
        provider, enum, records, functions, lock, rows, symbols,
    )
    return (prefix + f'''private def selectedClaim : PositionedScientificBlock :=
  {linked_claim}

theorem original_linked_claim :
    checkOriginalW39LinkedClaim defaultLimits providerBytes original packet provider earlier inputs
      claim study selectedClaim = true := by
  decide +kernel

#print axioms original_linked_claim

end GeoLean.W39PublishedLinkedClaim
''').encode("utf-8")


def _provider_declaration(node, kind, keys, size):
    code = _LINKED_PROVIDER_CODE
    _fields(node, ("kind", "fields", "span"), code)
    require(node["kind"] == kind, code)
    span = _source_span(node["span"], size, code)
    return span, _fields(node["fields"], keys, code)


def _project_provider_enum(node, size):
    code = _LINKED_PROVIDER_CODE
    span, fields = _provider_declaration(node, "enum", ("name", "generics", "cases"), size)
    require(fields["generics"] == [] and type(fields["cases"]) is list, code)
    cases = []
    for case in fields["cases"]:
        case_span, value = _provider_declaration(case, "case", ("name", "types"), size)
        require(value["types"] == [], code)
        cases.append({"name": value["name"], "span": case_span})
    return {"name": fields["name"], "span": span, "cases": cases}


def _project_provider_record(node, size):
    code = _LINKED_PROVIDER_CODE
    span, fields = _provider_declaration(node, "record", ("name", "generics", "members"), size)
    require(fields["generics"] == [] and type(fields["members"]) is list, code)
    parameters = [_plain_parameter(field, size, code) for field in fields["members"]]
    return {"name": fields["name"], "span": span, "fields": parameters}


def _project_provider_function(node, size):
    code = _LINKED_PROVIDER_CODE
    span, fields = _provider_declaration(
        node, "function", ("name", "generics", "parameters", "result", "effects", "limit", "body"), size,
    )
    require(fields["generics"] == [] and fields["effects"] == ["pure"] and fields["limit"] is None
            and type(fields["parameters"]) is list and type(fields["body"]) is list, code)
    result = _plain_annotation(fields["result"], size, code)
    require(span["start"] < result["span"]["end"] < span["end"], code)
    parameters = [_plain_parameter(parameter, size, code) for parameter in fields["parameters"]]
    body, _ = _expected_function_body(node, size, "call", code)
    return {"name": fields["name"], "span": {**span, "end": result["span"]["end"]},
            "parameters": parameters, "result": result, "body": body}


def _project_provider_declarations(declarations, size):
    require(len(declarations) == 6, _LINKED_PROVIDER_CODE)
    return {
        "enum": _project_provider_enum(declarations[0], size),
        "records": [_project_provider_record(node, size) for node in declarations[1:3]],
        "functions": [_project_provider_function(node, size) for node in declarations[3:]],
    }


def _provider_projection_term(projection, size):
    enum = _provider_enum_term(projection["enum"])
    comparison, conjunction = map(_provider_record_term, projection["records"])
    functions = [_provider_function_term(function, size) for function in projection["functions"]]
    return f'⟨{enum}, {comparison}, {conjunction}, [{", ".join(functions)}]⟩'


_PROVIDER_RETURN_TYPES = (
    ("equal", ("Relation", "Rational", "Rational"), "Comparison"),
    ("less", ("Relation", "Rational", "Rational"), "Comparison"),
    ("and", ("Comparison", "Comparison"), "Conjunction"),
)


def _render_provider_types(provider, projection):
    def nominal_type(name):
        if name == "Rational":
            return ".rational"
        if name == "Relation":
            return f".enumeration {json.dumps(name)}"
        return f".record {json.dumps(name)}"

    terms = []
    for name, args, result in _PROVIDER_RETURN_TYPES:
        arguments = ", ".join(map(nominal_type, args))
        terms.append(f'⟨{json.dumps(name)}, [{arguments}], {nominal_type(result)}⟩')
    expectations = ",\n  ".join(terms)
    return f'''import GeoLean.Language.V1.ProviderFunctionSource

namespace GeoLean.W39PublishedProviderTypes

open GeoLean.Language.V1.Parser (defaultLimits)
open GeoLean.Language.V1.ProviderFunctionSource

private def providerBytes : List UInt8 := [{", ".join(map(str, provider))}]

private def provider : PositionedLogicProvider :=
  {_provider_projection_term(projection, len(provider))}

private def expectedReturns : List ProviderReturnTyping := [
  {expectations}]

theorem original_provider_return_types :
    deriveOriginalProviderReturns defaultLimits providerBytes provider = some expectedReturns := by
  decide +kernel

#print axioms original_provider_return_types

end GeoLean.W39PublishedProviderTypes
'''.encode("utf-8")


def _render_linked_provider(files, rows, symbols, source, linked):
    def node(row, selected):
        return _module_node_term(row, [_symbol_term(symbol, _LINKED_PROVIDER_CODE) for symbol in selected])

    provider, owner = [node(row, selected) for row, selected in zip(rows, symbols, strict=True)]
    provider_bytes = files["logic_source"]
    source_term = _provider_projection_term(source, len(provider_bytes))
    linked_term = _provider_projection_term(linked, len(provider_bytes))
    return f'''import GeoLean.Language.V1.ProviderFunctionSource

namespace GeoLean.W39PublishedLinkedProvider

open GeoLean.Language.V1.Parser GeoLean.Language.V1.ProviderFunctionSource
open GeoLean.Language.V1.ModulesNative (ModuleNode)

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def providerBytes : List UInt8 := [{", ".join(map(str, provider_bytes))}]
private def ownerBytes : List UInt8 := [{", ".join(map(str, files["original_source"]))}]

private def nodes : List ModuleNode := [{provider}, {owner}]
private def source : PositionedLogicProvider := {source_term}
private def linked : PositionedLogicProvider := {linked_term}

theorem original_linked_provider :
    checkOriginalW39LinkedProvider defaultLimits providerBytes ownerBytes nodes source linked = true := by
  decide +kernel

#print axioms original_linked_provider

end GeoLean.W39PublishedLinkedProvider
'''.encode("utf-8")


def _retained_owner_declarations(original, linked_ast, provider_count, root_count):
    linked = linked_ast["declarations"][provider_count:]
    require(len(original) == len(linked) == root_count == 13, _LINKED_TREE_CODE)
    retained = []
    for index, (source, target) in enumerate(zip(original, linked, strict=True)):
        if index == root_count - 2:
            continue
        name = source["fields"]["name"]
        source_bytes = canonical(source, _LIMITS)
        target_bytes = canonical(target, _LIMITS)
        require(source_bytes == target_bytes, _RETAINED_OWNER_CODE, name)
        retained.append((provider_count + index, name, source_bytes, target_bytes))
    return retained


def _render_linked_tree_prefix(prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
                               provider, enum, records, functions, lock, rows, symbols, linked_claim,
                               linked_provider, retained):
    prefix = _render_symbol_lock_prefix(
        prefix, call_binding, equality_binding, conjunction_binding, inputs, claim, study,
        provider, enum, records, functions, lock, rows, symbols,
    )
    provider_term = _provider_projection_term(linked_provider, len(provider))
    originals = ",\n  ".join(json.dumps(source.decode("ascii")) for _, _, source, _ in retained)
    linked = ",\n  ".join(json.dumps(target.decode("ascii")) for _, _, _, target in retained)
    return prefix + f'''private def linkedProvider : PositionedLogicProvider :=
  {provider_term}

private def selectedClaim : PositionedScientificBlock :=
  {linked_claim}

private def originalOwnerDeclarations : List String := [
  {originals}]

private def linkedOwnerDeclarations : List String := [
  {linked}]

'''


def _render_linked_tree(*tree_inputs):
    return (_render_linked_tree_prefix(*tree_inputs) + '''theorem original_linked_tree :
    checkOriginalW39LinkedTree defaultLimits providerBytes original packet provider linkedProvider earlier inputs
      claim study selectedClaim originalOwnerDeclarations linkedOwnerDeclarations = true := by
  decide +kernel

#print axioms original_linked_tree

end GeoLean.W39PublishedLinkedTree
''').encode("utf-8")


def _expected_linked_types(symbols):
    provider = {row["original_name"]: row for row in symbols[0]}
    require(all(name in provider for name in ("Relation", "Comparison", "Conjunction")), _LINKED_TREE_CODE)
    statement = _expected_statement_types(symbols)

    def linked(name):
        return name if name == "Rational" else provider[name]["linked_name"]

    for call in statement["calls"]:
        call["arguments"] = list(map(linked, call["arguments"]))
    return {
        "provider_nominals": [provider[name] for name in ("Relation", "Comparison", "Conjunction")],
        "provider_returns": [
            {"function": linked(name), "arguments": list(map(linked, arguments)), "result": linked(result)}
            for name, arguments, result in _PROVIDER_RETURN_TYPES
        ],
        "statement": statement,
        "owner_functions": [
            {"function": name, "parameter": parameter, "result": result}
            for name, parameter, result in _OWNER_FUNCTION_TYPES
        ],
        "owner_bindings": [{"binding": name, "type": type_name} for name, type_name in _OWNER_BINDING_TYPES],
        "claim_inputs": [{"input": name, "type": type_name} for name, type_name in _CLAIM_INPUT_TYPES],
        "claim_roles": [
            {"property": name, "reference": reference, "type": type_name}
            for name, reference, type_name in _CLAIM_ROLE_TYPES
        ],
        "study": _STUDY_PROPERTY_TYPES,
    }


def _render_linked_types(tree_inputs, expected, protocol_excerpt):
    prefix = _render_linked_tree_prefix(*tree_inputs)

    def symbol(row):
        return _symbol_term(row, _LINKED_TREE_CODE)

    enum = expected["provider_nominals"][0]["linked_name"]

    def type_term(name):
        if name == "Rational":
            return ".rational"
        tag = ".enumeration" if name == enum else ".record"
        return f"{tag} {json.dumps(name)}"

    def arguments(values):
        return "[" + ", ".join(map(type_term, values)) + "]"

    def tuple_terms(rows, opening, closing):
        return ", ".join(opening + ", ".join(map(json.dumps, row)) + closing for row in rows)

    nominals = ", ".join(map(symbol, expected["provider_nominals"]))
    returns = ",\n     ".join(
        f'⟨{json.dumps(row["function"])}, {arguments(row["arguments"])}, {type_term(row["result"])}⟩'
        for row in expected["provider_returns"]
    )
    owner = symbol(expected["statement"]["owner_record"])
    calls = ",\n      ".join(
        f'⟨{symbol(row["function"])}, {arguments(row["arguments"])}, {symbol(row["result"])}⟩'
        for row in expected["statement"]["calls"]
    )
    owner_functions = tuple_terms(_OWNER_FUNCTION_TYPES, "⟨", "⟩")
    owner_bindings = tuple_terms(_OWNER_BINDING_TYPES, "(", ")")
    claim_inputs = tuple_terms(_CLAIM_INPUT_TYPES, "(", ")")
    claim_roles = tuple_terms(_CLAIM_ROLE_TYPES, "⟨", "⟩")
    return (prefix + f'''private def protocolSchema : List UInt8 := [{", ".join(map(str, protocol_excerpt))}]

private def expectedTypes : LinkedRelativityTyping :=
  ⟨[{nominals}],
   [{returns}],
   ⟨{owner}, [
      {calls}]⟩,
   [{owner_functions}],
   [{owner_bindings}],
   ⟨[{claim_inputs}], [{claim_roles}]⟩,
   ⟨"assurance_plan", "AssurancePlan", 0, ["invariance"], "protocol", "intended_use", "String",
     "relativity-invariant"⟩⟩

theorem original_linked_types :
    deriveOriginalW39LinkedTypes defaultLimits providerBytes original packet provider linkedProvider earlier inputs
      claim study selectedClaim protocolSchema originalOwnerDeclarations linkedOwnerDeclarations = some expectedTypes := by
  decide +kernel

#print axioms original_linked_types

end GeoLean.W39PublishedLinkedTypes
''').encode("utf-8")


def prepare_publication(raw, *, expected_publication, expected_request, original,
                        first_record=False, first_function_header=False, first_function_body=False,
                        second_function=False, first_typed_let=False, call_let=False, equality_let=False,
                        conjunction_let=False, evidence_inputs=False, claim=False, study=False,
                        provider_enum=False, provider_records=False, provider_functions=False, provider_links=False,
                        symbol_lock=False, linked_claim=False, linked_provider=False, linked_tree=False,
                        provider_types=False, owner_function_types=False, owner_binding_types=False,
                        claim_role_types=False, statement_types=False, study_types=False, linked_types=False,
                        protocol_schema_source=None, expected_protocol_schema=None):
    """Select one original publication and prepare a scoped syntax proof."""
    require(sum((first_record, first_function_header, first_function_body,
                 second_function, first_typed_let, call_let, equality_let, conjunction_let,
                 evidence_inputs, claim, study, provider_enum, provider_records, provider_functions,
                 provider_links, symbol_lock, linked_claim, linked_provider, linked_tree, provider_types,
                 owner_function_types, owner_binding_types, claim_role_types, statement_types, study_types,
                 linked_types)) <= 1,
            _CODE + "_PROOF_SELECTION")
    code = _CODE + "_PUBLICATION"
    require(type(raw) is bytes and raw_digest(raw) == expected_publication and _pin(expected_request)
            and expected_publication != expected_request, code)
    marker = _fields(decode(raw, _LIMITS), (
        "format", "status", "candidate", "source_commit", "request_task", "formal_handoff", "roles",
        "parser_limits", "module_lock_sha256", "scope", "authority", "required_originals",
    ), code)
    candidate = _fields(marker["candidate"], ("source_digest", "build_digest", "registry_digest"), code)
    authority = _fields(marker["authority"], _AUTHORITY, code)
    require(raw == canonical(marker, _LIMITS) and marker["format"] in (PUBLICATION, LINKED_PUBLICATION)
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
    rows, lock = _module_material(marker, files, identity)
    span, body_start, declarations = _expected_import(files, rows[1], identity, require_canonical=linked_tree or linked_types)
    provider_ast = linked_ast = None
    if marker["format"] == LINKED_PUBLICATION:
        provider_ast, linked_ast = _check_link_projections(files, rows, lock)
    require(not linked_claim or linked_ast is not None, _LINKED_CLAIM_CODE)
    require(not linked_provider or linked_ast is not None, _LINKED_PROVIDER_CODE)
    require(not (linked_tree or linked_types) or linked_ast is not None, _LINKED_TREE_CODE)
    require(not provider_types or provider_ast is not None, _PROVIDER_TYPES_CODE)
    require(not (statement_types or study_types) or provider_ast is not None, _STATEMENT_TYPES_CODE)
    schema_needed = study_types or linked_types
    require(schema_needed == (protocol_schema_source is not None) == (expected_protocol_schema is not None),
            _PROTOCOL_SCHEMA_CODE + "_SELECTION")
    if schema_needed:
        protocol_excerpt, protocol_material = _protocol_schema_material(protocol_schema_source, expected_protocol_schema)
        stored[expected_protocol_schema] = protocol_schema_source
        stored[raw_digest(protocol_excerpt)] = protocol_excerpt
    prepare_symbol_lock = symbol_lock or linked_claim or linked_tree or statement_types or schema_needed
    prepare_study = study or prepare_symbol_lock
    prepare_claim = claim or prepare_study or provider_links or claim_role_types
    prepare_inputs = evidence_inputs or prepare_claim
    prepare_conjunction = conjunction_let or prepare_inputs or owner_binding_types
    prepare_equality = equality_let or prepare_conjunction
    prepare_call = call_let or prepare_equality
    prepare_typed_let = first_typed_let or prepare_call
    prepare_second_function = second_function or prepare_typed_let or owner_function_types
    if provider_types:
        provider_source = files["logic_source"]
        provider_projection = _project_provider_declarations(provider_ast["declarations"], len(provider_source))
        source = _render_provider_types(provider_source, provider_projection)
        scoped = {
            "format": PROVIDER_TYPES_RESULT, "status": "PREPARED_PROVIDER_TYPES_PROOF",
            "source_provider_projection": provider_projection,
            "expected_provider_return_types": [
                {"function": name, "arguments": list(arguments), "result": result}
                for name, arguments, result in _PROVIDER_RETURN_TYPES
            ],
            "declarations": ["GeoLean.W39PublishedProviderTypes.original_provider_return_types"],
        }
    elif linked_provider:
        symbols = _selected_symbol_lock(lock, *rows)
        declarations = linked_ast["declarations"]
        require(len(declarations) == len(lock["symbols"]), _LINKED_PROVIDER_CODE)
        size = rows[0]["source_bytes"]
        original_provider = _project_provider_declarations(provider_ast["declarations"], size)
        selected_provider = _project_provider_declarations(declarations[:len(symbols[0])], size)
        source = _render_linked_provider(files, rows, symbols, original_provider, selected_provider)
        scoped = {
            "format": LINKED_PROVIDER_RESULT, "status": "PREPARED_LINKED_PROVIDER_PROOF",
            "expected_provider_symbols": symbols[0], "source_provider_projection": original_provider,
            "expected_linked_provider": selected_provider,
            "declarations": ["GeoLean.W39PublishedLinkedProvider.original_linked_provider"],
        }
    elif provider_enum or provider_records or provider_functions:
        provider_source = files["logic_source"]
        enum = _expected_provider_enum(provider_source)
        scoped = {"provider_owner": 0, "expected_provider_enum": enum}
        if provider_records or provider_functions:
            records = _expected_provider_records(provider_source, enum["span"]["end"])
            scoped["expected_provider_records"] = records
            if provider_functions:
                functions = _expected_provider_functions(provider_source, records[-1]["span"]["end"])
                source = _render_provider_functions(provider_source, enum, *records, functions)
                scoped.update(format=PROVIDER_FUNCTIONS_RESULT, status="PREPARED_PROVIDER_FUNCTIONS_PROOF",
                              expected_provider_functions=functions,
                              declarations=["GeoLean.W39PublishedProviderFunctions.original_provider_functions"])
            else:
                source = _render_provider_records(provider_source, enum, *records)
                scoped.update(format=PROVIDER_RECORDS_RESULT, status="PREPARED_PROVIDER_RECORDS_PROOF",
                              declarations=["GeoLean.W39PublishedProviderRecords.original_provider_records"])
        else:
            source = _render_provider_enum(provider_source, enum)
            scoped.update(format=PROVIDER_ENUM_RESULT, status="PREPARED_PROVIDER_ENUM_PROOF",
                          declarations=["GeoLean.W39PublishedProviderEnum.original_provider_enum"])
    elif first_function_header or first_function_body or prepare_second_function:
        owner_source = files["original_source"]
        source_size = len(owner_source)
        require(len(declarations) >= 2, _FUNCTION_CODE)
        record = _expected_record(declarations[0], source_size, body_start)
        header = _expected_function_header(declarations[1], source_size, record["span"]["end"])
        scoped = {"preceding_record": record, "expected_following_function_header": header}
        if first_function_header:
            source = _render_function_header(owner_source, record, header)
            scoped.update(format=FUNCTION_RESULT, status="PREPARED_FUNCTION_HEADER_PROOF",
                          declarations=["GeoLean.W39PublishedFunctionHeader.original_following_function_header"])
        else:
            body, term = _expected_function_body(declarations[1], source_size)
            scoped["expected_following_function_body"] = body
            if prepare_second_function:
                require(len(declarations) >= 3, _SECOND_CODE)
                second = declarations[2]
                second_header = _expected_function_header(second, source_size, body["declaration_span"]["end"],
                                                          _SECOND_CODE)
                second_body, second_term = _expected_function_body(second, source_size, "binary", _SECOND_CODE)
                scoped.update(expected_second_function_header=second_header, expected_second_function_body=second_body)
                if prepare_typed_let:
                    require(len(declarations) >= 4, _TYPED_LET_CODE)
                    binding, binding_term = _expected_typed_let(declarations[3], source_size,
                                                               second_body["declaration_span"]["end"])
                    scoped["expected_first_typed_let"] = binding
                    if prepare_call:
                        require(len(declarations) >= 5, _CALL_LET_CODE)
                        call_binding, call_term = _expected_untyped_let(
                            declarations[4], source_size, binding["span"]["end"], "call", _CALL_LET_CODE,
                        )
                        scoped["expected_call_let"] = call_binding
                        if prepare_equality:
                            require(len(declarations) >= 6, _EQUALITY_LET_CODE)
                            equality_binding, equality_term = _expected_untyped_let(
                                declarations[5], source_size, call_binding["span"]["end"], "binary", _EQUALITY_LET_CODE,
                            )
                            scoped["expected_equality_let"] = equality_binding
                            if prepare_conjunction:
                                require(len(declarations) >= 7, _CONJUNCTION_LET_CODE)
                                ordering, ordering_term = _expected_untyped_let(
                                    declarations[6], source_size, equality_binding["span"]["end"], "binary",
                                    _CONJUNCTION_LET_CODE,
                                )
                                scoped["expected_conjunction_let"] = ordering
                                if prepare_inputs:
                                    inputs, input_terms = _expected_evidence_inputs(
                                        declarations[7:11], source_size, ordering["span"]["end"],
                                    )
                                    scoped["expected_evidence_inputs"] = inputs
                                    if prepare_claim:
                                        require(len(declarations) >= 12, _CLAIM_CODE)
                                        claim_block, claim_term = _expected_scientific_block(
                                            declarations[11], source_size, inputs[-1]["span"]["end"], "claim", _CLAIM_CODE,
                                        )
                                        scoped["expected_claim"] = claim_block
                                        if provider_links:
                                            provider = files["logic_source"]
                                            enum = _expected_provider_enum(provider)
                                            records = _expected_provider_records(provider, enum["span"]["end"])
                                            functions = _expected_provider_functions(provider, records[-1]["span"]["end"])
                                            symbols = _selected_provider_symbols(files["module_lock"], *rows)
                                            references = _expected_provider_links(rows[0]["source_sha256"])
                                            prefix = _render_typed_let_prefix(
                                                owner_source, record, header, term, second_header, second_term, binding_term,
                                                method="ProviderFunctionSource", namespace="GeoLean.W39PublishedProviderLinks",
                                            )
                                            source = _render_provider_links(
                                                prefix, call_term, equality_term, ordering_term, input_terms, claim_term,
                                                provider, enum, records, functions, rows, symbols, references,
                                            )
                                            scoped.update(
                                                format=PROVIDER_LINKS_RESULT, status="PREPARED_PROVIDER_LINKS_PROOF",
                                                expected_provider_symbols=symbols, expected_qualified_references=references,
                                                declarations=["GeoLean.W39PublishedProviderLinks.original_provider_claim_links"],
                                            )
                                        elif prepare_study:
                                            require(len(declarations) == 13, _STUDY_CODE)
                                            study_block, study_term = _expected_scientific_block(
                                                declarations[12], source_size, claim_block["span"]["end"], "study", _STUDY_CODE,
                                            )
                                            scoped["expected_study"] = study_block
                                            if prepare_symbol_lock:
                                                provider = files["logic_source"]
                                                symbols = _selected_symbol_lock(lock, *rows)
                                                namespace = "GeoLean.W39PublishedSymbolLock"
                                                if linked_tree or statement_types or schema_needed:
                                                    namespace = "GeoLean.W39PublishedStudyTypes"
                                                    if linked_tree:
                                                        namespace = "GeoLean.W39PublishedLinkedTree"
                                                    elif statement_types:
                                                        namespace = "GeoLean.W39PublishedStatementTypes"
                                                    elif linked_types:
                                                        namespace = "GeoLean.W39PublishedLinkedTypes"
                                                    provider_projection = _project_provider_declarations(
                                                        provider_ast["declarations"], len(provider),
                                                    )
                                                    enum = provider_projection["enum"]
                                                    records = provider_projection["records"]
                                                    functions = provider_projection["functions"]
                                                else:
                                                    enum = _expected_provider_enum(provider)
                                                    records = _expected_provider_records(provider, enum["span"]["end"])
                                                    functions = _expected_provider_functions(provider, records[-1]["span"]["end"])
                                                    if linked_claim:
                                                        namespace = "GeoLean.W39PublishedLinkedClaim"
                                                prefix = _render_typed_let_prefix(
                                                    owner_source, record, header, term, second_header, second_term, binding_term,
                                                    method="ProviderFunctionSource", namespace=namespace,
                                                )
                                                render_inputs = (
                                                    prefix, call_term, equality_term, ordering_term, input_terms,
                                                    claim_term, study_term, provider, enum, records, functions,
                                                    lock, rows, symbols,
                                                )
                                                scoped.update(
                                                    expected_provider_symbols=symbols[0], expected_root_symbols=symbols[1],
                                                )
                                                if study_types:
                                                    source = _render_study_types(*render_inputs, protocol_excerpt)
                                                    scoped.update(
                                                        format=STUDY_TYPES_RESULT,
                                                        status="PREPARED_STUDY_PROPERTY_TYPES_PROOF",
                                                        protocol_schema=protocol_material,
                                                        expected_study_property_types=_STUDY_PROPERTY_TYPES,
                                                        declarations=["GeoLean.W39PublishedStudyTypes.original_study_property_types"],
                                                    )
                                                elif statement_types:
                                                    expected = _expected_statement_types(symbols)
                                                    source = _render_statement_types(*render_inputs, expected)
                                                    scoped.update(
                                                        format=STATEMENT_TYPES_RESULT,
                                                        status="PREPARED_IMPORTED_STATEMENT_TYPES_PROOF",
                                                        expected_imported_statement_types=expected,
                                                        source_provider_projection=provider_projection,
                                                        declarations=["GeoLean.W39PublishedStatementTypes.original_imported_statement_types"],
                                                    )
                                                elif linked_claim or linked_tree or linked_types:
                                                    linked_block, linked_term = _expected_linked_claim(
                                                        linked_ast, symbols[1], source_size, inputs[-1]["span"]["end"],
                                                    )
                                                    scoped["expected_linked_claim"] = linked_block
                                                    if linked_tree or linked_types:
                                                        provider_count = len(symbols[0])
                                                        linked_provider_projection = _project_provider_declarations(
                                                            linked_ast["declarations"][:provider_count], len(provider),
                                                        )
                                                        retained = _retained_owner_declarations(
                                                            declarations, linked_ast, provider_count, len(symbols[1]),
                                                        )
                                                        tree_inputs = (
                                                            *render_inputs, linked_term, linked_provider_projection, retained,
                                                        )
                                                        scoped.update(
                                                            source_provider_projection=provider_projection,
                                                            expected_linked_provider=linked_provider_projection,
                                                            retained_owner_declarations=[
                                                                {"linked_index": index, "name": name, **_index(raw)}
                                                                for index, name, raw, _ in retained
                                                            ],
                                                        )
                                                        if linked_types:
                                                            expected = _expected_linked_types(symbols)
                                                            source = _render_linked_types(tree_inputs, expected, protocol_excerpt)
                                                            scoped.update(
                                                                format=LINKED_TYPES_RESULT,
                                                                status="PREPARED_LINKED_TYPES_PROOF",
                                                                protocol_schema=protocol_material,
                                                                expected_linked_types=expected,
                                                                declarations=["GeoLean.W39PublishedLinkedTypes.original_linked_types"],
                                                            )
                                                        else:
                                                            source = _render_linked_tree(*tree_inputs)
                                                            scoped.update(
                                                                format=LINKED_TREE_RESULT, status="PREPARED_LINKED_TREE_PROOF",
                                                                declarations=["GeoLean.W39PublishedLinkedTree.original_linked_tree"],
                                                            )
                                                    else:
                                                        source = _render_linked_claim(*render_inputs, linked_term)
                                                        scoped.update(
                                                            format=LINKED_CLAIM_RESULT, status="PREPARED_LINKED_CLAIM_PROOF",
                                                            declarations=["GeoLean.W39PublishedLinkedClaim.original_linked_claim"],
                                                        )
                                                else:
                                                    source = _render_symbol_lock(*render_inputs)
                                                    scoped.update(
                                                        format=SYMBOL_LOCK_RESULT, status="PREPARED_SYMBOL_LOCK_PROOF",
                                                        declarations=["GeoLean.W39PublishedSymbolLock.original_symbol_lock"],
                                                    )
                                            else:
                                                prefix = _render_typed_let_prefix(
                                                    owner_source, record, header, term, second_header, second_term, binding_term,
                                                    method="StudySource", namespace="GeoLean.W39PublishedStudy",
                                                )
                                                source = _render_study(
                                                    prefix, call_term, equality_term, ordering_term, input_terms,
                                                    claim_term, study_term,
                                                )
                                                scoped.update(format=STUDY_RESULT, status="PREPARED_STUDY_PROOF",
                                                              declarations=["GeoLean.W39PublishedStudy.original_study"])
                                        elif claim_role_types:
                                            prefix = _render_typed_let_prefix(
                                                owner_source, record, header, term, second_header, second_term, binding_term,
                                                method="ClaimSource", namespace="GeoLean.W39PublishedClaimRoleTypes",
                                            )
                                            source = _render_claim_role_types(
                                                prefix, call_term, equality_term, ordering_term, input_terms, claim_term,
                                            )
                                            scoped.update(
                                                format=CLAIM_ROLE_TYPES_RESULT, status="PREPARED_CLAIM_ROLE_TYPES_PROOF",
                                                expected_claim_input_types=[
                                                    {"input": name, "type": nominal_type}
                                                    for name, nominal_type in _CLAIM_INPUT_TYPES
                                                ],
                                                expected_claim_roles=[
                                                    {"property": name, "reference": reference, "type": nominal_type}
                                                    for name, reference, nominal_type in _CLAIM_ROLE_TYPES
                                                ],
                                                declarations=["GeoLean.W39PublishedClaimRoleTypes.original_claim_role_types"],
                                            )
                                        else:
                                            prefix = _render_typed_let_prefix(
                                                owner_source, record, header, term, second_header, second_term, binding_term,
                                                method="ClaimSource", namespace="GeoLean.W39PublishedClaim",
                                            )
                                            source = _render_claim(
                                                prefix, call_term, equality_term, ordering_term, input_terms, claim_term,
                                            )
                                            scoped.update(format=CLAIM_RESULT, status="PREPARED_CLAIM_PROOF",
                                                          declarations=["GeoLean.W39PublishedClaim.original_claim"])
                                    else:
                                        prefix = _render_typed_let_prefix(
                                            owner_source, record, header, term, second_header, second_term, binding_term,
                                            method="EvidenceInputSource", namespace="GeoLean.W39PublishedEvidenceInputs",
                                        )
                                        source = _render_evidence_inputs(
                                            prefix, call_term, equality_term, ordering_term, input_terms,
                                        )
                                        scoped.update(
                                            format=EVIDENCE_INPUTS_RESULT, status="PREPARED_EVIDENCE_INPUTS_PROOF",
                                            declarations=["GeoLean.W39PublishedEvidenceInputs.original_evidence_inputs"],
                                        )
                                elif owner_binding_types:
                                    prefix = _render_typed_let_prefix(
                                        owner_source, record, header, term, second_header, second_term, binding_term,
                                        method="ConjunctionLetSource", namespace="GeoLean.W39PublishedOwnerBindingTypes",
                                    )
                                    source = _render_owner_binding_types(prefix, call_term, equality_term, ordering_term)
                                    scoped.update(
                                        format=OWNER_BINDING_TYPES_RESULT, status="PREPARED_OWNER_BINDING_TYPES_PROOF",
                                        expected_owner_binding_types=[
                                            {"binding": name, "type": binding_type}
                                            for name, binding_type in _OWNER_BINDING_TYPES
                                        ],
                                        declarations=["GeoLean.W39PublishedOwnerBindingTypes.original_owner_binding_types"],
                                    )
                                else:
                                    prefix = _render_typed_let_prefix(
                                        owner_source, record, header, term, second_header, second_term, binding_term,
                                        method="ConjunctionLetSource", namespace="GeoLean.W39PublishedConjunctionLet",
                                    )
                                    source = _render_conjunction_let(prefix, call_term, equality_term, ordering_term)
                                    scoped.update(
                                        format=CONJUNCTION_LET_RESULT, status="PREPARED_CONJUNCTION_LET_PROOF",
                                        declarations=["GeoLean.W39PublishedConjunctionLet.original_conjunction_let"],
                                    )
                            else:
                                prefix = _render_typed_let_prefix(
                                    owner_source, record, header, term, second_header, second_term, binding_term,
                                    method="EqualityLetSource", namespace="GeoLean.W39PublishedEqualityLet",
                                )
                                source = _render_equality_let(prefix, call_term, equality_term)
                                scoped.update(format=EQUALITY_LET_RESULT, status="PREPARED_EQUALITY_LET_PROOF",
                                              declarations=["GeoLean.W39PublishedEqualityLet.original_equality_let"])
                        else:
                            prefix = _render_typed_let_prefix(
                                owner_source, record, header, term, second_header, second_term, binding_term,
                                method="CallLetSource", namespace="GeoLean.W39PublishedCallLet",
                            )
                            source = _render_call_let(prefix, call_term)
                            scoped.update(format=CALL_LET_RESULT, status="PREPARED_CALL_LET_PROOF",
                                          declarations=["GeoLean.W39PublishedCallLet.original_call_let"])
                    else:
                        source = _render_first_typed_let(owner_source, record, header, term, second_header, second_term,
                                                         binding_term)
                        scoped.update(format=TYPED_LET_RESULT, status="PREPARED_FIRST_TYPED_LET_PROOF",
                                      declarations=["GeoLean.W39PublishedFirstTypedLet.original_first_typed_let"])
                elif owner_function_types:
                    source = _render_owner_function_types(owner_source, record, header, term, second_header, second_term)
                    scoped.update(
                        format=OWNER_FUNCTION_TYPES_RESULT, status="PREPARED_OWNER_FUNCTION_TYPES_PROOF",
                        expected_owner_function_types=[
                            {"function": name, "parameter": parameter, "result": result}
                            for name, parameter, result in _OWNER_FUNCTION_TYPES
                        ],
                        declarations=["GeoLean.W39PublishedOwnerFunctionTypes.original_owner_function_types"],
                    )
                else:
                    source = _render_second_function(owner_source, record, header, term, second_header, second_term)
                    scoped.update(format=SECOND_RESULT, status="PREPARED_SECOND_FUNCTION_PROOF",
                                  declarations=["GeoLean.W39PublishedSecondFunction.original_second_function"])
            else:
                source = _render_function_body(owner_source, record, header, term)
                scoped.update(format=BODY_RESULT, status="PREPARED_FUNCTION_BODY_PROOF",
                              declarations=["GeoLean.W39PublishedFunctionBody.original_following_function_body"])
    elif first_record:
        record = _expected_record(declarations[0], len(files["original_source"]), body_start)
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
    if marker["format"] == LINKED_PUBLICATION:
        result["publication_format"] = LINKED_PUBLICATION
    return result, source, {**stored, expected_publication: raw}


def _read_file(path, size, *, allow_empty=False):
    require(path.is_file() and path.resolve(strict=True) == path, _CODE + "_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(size + 1)
    require((allow_empty or len(raw) > 0) and len(raw) <= size, _CODE + "_ORIGINAL_LIMIT", path.name)
    return raw


def _attachment_reader(publication):
    directory = publication.parent / "store/attachment"
    require(directory.is_dir() and directory.resolve(strict=True) == directory, _CODE + "_STORE")

    def read(pin, size):
        return _read_file(directory / pin[7:9] / pin[9:], size, allow_empty=size == 0)

    return read


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    proof = parser.add_mutually_exclusive_group()
    proof.add_argument("--first-record", action="store_true", help="prepare the original first record proof")
    proof.add_argument("--first-function-header", action="store_true", help="prepare the following function header proof")
    proof.add_argument("--first-function-body", action="store_true", help="prepare the following function return-record proof")
    proof.add_argument("--second-function", action="store_true", help="prepare the original second function proof")
    proof.add_argument("--first-typed-let", action="store_true", help="prepare the original first typed binding proof")
    proof.add_argument("--call-let", action="store_true", help="prepare the original unannotated call binding proof")
    proof.add_argument("--equality-let", action="store_true", help="prepare the original invariant equality binding proof")
    proof.add_argument("--conjunction-let", action="store_true", help="prepare the original ordering conjunction proof")
    proof.add_argument("--evidence-inputs", action="store_true", help="prepare the original ordered evidence inputs proof")
    proof.add_argument("--claim", action="store_true", help="prepare the original invariance claim proof")
    proof.add_argument("--study", action="store_true", help="prepare the original relativity study through EOF")
    proof.add_argument("--provider-enum", action="store_true", help="prepare the original logic provider enum")
    proof.add_argument("--provider-records", action="store_true", help="prepare the original logic provider records")
    proof.add_argument("--provider-functions", action="store_true", help="prepare the original provider functions through EOF")
    proof.add_argument("--provider-links", action="store_true", help="prepare qualified claim links against the selected lock")
    proof.add_argument("--symbol-lock", action="store_true", help="prepare the complete original symbol lock proof")
    proof.add_argument("--linked-claim", action="store_true", help="prepare the original claim rewrite against linked v2 bytes")
    proof.add_argument("--linked-provider", action="store_true", help="prepare the first six linked v2 provider declarations")
    proof.add_argument("--linked-tree", action="store_true", help="prepare bounded correspondence for the complete v2 linked tree")
    proof.add_argument("--provider-types", action="store_true", help="prepare original provider return typing")
    proof.add_argument("--owner-function-types", action="store_true", help="prepare original owner function return typing")
    proof.add_argument("--owner-binding-types", action="store_true", help="prepare original lexical owner binding typing")
    proof.add_argument("--claim-role-types", action="store_true", help="prepare original evidence and claim-role typing")
    proof.add_argument("--statement-types", action="store_true", help="prepare original imported claim statement typing")
    proof.add_argument("--study-types", action="store_true", help="prepare original study property typing")
    schema = parser.add_mutually_exclusive_group()
    schema.add_argument("--protocol-schema-source", type=Path, help="host-selected original ValidationProtocol source")
    schema.add_argument("--protocol-schema-publication", type=Path, help="host-selected installed schema and checker observation")
    parser.add_argument("--protocol-schema-sha256", help="independent SHA-256 pin for the original schema source")
    parser.add_argument("--protocol-schema-publication-sha256", help="independent SHA-256 pin for the observation")
    proof.add_argument("--linked-types", action="store_true", help="prepare the complete selected v2 linked typing")
    parser.add_argument("--scicert-return-context", action="store_true",
                        help="retain the exact SciCert return context for a selected linked typing observation")
    args = parser.parse_args(argv)
    try:
        if args.scicert_return_context:
            require(args.linked_types and args.protocol_schema_publication is not None
                    and _pin(args.protocol_schema_publication_sha256), _CODE + "_RETURN_CONTEXT_SELECTION")
        publication = args.publication.absolute()
        original = _attachment_reader(publication)
        publication_raw = _read_file(publication, _LIMITS.bytes)
        selection_code = _PROTOCOL_SCHEMA_CODE + "_SELECTION"
        require(raw_digest(publication_raw) == args.publication_sha256, _CODE + "_PUBLICATION")
        companion = args.protocol_schema_publication
        companion_pin = args.protocol_schema_publication_sha256
        protocol_pin = args.protocol_schema_sha256
        protocol_source = None
        if companion is not None:
            require(protocol_pin is None and _pin(companion_pin) and (args.linked_types or args.study_types), selection_code)
            companion = companion.absolute()
            protocol_source, schema_observation, schema_originals = _read_observed_protocol_schema(
                publication_raw, _read_file(companion, _LIMITS.bytes), companion_pin, _attachment_reader(companion),
            )
            protocol_pin = schema_observation["roles"]["protocol_schema"]["sha256"]
        else:
            require(companion_pin is None, selection_code)
            if args.protocol_schema_source is not None:
                protocol_source = _read_file(args.protocol_schema_source.absolute(), _PROTOCOL_SCHEMA_BYTES)
        result, source, originals = prepare_publication(
            publication_raw, expected_publication=args.publication_sha256,
            expected_request=args.request_sha256, original=original, first_record=args.first_record,
            first_function_header=args.first_function_header, first_function_body=args.first_function_body,
            second_function=args.second_function, first_typed_let=args.first_typed_let, call_let=args.call_let,
            equality_let=args.equality_let, conjunction_let=args.conjunction_let, evidence_inputs=args.evidence_inputs,
            claim=args.claim, study=args.study, provider_enum=args.provider_enum,
            provider_records=args.provider_records, provider_functions=args.provider_functions,
            provider_links=args.provider_links, symbol_lock=args.symbol_lock, linked_claim=args.linked_claim,
            linked_provider=args.linked_provider, linked_tree=args.linked_tree,
            provider_types=args.provider_types, owner_function_types=args.owner_function_types,
            owner_binding_types=args.owner_binding_types, claim_role_types=args.claim_role_types,
            statement_types=args.statement_types, study_types=args.study_types, linked_types=args.linked_types,
            protocol_schema_source=protocol_source, expected_protocol_schema=protocol_pin,
        )
        if companion is not None:
            result["protocol_schema"]["installed_observation"] = schema_observation
            originals.update(schema_originals)
        if args.scicert_return_context:
            syntax = decode(publication_raw, _LIMITS)
            execution = {key: syntax[key] for key in ("parser_limits", "module_lock_sha256")}
            execution["language_check"] = schema_observation["language_check"]
            result["scicert_return_context"] = {
                "check_id": "W39-LANG01", "candidate": syntax["candidate"], "source_commit": syntax["source_commit"],
                "profile": syntax["scope"], "publication_sha256": args.publication_sha256,
                "proof_request_sha256": args.request_sha256,
                "original_inventory_sha256": raw_digest(canonical(syntax["roles"], _LIMITS)),
                "execution_sha256": raw_digest(canonical(execution, _LIMITS)), "public_check_sha256": companion_pin,
            }
        marker = canonical(result, _LIMITS)
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".w39-imports-", dir=output.parent) as temporary:
            staged = Path(temporary) / "prepared"
            store = ContentStore(staged / "store")
            for content in originals.values():
                store.put_attachment(content)
            if args.linked_types:
                source_name, marker_name = "LinkedTypesInput.lean", LINKED_TYPES_MARKER
            elif args.study_types:
                source_name, marker_name = "StudyPropertyTypesInput.lean", STUDY_TYPES_MARKER
            elif args.statement_types:
                source_name, marker_name = "ImportedStatementTypesInput.lean", STATEMENT_TYPES_MARKER
            elif args.claim_role_types:
                source_name, marker_name = "ClaimRoleTypesInput.lean", CLAIM_ROLE_TYPES_MARKER
            elif args.owner_binding_types:
                source_name, marker_name = "OwnerBindingTypesInput.lean", OWNER_BINDING_TYPES_MARKER
            elif args.owner_function_types:
                source_name, marker_name = "OwnerFunctionTypesInput.lean", OWNER_FUNCTION_TYPES_MARKER
            elif args.provider_types:
                source_name, marker_name = "ProviderTypesInput.lean", PROVIDER_TYPES_MARKER
            elif args.linked_tree:
                source_name, marker_name = "LinkedTreeInput.lean", LINKED_TREE_MARKER
            elif args.linked_provider:
                source_name, marker_name = "LinkedProviderInput.lean", LINKED_PROVIDER_MARKER
            elif args.linked_claim:
                source_name, marker_name = "LinkedClaimInput.lean", LINKED_CLAIM_MARKER
            elif args.symbol_lock:
                source_name, marker_name = "SymbolLockInput.lean", SYMBOL_LOCK_MARKER
            elif args.provider_links:
                source_name, marker_name = "ProviderLinksInput.lean", PROVIDER_LINKS_MARKER
            elif args.provider_functions:
                source_name, marker_name = "ProviderFunctionsInput.lean", PROVIDER_FUNCTIONS_MARKER
            elif args.provider_records:
                source_name, marker_name = "ProviderRecordsInput.lean", PROVIDER_RECORDS_MARKER
            elif args.provider_enum:
                source_name, marker_name = "ProviderEnumInput.lean", PROVIDER_ENUM_MARKER
            elif args.study:
                source_name, marker_name = "StudyInput.lean", STUDY_MARKER
            elif args.claim:
                source_name, marker_name = "ClaimInput.lean", CLAIM_MARKER
            elif args.evidence_inputs:
                source_name, marker_name = "EvidenceInputsInput.lean", EVIDENCE_INPUTS_MARKER
            elif args.conjunction_let:
                source_name, marker_name = "ConjunctionLetInput.lean", CONJUNCTION_LET_MARKER
            elif args.equality_let:
                source_name, marker_name = "EqualityLetInput.lean", EQUALITY_LET_MARKER
            elif args.call_let:
                source_name, marker_name = "CallLetInput.lean", CALL_LET_MARKER
            elif args.first_typed_let:
                source_name, marker_name = "FirstTypedLetInput.lean", TYPED_LET_MARKER
            elif args.second_function:
                source_name, marker_name = "SecondFunctionInput.lean", SECOND_MARKER
            elif args.first_function_body:
                source_name, marker_name = "FunctionBodyInput.lean", BODY_MARKER
            elif args.first_function_header:
                source_name, marker_name = "FunctionHeaderInput.lean", FUNCTION_MARKER
            elif args.first_record:
                source_name, marker_name = "RecordInput.lean", RECORD_MARKER
            else:
                source_name, marker_name = "Input.lean", MARKER
            (staged / source_name).write_bytes(source)
            (staged / marker_name).write_bytes(marker)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
            staged.rename(output)
    except (OSError, VerificationError, ValueError, TypeError, KeyError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    print(raw_digest(marker))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
