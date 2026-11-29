"""Controls for selecting W39 originals without invoking the SciCert producer."""

import json
from pathlib import Path

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.store import ContentStore
from tools import prepare_scicert_syntax_publication as ingress


_SOURCE = (Path(__file__).resolve().parent / "fixtures/language_v1_original_imports/relativity.sci")
_PROVIDER = _SOURCE.with_name("logic.sci")
_REQUEST_ROLES = ("original_source", "case_registration", "language_grammar", "acceptance_findings")
_SCOPE = "SOURCE_BOUND_STATIC_TYPING"


@pytest.fixture
def publication(request):
    root = _SOURCE.read_bytes()
    provider = getattr(request, "param", b'language "1.0";\nmodule scicert.logic version "1.0";\n')
    files = {
        "original_source": root,
        "logic_source": provider,
        "case_registration": b"scoped case fixture",
        "language_grammar": b"archived grammar",
        "acceptance_findings": b"original fixture findings",
        "provider_grammar": b"selected provider grammar",
    }
    raw_request = {
        "format": "scicert-formal-proof-request/1",
        "task_id": "PROOF-REQUEST-W39-LANG01",
        "formal_task": "GL-W39-LANG01",
        "requested_handoff": "GL-W39-LANG01-HANDOFF",
        "original_publication_task": "W39-LANG01-PUBLISH-INPUTS",
        "scicert_intake_task": "GEOLEAN-IN-W39-LANG01",
        "candidate": {
            "language_version": "1.0",
            "input_identities": {
                **{role: {"path": role, "revision": "1" * 40, **ingress._index(files[role])}
                   for role in _REQUEST_ROLES},
                "module": "dogfood.relativity",
                "module_version": "1.0",
                "required_import": {"module": "scicert.logic", "version": "1.0", "alias": "logic"},
                "original_token_offsets": {
                    "import scicert.logic": 58, "record Separation": 175,
                    "claim invariance": 893, "study relativity_check": 1182,
                },
            },
        },
    }
    files["proof_request"] = canonical(raw_request)
    owner = {"name": "dogfood.relativity", "version": "1.0", "source_sha256": raw_digest(root)}
    imported = {"name": "scicert.logic", "version": "1.0", "source_sha256": raw_digest(provider)}
    lock = {
        "format": "scicert-v1-local-module-lock/1", "root": owner, "symbols": [],
        "modules": [{**imported, "source_bytes": len(provider), "imports": []},
                    {**owner, "source_bytes": len(root), "imports": [{"namespace": "logic", **imported}]}],
        "linked_ast_sha256": raw_digest(b"linked fixture"),
        "semantic_preservation_proved": False, "scientific_qualification_established": False,
    }
    files["module_lock"] = json.dumps(lock, indent=2).encode()
    resolved = raw_digest(canonical(lock))
    ast = {
        "language": "1.0", **owner,
        "declarations": [
            {"kind": "import", "fields": {"name": "scicert.logic", "version": "1.0", "alias": "logic"},
             "span": {"start": 58, "end": 102, "line": 4, "column": 1}},
            {"kind": "record", "span": {"start": 175}},
        ],
    }
    files["positioned_ast"] = canonical(ast)
    candidate = {role: raw_digest(role.encode()) for role in ("source_digest", "build_digest", "registry_digest")}
    authority = dict.fromkeys(ingress._AUTHORITY, False)
    required = {"typed_inputs": "OPEN"}
    files["static_admission"] = canonical({
        "format": "scicert-df01-relativity-admission/1", "status": "OPEN", "scope": _SCOPE,
        "authority": authority, "required_originals": required,
        "module_lock": {"reconstructed": lock, "resolved_sha256": resolved,
                        "selected_original_sha256": raw_digest(files["module_lock"]), "supplied_original_matches": True},
    })
    files["selection"] = canonical({
        "format": ingress.SELECTION, "candidate": candidate, "source_commit": "1" * 40,
        **{role: {"path": role, "sha256": raw_digest(files[role])} for role in ingress._SELECTED},
    })
    marker = {
        "format": ingress.PUBLICATION, "status": "SCOPED_FRONT_END_ORIGINALS_PREPARED",
        "candidate": candidate, "source_commit": "1" * 40, "request_task": "PROOF-REQUEST-W39-LANG01",
        "formal_handoff": "GL-W39-LANG01-HANDOFF", "scope": _SCOPE, "authority": authority,
        "required_originals": required, "module_lock_sha256": resolved, "parser_limits": ingress._PARSER_LIMITS,
    }
    return marker, files


def prepare(marker, files, *, override=None, request=None, first_record=False,
            first_function_header=False, first_function_body=False, second_function=False,
            first_typed_let=False, call_let=False, equality_let=False, conjunction_let=False,
            evidence_inputs=False, claim=False, study=False, provider_enum=False, provider_records=False,
            provider_functions=False, provider_links=False, symbol_lock=False, linked_claim=False,
            linked_provider=False, linked_tree=False, provider_types=False, owner_function_types=False,
            owner_binding_types=False, claim_role_types=False, statement_types=False,
            study_types=False, linked_types=False, protocol_schema_source=None, expected_protocol_schema=None):
    raw = canonical({**marker, "roles": {name: ingress._index(data) for name, data in files.items()}})
    originals = {raw_digest(content): content for content in files.values()}
    originals.update(override or {})
    return ingress.prepare_publication(
        raw, expected_publication=raw_digest(raw), expected_request=request or raw_digest(files["proof_request"]),
        original=lambda pin, size: originals[pin][:size + 1], first_record=first_record,
        first_function_header=first_function_header, first_function_body=first_function_body,
        second_function=second_function, first_typed_let=first_typed_let, call_let=call_let,
        equality_let=equality_let, conjunction_let=conjunction_let, evidence_inputs=evidence_inputs,
        claim=claim, study=study, provider_enum=provider_enum, provider_records=provider_records,
        provider_functions=provider_functions, provider_links=provider_links, symbol_lock=symbol_lock,
        linked_claim=linked_claim, linked_provider=linked_provider, linked_tree=linked_tree,
        provider_types=provider_types, owner_function_types=owner_function_types,
        owner_binding_types=owner_binding_types, claim_role_types=claim_role_types,
        statement_types=statement_types, study_types=study_types, linked_types=linked_types,
        protocol_schema_source=protocol_schema_source, expected_protocol_schema=expected_protocol_schema,
    )


def test_prepares_original_prefix_and_keeps_full_proof_open(publication):
    marker, files = publication
    result, lean, retained = prepare(marker, files)
    assert result["format"] == ingress.RESULT and result["generated_source"] == ingress._index(lean)
    assert result["root_owner"] == 1 and result["provider_owner"] == 0
    assert result["expected_import_span"] == {"start": 58, "end": 102, "line": 4, "column": 1}
    assert b"checkOriginalImports defaultLimits ownerBytes nodes 1" in lean
    assert b"checkOriginalImports defaultLimits providerBytes nodes 0" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False
    assert all(retained[raw_digest(content)] == content for content in files.values())


def test_refuses_a_foreign_request_or_altered_provider(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_REQUEST"):
        prepare(marker, files, request=raw_digest(b"foreign request"))
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_ORIGINAL"):
        prepare(marker, files, override={raw_digest(files["logic_source"]): b"other provider"})


def test_refuses_a_republished_wrong_lock_or_import_span(publication):
    baseline, inputs = publication
    marker, files = baseline.copy(), inputs.copy()
    lock = json.loads(files["module_lock"])
    lock["modules"][1]["imports"][0]["version"] = "1.1"
    files["module_lock"] = canonical(lock)
    selection = json.loads(files["selection"])
    selection["module_lock"]["sha256"] = raw_digest(files["module_lock"])
    files["selection"] = canonical(selection)
    marker["module_lock_sha256"] = raw_digest(files["module_lock"])
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_LOCK"):
        prepare(marker, files)

    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][0]["span"]["start"] = 59
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_IMPORT"):
        prepare(marker, files)


def record_projection():
    def span(start, end, column):
        return {"start": start, "end": end, "line": 7, "column": column}

    def field(name, start, annotation_start, end, column):
        return {
            "kind": "parameter",
            "fields": {
                "name": name, "type": {"kind": "type", "fields": {"name": "Rational", "args": []},
                                       "span": span(annotation_start, end, column + annotation_start - start)},
            },
            "span": span(start, end, column),
        }

    return {
        "kind": "record",
        "fields": {"name": "Separation", "generics": [],
                   "members": [field("time", 195, 201, 209, 21), field("space", 211, 218, 226, 37)]},
        "span": span(175, 229, 1),
    }


def test_prepares_record_with_all_selected_field_and_type_spans(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][1] = record_projection()
    files["positioned_ast"] = canonical(ast)
    result, lean, _ = prepare(marker, files, first_record=True)
    assert result["format"] == ingress.RECORD_RESULT
    want = result["expected_first_record"]
    assert want["name"] == "Separation"
    assert [field["name"] for field in want["members"]] == ["time", "space"]
    assert [field["type"]["span"]["start"] for field in want["members"]] == [201, 218]
    assert b"checkOriginalFirstRecord defaultLimits original expected" in lean
    assert b"original_owner_import" not in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_record_scope_rejects_an_unadmitted_type_argument(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][1] = record_projection()
    ast["declarations"][1]["fields"]["members"][0]["fields"]["type"]["fields"]["args"] = ["unselected type"]
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_RECORD"):
        prepare(marker, files, first_record=True)


def function_projection():
    def span(start, end, line, column):
        return {"start": start, "end": end, "line": line, "column": column}

    def annotation(start, end, column):
        return {"kind": "type", "fields": {"name": "Separation", "args": []},
                "span": span(start, end, 8, column)}

    parameter = {"kind": "parameter", "fields": {"name": "event", "type": annotation(246, 256, 17)},
                 "span": span(239, 256, 8, 10)}
    return {
        "kind": "function",
        "fields": {"name": "boost", "generics": [], "parameters": [parameter], "result": annotation(261, 271, 32),
                   "effects": ["pure"], "limit": None,
                   "body": []},
        "span": span(230, 409, 8, 1),
    }


def test_prepares_following_function_but_excludes_body(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][1:] = [record_projection(), function_projection()]
    files["positioned_ast"] = canonical(ast)
    result, lean, _ = prepare(marker, files, first_function_header=True)
    assert result["format"] == ingress.FUNCTION_RESULT
    header = result["expected_following_function_header"]
    assert header["name"] == "boost" and header["span"]["end"] == 271
    assert header["parameter"]["name"] == "event"
    assert header["parameter"]["type"]["name"] == header["result"]["name"] == result["preceding_record"]["name"]
    assert "body" not in header
    assert b"checkOriginalFollowingFunctionHeader defaultLimits original record expected" in lean
    assert b"theorem original_first_record" not in lean and b"theorem original_owner_import" not in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_function_scope_rejects_an_extra_parameter(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    function = function_projection()
    function["fields"]["parameters"].append(function["fields"]["parameters"][0])
    ast["declarations"][1:] = [record_projection(), function]
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_FUNCTION_HEADER"):
        prepare(marker, files, first_function_header=True)


def function_body_projection():
    source = _SOURCE.read_bytes()

    def node(kind, start, spelling, **fields):
        end = start + len(spelling)
        assert source[start:end] == spelling
        return {"kind": kind, "fields": fields, "span": {
            "start": start, "end": end, "line": source.count(b"\n", 0, start) + 1,
            "column": start - source.rfind(b"\n", 0, start),
        }}

    def ratio(start, numerator, denominator):
        return node("binary", start, b"(" + numerator + b" / " + denominator + b")", op="/",
                    left=node("number", start + 1, numerator, text=numerator.decode()),
                    right=node("number", start + 5, denominator, text=denominator.decode()))

    def field(start, name):
        target = node("name", start, b"event", name="event")
        return node("field", start, b"event." + name, name=name.decode(), value=target)

    def member(start, name, other):
        subtraction = b"(event." + name + b" - (3 / 5) * event." + other + b")"
        value = b"(5 / 4) * " + subtraction
        expression_start = start + len(name) + 2
        subtraction_start = expression_start + len(b"(5 / 4) * ")
        product_start = subtraction_start + len(b"(event." + name + b" - ")
        product = node("binary", product_start, b"(3 / 5) * event." + other, op="*",
                       left=ratio(product_start, b"3", b"5"),
                       right=field(product_start + len(b"(3 / 5) * "), other))
        grouped = node("binary", subtraction_start, subtraction, op="-",
                       left=field(subtraction_start + 1, name), right=product)
        scaled = node("binary", expression_start, value, op="*",
                      left=ratio(expression_start, b"5", b"4"), right=grouped)
        return node("property", start, name + b": " + value, name=name.decode(), value=scaled)

    start = source.index(b"return {time:")
    result_start = start + len(b"return ")
    result_end = source.index(b"};", start) + 1
    value = node("record_value", result_start, source[result_start:result_end], members=[
        member(result_start + 1, b"time", b"space"),
        member(source.index(b"space: (5 / 4)", result_start), b"space", b"time"),
    ])
    return node("return", start, source[start:result_end + 1], value=value)


def with_function_body(files):
    ast = json.loads(files["positioned_ast"])
    function = function_projection()
    function["fields"]["body"] = [function_body_projection()]
    ast["declarations"][1:] = [record_projection(), function]
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_function_body_from_retained_positions(publication):
    marker, files = publication
    with_function_body(files)
    result, lean, originals = prepare(marker, files, first_function_body=True)
    body = result["expected_following_function_body"]
    assert result["format"] == ingress.BODY_RESULT
    assert body["declaration_span"]["end"] == 409
    assert body["return_statement"] == function_body_projection()
    assert [member["fields"]["name"] for member in body["return_statement"]["fields"]["value"]["fields"]["members"]] == [
        "time", "space",
    ]
    assert b"checkOriginalFollowingFunctionBody defaultLimits original record header expected" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_function_body_refuses_an_extra_statement(publication):
    marker, files = publication
    with_function_body(files)
    ast = json.loads(files["positioned_ast"])
    statements = ast["declarations"][2]["fields"]["body"]
    statements.append(statements[0])
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_FUNCTION_BODY"):
        prepare(marker, files, first_function_body=True)


def second_function_projection():
    source = _SOURCE.read_bytes()

    def node(kind, start, spelling, **fields):
        end = start + len(spelling)
        assert source[start:end] == spelling
        return {"kind": kind, "fields": fields, "span": {
            "start": start, "end": end, "line": source.count(b"\n", 0, start) + 1,
            "column": start - source.rfind(b"\n", 0, start),
        }}

    def square(start, name):
        value = node("name", start, b"event", name="event")
        field = node("field", start, b"event." + name, name=name.decode(), value=value)
        exponent = node("number", field["span"]["end"] + 3, b"2", text="2")
        return node("binary", start, b"event." + name + b" ^ 2", op="^", left=field, right=exponent)

    signature = b"fn interval_value(event: Separation) -> Rational"
    start = source.index(signature)
    parameter_start = start + signature.index(b"event")
    annotation = node("type", parameter_start + len(b"event: "), b"Separation", name="Separation", args=[])
    parameter = node("parameter", parameter_start, b"event: Separation", name="event", type=annotation)
    result = node("type", start + signature.index(b"Rational"), b"Rational", name="Rational", args=[])
    return_start = source.index(b"return event.space", start)
    expression_start = return_start + len(b"return ")
    expression = b"event.space ^ 2 - event.time ^ 2"
    value = node("binary", expression_start, expression, op="-", left=square(expression_start, b"space"),
                 right=square(expression_start + expression.index(b"event.time"), b"time"))
    body = node("return", return_start, b"return " + expression + b";", value=value)
    declaration_end = source.index(b"}", body["span"]["end"]) + 1
    return node("function", start, source[start:declaration_end], name="interval_value", generics=[],
                parameters=[parameter], result=result, effects=["pure"], limit=None, body=[body])


def with_second_function(files):
    with_function_body(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(second_function_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_second_function_with_primitive_result(publication):
    marker, files = publication
    with_second_function(files)
    result, lean, originals = prepare(marker, files, second_function=True)
    assert result["format"] == ingress.SECOND_RESULT
    second = result["expected_second_function_header"]
    assert second["name"] == "interval_value"
    assert second["parameter"]["type"]["name"] == result["preceding_record"]["name"] == "Separation"
    assert second["result"]["name"] == "Rational"
    body = result["expected_second_function_body"]
    assert body["return_statement"] == second_function_projection()["fields"]["body"][0]
    assert body["declaration_span"] == second_function_projection()["span"]
    assert b"checkOriginalSecondFunction defaultLimits original record firstHeader firstBody secondHeader secondBody" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_second_function_requires_both_selected_declarations(publication):
    marker, files = publication
    with_function_body(files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_SECOND_FUNCTION"):
        prepare(marker, files, second_function=True)


def first_typed_let_projection():
    source = _SOURCE.read_bytes()
    spelling = b"let original: Separation = {time: 1, space: 2};"
    start = source.index(spelling)

    def node(kind, fragment, **fields):
        offset = start + spelling.index(fragment)
        return {"kind": kind, "fields": fields, "span": {
            "start": offset, "end": offset + len(fragment), "line": source.count(b"\n", 0, offset) + 1,
            "column": offset - source.rfind(b"\n", 0, offset),
        }}

    annotation = node("type", b"Separation", name="Separation", args=[])
    time = node("property", b"time: 1", name="time", value=node("number", b"1", text="1"))
    space = node("property", b"space: 2", name="space", value=node("number", b"2", text="2"))
    value = node("record_value", b"{time: 1, space: 2}", members=[time, space])
    return node("let", spelling, name="original", type=annotation, value=value)


def with_first_typed_let(files):
    with_second_function(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(first_typed_let_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_first_typed_let_with_ordered_values(publication):
    marker, files = publication
    with_first_typed_let(files)
    result, lean, originals = prepare(marker, files, first_typed_let=True)
    assert result["format"] == ingress.TYPED_LET_RESULT
    binding = result["expected_first_typed_let"]
    original = first_typed_let_projection()
    assert binding["name"] == "original"
    assert binding["type"]["name"] == result["preceding_record"]["name"] == "Separation"
    assert binding["span"] == original["span"]
    assert binding["value"] == original["fields"]["value"]
    assert b"checkOriginalFirstTypedLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_first_typed_let_rejects_an_absent_local_annotation(publication):
    marker, files = publication
    with_first_typed_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][4]["fields"]["type"] = None
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_FIRST_TYPED_LET"):
        prepare(marker, files, first_typed_let=True)


def call_let_projection():
    source = _SOURCE.read_bytes()
    spelling = b"let transformed = boost(original);"
    start = source.index(spelling)

    def node(kind, fragment, **fields):
        offset = start + spelling.index(fragment)
        return {"kind": kind, "fields": fields, "span": {
            "start": offset, "end": offset + len(fragment), "line": source.count(b"\n", 0, offset) + 1,
            "column": offset - source.rfind(b"\n", 0, offset),
        }}

    callee = node("name", b"boost", name="boost")
    original = node("name", b"original", name="original")
    argument = node("argument", b"original", name=None, value=original)
    call = node("call", b"boost(original)", callee=callee, arguments=[argument])
    return node("let", spelling, name="transformed", type=None, value=call)


def with_call_let(files):
    with_first_typed_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(call_let_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_call_let_with_positional_argument(publication):
    marker, files = publication
    with_call_let(files)
    result, lean, originals = prepare(marker, files, call_let=True)
    assert result["format"] == ingress.CALL_LET_RESULT
    binding = result["expected_call_let"]
    original = call_let_projection()
    assert binding == {**original["fields"], "span": original["span"]}
    arguments = binding["value"]["fields"]["arguments"]
    assert arguments[0]["fields"]["name"] is binding["type"] is None
    assert b"checkOriginalCallLet defaultLimits original record firstHeader firstBody secondHeader secondBody binding" in lean
    assert b"[none] [(.name" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_call_let_rejects_a_supplied_annotation(publication):
    marker, files = publication
    with_call_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][5]["fields"]["type"] = first_typed_let_projection()["fields"]["type"]
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_CALL_LET"):
        prepare(marker, files, call_let=True)


def equality_let_projection():
    source = _SOURCE.read_bytes()
    comparison = b"interval_value(original) == interval_value(transformed)"
    spelling = b"let invariant_preserved = " + comparison + b";"
    start = source.index(spelling)

    def node(kind, fragment, search_start=0, **fields):
        offset = start + spelling.index(fragment, search_start)
        return {"kind": kind, "fields": fields, "span": {
            "start": offset, "end": offset + len(fragment), "line": source.count(b"\n", 0, offset) + 1,
            "column": offset - source.rfind(b"\n", 0, offset),
        }}

    def call(argument):
        expression = b"interval_value(" + argument + b")"
        cursor = spelling.index(expression)
        callee = node("name", b"interval_value", cursor, name="interval_value")
        value = node("name", argument, cursor, name=argument.decode())
        entry = node("argument", argument, cursor, name=None, value=value)
        return node("call", expression, cursor, callee=callee, arguments=[entry])

    value = node("binary", comparison, op="==", left=call(b"original"), right=call(b"transformed"))
    return node("let", spelling, name="invariant_preserved", type=None, value=value)


def with_equality_let(files):
    with_call_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(equality_let_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_equality_let_with_ordered_calls(publication):
    marker, files = publication
    with_equality_let(files)
    result, lean, originals = prepare(marker, files, equality_let=True)
    assert result["format"] == ingress.EQUALITY_LET_RESULT
    binding = result["expected_equality_let"]
    original = equality_let_projection()
    assert binding == {**original["fields"], "span": original["span"]}
    comparison = binding["value"]["fields"]
    assert comparison["op"] == "=="
    assert [
        comparison[side]["fields"]["arguments"][0]["fields"]["value"]["fields"]["name"]
        for side in ("left", "right")
    ] == ["original", "transformed"]
    assert b"checkOriginalEqualityLet defaultLimits original record firstHeader" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_equality_let_requires_original_adjacent_comparison(publication):
    marker, files = publication
    with_call_let(files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_EQUALITY_LET"):
        prepare(marker, files, equality_let=True)


def conjunction_let_projection():
    source = _SOURCE.read_bytes()
    expression = b"original.time > 0 and transformed.time < 0"
    spelling = b"let spacelike_order_changes = " + expression + b";"
    start = source.index(spelling)

    def node(kind, fragment, search_start=0, **fields):
        offset = start + spelling.index(fragment, search_start)
        return {"kind": kind, "fields": fields, "span": {
            "start": offset, "end": offset + len(fragment), "line": source.count(b"\n", 0, offset) + 1,
            "column": offset - source.rfind(b"\n", 0, offset),
        }}

    def comparison(owner, operator):
        field = owner + b".time"
        source_comparison = field + b" " + operator + b" 0"
        cursor = spelling.index(source_comparison)
        target = node("name", owner, cursor, name=owner.decode())
        projection = node("field", field, cursor, name="time", value=target)
        zero = node("number", b"0", cursor, text="0")
        return node("binary", source_comparison, cursor, op=operator.decode(), left=projection, right=zero)

    value = node("binary", expression, op="and",
                 left=comparison(b"original", b">"), right=comparison(b"transformed", b"<"))
    return node("let", spelling, name="spacelike_order_changes", type=None, value=value)


def with_conjunction_let(files):
    with_equality_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(conjunction_let_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_conjunction_let_with_ordered_comparisons(publication):
    marker, files = publication
    with_conjunction_let(files)
    result, lean, originals = prepare(marker, files, conjunction_let=True)
    assert result["format"] == ingress.CONJUNCTION_LET_RESULT
    binding = result["expected_conjunction_let"]
    original = conjunction_let_projection()
    assert binding == {**original["fields"], "span": original["span"]}
    expression = binding["value"]["fields"]
    assert expression["op"] == "and"
    assert [expression[side]["fields"]["op"] for side in ("left", "right")] == [">", "<"]
    assert b"checkOriginalConjunctionLet defaultLimits original record firstHeader" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_conjunction_let_requires_its_adjacent_binding(publication):
    marker, files = publication
    with_equality_let(files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_CONJUNCTION_LET"):
        prepare(marker, files, conjunction_let=True)


def evidence_inputs_projection():
    source = _SOURCE.read_bytes()

    def span(start, text):
        assert source[start:start + len(text)] == text
        return {
            "start": start, "end": start + len(text), "line": source.count(b"\n", 0, start) + 1,
            "column": start - source.rfind(b"\n", 0, start),
        }

    def declaration(name, type_name):
        text = b"input " + name + b": " + type_name + b";"
        start = source.index(text)
        annotation = {
            "kind": "type", "fields": {"name": type_name.decode(), "args": []},
            "span": span(start + text.index(type_name), type_name),
        }
        return {"kind": "input", "fields": {"name": name.decode(), "type": annotation}, "span": span(start, text)}

    return [
        declaration(b"checked_evidence", b"Certificate"),
        declaration(b"assumptions", b"AssumptionSet"),
        declaration(b"assurance_plan", b"AssurancePlan"),
        declaration(b"protocol", b"ValidationProtocol"),
    ]


def with_evidence_inputs(files):
    with_conjunction_let(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].extend(evidence_inputs_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_ordered_evidence_inputs(publication):
    marker, files = publication
    with_evidence_inputs(files)
    result, lean, originals = prepare(marker, files, evidence_inputs=True)
    assert result["format"] == ingress.EVIDENCE_INPUTS_RESULT
    inputs = result["expected_evidence_inputs"]
    original = evidence_inputs_projection()
    assert inputs == [
        {"name": item["fields"]["name"], "span": item["span"],
         "type": {"name": item["fields"]["type"]["fields"]["name"], "span": item["fields"]["type"]["span"]}}
        for item in original
    ]
    assert b"checkOriginalEvidenceInputs defaultLimits original earlier inputs" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_evidence_inputs_rejects_an_incomplete_roster(publication):
    marker, files = publication
    with_evidence_inputs(files)
    ast = json.loads(files["positioned_ast"])
    del ast["declarations"][-1]
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_EVIDENCE_INPUTS"):
        prepare(marker, files, evidence_inputs=True)


def claim_projection():
    source = _SOURCE.read_bytes()
    start = source.index(b"claim invariance {")

    def node(kind, position, fragment, **fields):
        end = position + len(fragment)
        assert source[position:end] == fragment
        return {"kind": kind, "fields": fields, "span": {
            "start": position, "end": end, "line": source.count(b"\n", 0, position) + 1,
            "column": position - source.rfind(b"\n", 0, position),
        }}

    def name(position, text):
        return node("name", position, text, name=text.decode())

    def field(position, owner, member):
        return node("field", position, owner + b"." + member, name=member.decode(), value=name(position, owner))

    def call(position, text, callee, *values):
        arguments = [
            {"kind": "argument", "fields": {"name": None, "value": value}, "span": value["span"]}
            for value in values
        ]
        return node("call", position, text, callee=callee, arguments=arguments)

    def interval(position, argument):
        callee = b"interval_value"
        argument_at = position + len(callee) + 1
        text = callee + b"(" + argument + b")"
        return call(position, text, name(position, callee), name(argument_at, argument))

    def property_start(label):
        return source.index(label + b" = ", start)

    def value_start(label):
        return property_start(label) + len(label) + len(b" = ")

    def property_node(label, value):
        position = property_start(label)
        end = value["span"]["end"]
        assert source[end:end + 1] == b";"
        return node("property", position, source[position:end + 1], name=label.decode(), value=value)

    conjunction_at = value_start(b"statement")
    equal_text = b"logic.equal(interval_value(original), interval_value(transformed))"
    equal_at = source.index(equal_text, conjunction_at)
    original_at = equal_at + equal_text.index(b"interval_value(original)")
    transformed_at = equal_at + equal_text.index(b"interval_value(transformed)")
    equal = call(equal_at, equal_text, field(equal_at, b"logic", b"equal"),
                 interval(original_at, b"original"), interval(transformed_at, b"transformed"))

    less_text = b"logic.less(transformed.time, 0)"
    less_at = source.index(less_text, equal_at)
    projection = field(less_at + len(b"logic.less("), b"transformed", b"time")
    zero = node("number", less_at + less_text.index(b"0"), b"0", text="0")
    less = call(less_at, less_text, field(less_at, b"logic", b"less"), projection, zero)
    end_of_conjunction = source.index(b");", less["span"]["end"]) + 1
    conjunction = call(conjunction_at, source[conjunction_at:end_of_conjunction],
                       field(conjunction_at, b"logic", b"and"), equal, less)

    kind = node("string", value_start(b"kind"), b'"mathematical"', value="mathematical")
    members = [
        property_node(b"kind", kind),
        property_node(b"subject", name(value_start(b"subject"), b"transformed")),
        property_node(b"statement", conjunction),
        property_node(b"assumptions", name(value_start(b"assumptions"), b"assumptions")),
        property_node(b"evidence", name(value_start(b"evidence"), b"checked_evidence")),
    ]
    end = source.index(b"}", members[-1]["span"]["end"]) + 1
    return node("scientific", start, source[start:end], name="invariance", category="claim", members=members)


def with_claim(files):
    with_evidence_inputs(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(claim_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_claim_with_ordered_properties_and_nested_calls(publication):
    marker, files = publication
    with_claim(files)
    result, lean, originals = prepare(marker, files, claim=True)
    assert result["format"] == ingress.CLAIM_RESULT
    selected = result["expected_claim"]
    original = claim_projection()
    assert selected == {**original["fields"], "span": original["span"]}
    assert [item["fields"]["name"] for item in selected["members"]] == [
        "kind", "subject", "statement", "assumptions", "evidence",
    ]
    statement = selected["members"][2]["fields"]["value"]["fields"]
    assert statement["callee"]["fields"]["name"] == "and"
    assert [
        entry["fields"]["value"]["fields"]["callee"]["fields"]["name"]
        for entry in statement["arguments"]
    ] == ["equal", "less"]
    assert b"checkOriginalClaim defaultLimits original earlier inputs claim" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_claim_requires_the_adjacent_original_block(publication):
    marker, files = publication
    with_evidence_inputs(files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_CLAIM"):
        prepare(marker, files, claim=True)


def study_projection():
    source = _SOURCE.read_bytes()
    start = source.index(b"study relativity_check {")

    def node(kind, position, fragment, **fields):
        end = position + len(fragment)
        assert source[position:end] == fragment
        return {"kind": kind, "fields": fields, "span": {
            "start": position, "end": end, "line": source.count(b"\n", 0, position) + 1,
            "column": position - source.rfind(b"\n", 0, position),
        }}

    def name(position, spelling):
        return node("name", position, spelling, name=spelling.decode())

    def property_start(label):
        return source.index(label + b" = ", start)

    def value_start(label):
        return property_start(label) + len(label) + len(b" = ")

    def property_node(label, value):
        position = property_start(label)
        end = value["span"]["end"]
        assert source[end:end + 1] == b";"
        return node("property", position, source[position:end + 1], name=label.decode(), value=value)

    claim_at = value_start(b"claims")
    claim_items = node("array", claim_at, b"[invariance]", items=[name(claim_at + 1, b"invariance")])
    use_at = value_start(b"use")
    use = node("field", use_at, b"protocol.intended_use", name="intended_use", value=name(use_at, b"protocol"))
    members = [
        property_node(b"assurance", name(value_start(b"assurance"), b"assurance_plan")),
        property_node(b"execute", node("array", value_start(b"execute"), b"[]", items=[])),
        property_node(b"claims", claim_items),
        property_node(b"use", use),
        property_node(b"report", node("string", value_start(b"report"), b'"relativity-invariant"',
                                      value="relativity-invariant")),
    ]
    end = source.index(b"}", members[-1]["span"]["end"]) + 1
    return node("scientific", start, source[start:end], category="study", name="relativity_check", members=members)


def with_study(files):
    with_claim(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(study_projection())
    files["positioned_ast"] = canonical(ast)


def test_prepares_original_study_with_final_property_roster_and_arrays(publication):
    marker, files = publication
    with_study(files)
    result, lean, originals = prepare(marker, files, study=True)
    assert result["format"] == ingress.STUDY_RESULT
    selected = result["expected_study"]
    original = study_projection()
    assert selected == {**original["fields"], "span": original["span"]}
    members = {item["fields"]["name"]: item["fields"]["value"] for item in selected["members"]}
    assert list(members) == ["assurance", "execute", "claims", "use", "report"]
    assert members["execute"]["fields"]["items"] == []
    assert [item["fields"]["name"] for item in members["claims"]["fields"]["items"]] == ["invariance"]
    assert b"checkOriginalStudy defaultLimits original earlier inputs claim study" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_study_requires_the_final_positioned_declaration(publication):
    marker, files = publication
    with_study(files)
    ast = json.loads(files["positioned_ast"])
    ast["declarations"].append(study_projection())
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_STUDY"):
        prepare(marker, files, study=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["original-logic-provider"])
def test_prepares_original_provider_enum_from_exact_bytes(publication):
    marker, files = publication
    result, lean, originals = prepare(marker, files, provider_enum=True)
    enum = result["expected_provider_enum"]
    assert result["format"] == ingress.PROVIDER_ENUM_RESULT
    assert result["provider_owner"] == 0
    assert enum == {
        "name": "Relation", "span": {"start": 125, "end": 155, "line": 5, "column": 1},
        "cases": [
            {"name": "Equal", "span": {"start": 141, "end": 147, "line": 5, "column": 17}},
            {"name": "Less", "span": {"start": 148, "end": 153, "line": 5, "column": 24}},
        ],
    }
    assert b"checkOriginalProviderEnum defaultLimits providerBytes expected" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    provider_pin = "sha256:88973fd9598e87a65c7a4b31078e6d13a6010f6d5e61615c589b6252127fa5eb"
    assert result["roles"]["logic_source"]["sha256"] == provider_pin
    assert originals[provider_pin] == _PROVIDER.read_bytes()
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


def test_provider_enum_requires_the_original_declaration(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_PROVIDER_ENUM"):
        prepare(marker, files, provider_enum=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["original-logic-provider"])
def test_prepares_original_provider_records_with_named_and_primitive_annotations(publication):
    marker, files = publication
    result, lean, originals = prepare(marker, files, provider_records=True)
    assert result["format"] == ingress.PROVIDER_RECORDS_RESULT
    comparison, conjunction = result["expected_provider_records"]
    assert comparison["name"] == "Comparison" and conjunction["name"] == "Conjunction"
    assert comparison["span"] == {"start": 156, "end": 230, "line": 6, "column": 1}
    assert conjunction["span"] == {"start": 231, "end": 290, "line": 7, "column": 1}
    assert [(field["name"], field["type"]["name"], field["type"]["span"]["start"])
            for field in comparison["fields"]] == [
        ("relation", "Relation", 186), ("left", "Rational", 202), ("right", "Rational", 219),
    ]
    assert [(field["name"], field["type"]["name"], field["type"]["span"]["start"])
            for field in conjunction["fields"]] == [
        ("left", "Comparison", 258), ("right", "Comparison", 277),
    ]
    assert b"checkOriginalProviderRecords defaultLimits providerBytes relation comparison conjunction" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    provider_pin = result["roles"]["logic_source"]["sha256"]
    assert originals[provider_pin] == _PROVIDER.read_bytes()
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize(
    "publication", [_PROVIDER.read_bytes().replace(b"right: Comparison;", b"right: Relation;", 1)],
    indirect=True, ids=["changed-provider-annotation"],
)
def test_provider_records_refuse_an_altered_named_annotation(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_PROVIDER_RECORDS"):
        prepare(marker, files, provider_records=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["original-logic-provider"])
def test_prepares_original_provider_functions_with_exact_constructor_shapes(publication):
    marker, files = publication
    result, lean, originals = prepare(marker, files, provider_functions=True)
    assert result["format"] == ingress.PROVIDER_FUNCTIONS_RESULT
    declarations = result["expected_provider_functions"]
    assert [function["name"] for function in declarations] == ["equal", "less", "and"]
    assert [function["result"]["name"] for function in declarations] == ["Comparison", "Comparison", "Conjunction"]
    assert [[item["type"]["name"] for item in function["parameters"]] for function in declarations] == [
        ["Rational", "Rational"], ["Rational", "Rational"], ["Comparison", "Comparison"],
    ]
    assert [(function["span"]["start"], function["body"]["declaration_span"]["end"]) for function in declarations] == [
        (292, 403), (405, 514), (516, 615),
    ]
    calls = [function["body"]["return_statement"]["fields"]["value"]["fields"] for function in declarations]
    assert [call["callee"]["fields"]["name"] for call in calls] == ["Comparison", "Comparison", "Conjunction"]
    assert [call["arguments"][0]["fields"]["value"]["fields"]["name"] for call in calls[:2]] == ["Equal", "Less"]
    assert [len(call["arguments"]) for call in calls] == [3, 3, 2]
    assert b"checkOriginalProviderFunctions defaultLimits providerBytes relation comparison conjunction functions" in lean
    assert result["generated_source"]["sha256"] == raw_digest(lean)
    assert originals[result["roles"]["logic_source"]["sha256"]] == _PROVIDER.read_bytes()
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize(
    "publication", [_PROVIDER.read_bytes().replace(b"Comparison(Relation.Equal, left, right)", b"Comparison(Relation.Less, left, right)", 1)],
    indirect=True, ids=["substituted-provider-case"],
)
def test_provider_functions_refuse_an_altered_constructor_case(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_PROVIDER_FUNCTIONS"):
        prepare(marker, files, provider_functions=True)


def with_local_projected_provider_links(marker, files):
    with_claim(files)
    lock = json.loads(files["module_lock"])
    binding = lock["modules"][0]
    digest = binding["source_sha256"]
    positions = (
        ("Relation", "enum", 125, 155, 5),
        ("Comparison", "record", 156, 230, 6),
        ("Conjunction", "record", 231, 290, 7),
        ("equal", "function", 292, 403, 9),
        ("less", "function", 405, 514, 13),
        ("and", "function", 516, 615, 17),
    )
    lock["symbols"] = [
        {"module": binding["name"], "version": binding["version"], "source_sha256": digest,
         "original_name": name, "linked_name": f"__scl_import_{digest[7:]}_{name}", "kind": kind,
         "span": {"start": start, "end": end, "line": line, "column": 1}}
        for name, kind, start, end, line in positions
    ]
    lock["linked_ast_sha256"] = raw_digest(b"provider-only projected local fixture")
    _select_fixture_lock(marker, files, lock)


def _select_fixture_lock(marker, files, lock):
    files["module_lock"] = canonical(lock)
    resolved = raw_digest(files["module_lock"])
    marker["module_lock_sha256"] = resolved
    admission = json.loads(files["static_admission"])
    admission["module_lock"].update(
        reconstructed=lock, resolved_sha256=resolved, selected_original_sha256=resolved,
    )
    files["static_admission"] = canonical(admission)
    selection = json.loads(files["selection"])
    selection["module_lock"]["sha256"] = resolved
    files["selection"] = canonical(selection)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["original-logic-provider"])
def test_provider_links_use_exact_selected_symbol_rows(publication):
    marker, files = publication
    with_local_projected_provider_links(marker, files)
    result, lean, originals = prepare(marker, files, provider_links=True)
    assert result["format"] == ingress.PROVIDER_LINKS_RESULT
    symbols = result["expected_provider_symbols"]
    assert symbols == json.loads(files["module_lock"])["symbols"]
    assert [row["original_name"] for row in symbols] == ["Relation", "Comparison", "Conjunction", "equal", "less", "and"]
    expected = result["expected_qualified_references"]
    assert [(item["namespace"], item["name"]) for item in expected] == [
        ("logic", "and"), ("logic", "equal"), ("logic", "less"),
    ]
    assert [item["linked_name"] for item in expected] == [symbols[index]["linked_name"] for index in (5, 3, 4)]
    assert b"resolveOriginalProviderClaim defaultLimits providerBytes original nodes provider earlier inputs claim" in lean
    assert originals[raw_digest(files["module_lock"])] == files["module_lock"]
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["empty-symbol-table"])
def test_provider_links_require_selected_symbol_rows(publication):
    marker, files = publication
    with_claim(files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_PROVIDER_LINK_TABLE"):
        prepare(marker, files, provider_links=True)


def with_synthetic_v2_projection(marker, files):
    """Prepare shaped byte-control documents without an installed publisher."""
    marker["format"] = ingress.LINKED_PUBLICATION
    lock = json.loads(files["module_lock"])
    provider_row, root_row = lock["modules"]
    provider = {
        "language": "1.0",
        **{key: provider_row[key] for key in ("name", "version", "source_sha256")},
        "declarations": [{
            "kind": "enum", "fields": {"name": "Relation", "cases": []},
            "span": {"start": 125, "end": 155, "line": 5, "column": 1},
        }],
    }
    root = {
        "language": "1.0",
        **{key: root_row[key] for key in ("name", "version", "source_sha256")},
        "declarations": [record_projection()],
    }
    files["provider_positioned_ast"] = canonical(provider)
    files["linked_positioned_ast"] = canonical(root)
    lock["linked_ast_sha256"] = raw_digest(files["linked_positioned_ast"])
    _select_fixture_lock(marker, files, lock)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["synthetic-projections"])
def test_syntax_publication_v2_reopens_both_selected_projections(publication):
    marker, files = publication
    with_synthetic_v2_projection(marker, files)
    result, source, originals = prepare(marker, files)
    assert result["publication_format"] == ingress.LINKED_PUBLICATION
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False
    for role in ("provider_positioned_ast", "linked_positioned_ast"):
        raw = files[role]
        assert result["roles"][role] == {"bytes": len(raw), "sha256": raw_digest(raw)}
        assert originals[raw_digest(raw)] == raw
    v1 = {name: raw for name, raw in files.items() if name not in {
        "provider_positioned_ast", "linked_positioned_ast",
    }}
    v1_result, v1_source, _ = prepare({**marker, "format": ingress.PUBLICATION}, v1)
    assert "publication_format" not in v1_result
    assert v1_source == source


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["synthetic-projections"])
@pytest.mark.parametrize(("change", "diagnostic"), [
    ("missing_projection", "SCICERT_W39_SYNTAX_ROLES"),
    ("v1_extra_projection", "SCICERT_W39_SYNTAX_ROLES"),
    ("foreign_provider", "SCICERT_W39_SYNTAX_PROVIDER_AST"),
    ("foreign_link_digest", "SCICERT_W39_SYNTAX_LINKED_AST"),
    ("foreign_link_owner", "SCICERT_W39_SYNTAX_LINKED_AST"),
    ("noncanonical_link", "SCICERT_W39_SYNTAX_LINKED_AST"),
])
def test_syntax_publication_v2_refuses_unbound_projections(publication, change, diagnostic):
    marker, files = publication
    with_synthetic_v2_projection(marker, files)
    if change == "missing_projection":
        del files["linked_positioned_ast"]
    elif change == "v1_extra_projection":
        marker["format"] = ingress.PUBLICATION
    elif change == "foreign_provider":
        doc = json.loads(files["provider_positioned_ast"])
        doc["source_sha256"] = raw_digest(b"foreign provider")
        files["provider_positioned_ast"] = canonical(doc)
    else:
        doc = json.loads(files["linked_positioned_ast"])
        if change == "foreign_link_owner":
            doc["name"] = "another.owner"
        elif change == "foreign_link_digest":
            doc["declarations"][0]["fields"]["name"] = "ForeignSeparation"
        raw = canonical(doc)
        if change == "noncanonical_link":
            raw += b"\n"
        files["linked_positioned_ast"] = raw
        if change != "foreign_link_digest":
            lock = json.loads(files["module_lock"])
            lock["linked_ast_sha256"] = raw_digest(raw)
            _select_fixture_lock(marker, files, lock)
    with pytest.raises(VerificationError, match=diagnostic):
        prepare(marker, files)


def with_local_complete_symbol_lock(marker, files):
    """Make a test-only lock projection from both measured source fixtures."""
    with_local_projected_provider_links(marker, files)
    with_study(files)
    lock = json.loads(files["module_lock"])
    owner = lock["root"]
    for declaration in json.loads(files["positioned_ast"])["declarations"][1:]:
        name = declaration["fields"]["name"]
        lock["symbols"].append({
            "module": owner["name"], "version": owner["version"], "source_sha256": owner["source_sha256"],
            "original_name": name, "linked_name": name, "kind": declaration["kind"], "span": declaration["span"],
        })
    lock["linked_ast_sha256"] = raw_digest(b"complete symbol table fixture without a linked AST")
    _select_fixture_lock(marker, files, lock)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-complete-lock"])
def test_symbol_lock_reopens_all_selected_owner_and_provider_rows(publication):
    marker, files = publication
    with_local_complete_symbol_lock(marker, files)
    result, lean, originals = prepare(marker, files, symbol_lock=True)
    assert result["format"] == ingress.SYMBOL_LOCK_RESULT
    expected = json.loads(files["module_lock"])["symbols"]
    assert len(expected) == 19
    assert result["expected_provider_symbols"] == expected[:6]
    assert result["expected_root_symbols"] == expected[6:]
    assert [row["original_name"] for row in result["expected_root_symbols"]] == [
        "Separation", "boost", "interval_value", "original", "transformed", "invariant_preserved",
        "spacelike_order_changes", "checked_evidence", "assumptions", "assurance_plan", "protocol",
        "invariance", "relativity_check",
    ]
    assert all(row["linked_name"] == row["original_name"] for row in result["expected_root_symbols"])
    assert b"checkOriginalW39SymbolLock defaultLimits providerBytes original packet" in lean
    assert originals[raw_digest(files["module_lock"])] == files["module_lock"]
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-complete-lock"])
def test_symbol_lock_refuses_a_missing_owner_row(publication):
    marker, files = publication
    with_local_complete_symbol_lock(marker, files)
    lock = json.loads(files["module_lock"])
    lock["symbols"].pop()
    _select_fixture_lock(marker, files, lock)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_SYMBOL_LOCK"):
        prepare(marker, files, symbol_lock=True)


def with_local_projected_linked_claim(marker, files):
    """Project only the three linked claim call sites in a synthetic v2 fixture."""
    with_local_complete_symbol_lock(marker, files)
    marker["format"] = ingress.LINKED_PUBLICATION
    lock = json.loads(files["module_lock"])
    provider_row, _owner_row = lock["modules"]
    provider_symbols = lock["symbols"][:6]
    provider = {
        "language": "1.0",
        **{key: provider_row[key] for key in ("name", "version", "source_sha256")},
        "declarations": [
            {"kind": row["kind"], "fields": {"name": row["original_name"]}, "span": row["span"]}
            for row in provider_symbols
        ],
    }
    files["provider_positioned_ast"] = canonical(provider)
    linked = json.loads(files["positioned_ast"])
    linked["declarations"] = [
        {"kind": row["kind"], "fields": {"name": row["linked_name"]}, "span": row["span"]}
        for row in provider_symbols
    ] + linked["declarations"][1:]
    statement = linked["declarations"][-2]["fields"]["members"][2]["fields"]["value"]
    calls = [statement, *(entry["fields"]["value"] for entry in statement["fields"]["arguments"])]
    targets = {row["original_name"]: row["linked_name"] for row in provider_symbols}
    for call, exported in zip(calls, ("and", "equal", "less"), strict=True):
        original = call["fields"]["callee"]
        call["fields"]["callee"] = {
            "kind": "name", "fields": {"name": targets[exported]}, "span": original["span"],
        }
    files["linked_positioned_ast"] = canonical(linked)
    lock["linked_ast_sha256"] = raw_digest(files["linked_positioned_ast"])
    _select_fixture_lock(marker, files, lock)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-claim"])
def test_linked_claim_preparation_uses_the_exact_selected_v2_bytes(publication):
    marker, files = publication
    with_local_projected_linked_claim(marker, files)
    result, lean, originals = prepare(marker, files, linked_claim=True)
    assert result["format"] == ingress.LINKED_CLAIM_RESULT
    assert result["publication_format"] == ingress.LINKED_PUBLICATION
    linked = json.loads(files["linked_positioned_ast"])["declarations"][-2]
    assert result["expected_linked_claim"] == {**linked["fields"], "span": linked["span"]}
    assert result["roles"]["linked_positioned_ast"]["sha256"] == json.loads(files["module_lock"])["linked_ast_sha256"]
    assert originals[raw_digest(files["linked_positioned_ast"])] == files["linked_positioned_ast"]
    assert b"checkOriginalW39LinkedClaim defaultLimits providerBytes original packet" in lean
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v1-only"])
def test_linked_claim_preparation_requires_a_v2_projection(publication):
    marker, files = publication
    with_local_complete_symbol_lock(marker, files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_LINKED_CLAIM"):
        prepare(marker, files, linked_claim=True)


def positioned_provider_fixture(source):
    def declaration(kind, span, **fields):
        return {"kind": kind, "fields": fields, "span": span}

    def annotation(item):
        return declaration("type", item["span"], name=item["name"], args=[])

    def parameter(item):
        return declaration("parameter", item["span"], name=item["name"], type=annotation(item["type"]))

    enum = ingress._expected_provider_enum(source)
    records = ingress._expected_provider_records(source, enum["span"]["end"])
    functions = ingress._expected_provider_functions(source, records[-1]["span"]["end"])
    cases = [declaration("case", item["span"], name=item["name"], types=[]) for item in enum["cases"]]
    return [
        declaration("enum", enum["span"], name=enum["name"], generics=[], cases=cases),
        *(declaration("record", item["span"], name=item["name"], generics=[],
                      members=[parameter(field) for field in item["fields"]]) for item in records),
        *(declaration("function", item["body"]["declaration_span"], name=item["name"], generics=[],
                      parameters=[parameter(field) for field in item["parameters"]], result=annotation(item["result"]),
                      effects=["pure"], limit=None, body=[item["body"]["return_statement"]]) for item in functions),
    ]


def with_local_projected_linked_provider(marker, files):
    """Build local positioned provider and linked trees for correspondence controls."""
    with_local_projected_linked_claim(marker, files)
    lock = json.loads(files["module_lock"])
    renamed = {row["original_name"]: row["linked_name"] for row in lock["symbols"][:6]}
    provider = json.loads(files["provider_positioned_ast"])
    provider["declarations"] = positioned_provider_fixture(files["logic_source"])
    files["provider_positioned_ast"] = canonical(provider)

    selected = json.loads(files["provider_positioned_ast"])["declarations"]
    for row in selected:
        fields = row["fields"]
        fields["name"] = renamed[fields["name"]]
        if row["kind"] == "record":
            for member in fields["members"]:
                annotation = member["fields"]["type"]["fields"]
                annotation["name"] = renamed.get(annotation["name"], annotation["name"])
        if row["kind"] == "function":
            for parameter in fields["parameters"]:
                annotation = parameter["fields"]["type"]["fields"]
                annotation["name"] = renamed.get(annotation["name"], annotation["name"])
            result = fields["result"]["fields"]
            result["name"] = renamed[result["name"]]
            call = fields["body"][0]["fields"]["value"]["fields"]
            callee = call["callee"]["fields"]
            callee["name"] = renamed[callee["name"]]
            case = call["arguments"][0]["fields"]["value"]
            if case["kind"] == "field":
                owner = case["fields"]["value"]
                owner["fields"]["name"] = renamed[owner["fields"]["name"]]
                owner["span"] = case["span"]
    linked = json.loads(files["linked_positioned_ast"])
    linked["declarations"][:6] = selected
    files["linked_positioned_ast"] = canonical(linked)
    lock["linked_ast_sha256"] = raw_digest(files["linked_positioned_ast"])
    _select_fixture_lock(marker, files, lock)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-provider"])
def test_linked_provider_preparation_uses_both_v2_projections(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, linked_provider=True)
    assert result["format"] == ingress.LINKED_PROVIDER_RESULT
    assert result["publication_format"] == ingress.LINKED_PUBLICATION
    source = result["source_provider_projection"]
    linked = result["expected_linked_provider"]
    assert source["enum"]["name"] == "Relation"
    assert linked["enum"]["name"] != source["enum"]["name"]
    assert linked["enum"]["cases"] == source["enum"]["cases"]
    assert [function["name"] for function in source["functions"]] == ["equal", "less", "and"]
    values = linked["functions"][0]["body"]["return_statement"]["fields"]["value"]["fields"]
    selector = values["arguments"][0]["fields"]["value"]
    assert selector["fields"]["value"]["span"] == selector["span"]
    for role in ("provider_positioned_ast", "linked_positioned_ast"):
        assert originals[raw_digest(files[role])] == files[role]
    assert b"checkOriginalW39LinkedProvider defaultLimits providerBytes ownerBytes nodes source linked" in lean
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v1-only"])
def test_linked_provider_preparation_requires_a_v2_projection(publication):
    marker, files = publication
    with_local_complete_symbol_lock(marker, files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_LINKED_PROVIDER"):
        prepare(marker, files, linked_provider=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-tree"])
def test_linked_tree_preparation_retains_twelve_exact_owner_declarations(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, linked_tree=True)
    assert result["format"] == ingress.LINKED_TREE_RESULT
    assert result["publication_format"] == ingress.LINKED_PUBLICATION
    owner = json.loads(files["positioned_ast"])["declarations"][1:]
    linked = json.loads(files["linked_positioned_ast"])["declarations"]
    retained = result["retained_owner_declarations"]
    assert [row["linked_index"] for row in retained] == [*range(6, 17), 18]
    for row in retained:
        index = row["linked_index"]
        raw = canonical(owner[index - 6])
        assert raw == canonical(linked[index])
        assert row == {"linked_index": index, "name": owner[index - 6]["fields"]["name"],
                       "bytes": len(raw), "sha256": raw_digest(raw)}
    assert result["expected_linked_claim"] == {**linked[17]["fields"], "span": linked[17]["span"]}
    assert result["expected_linked_provider"]["enum"]["name"] == linked[0]["fields"]["name"]
    assert originals[raw_digest(files["linked_positioned_ast"])] == files["linked_positioned_ast"]
    assert b"checkOriginalW39LinkedTree defaultLimits providerBytes original packet" in lean
    assert result["kernel_checked"] is result["full_module_lock_linking_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-tree"])
@pytest.mark.parametrize("change", ["span", "annotation", "expression"])
def test_linked_tree_preparation_refuses_changed_owner_bytes(publication, change):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    linked = json.loads(files["linked_positioned_ast"])
    typed_binding = linked["declarations"][9]
    if change == "span":
        typed_binding["span"]["column"] += 1
    elif change == "annotation":
        typed_binding["fields"]["type"]["fields"]["name"] = "Rational"
    else:
        typed_binding["fields"]["value"]["fields"]["members"][0]["fields"]["value"]["fields"]["text"] = "3"
    files["linked_positioned_ast"] = canonical(linked)
    lock = json.loads(files["module_lock"])
    lock["linked_ast_sha256"] = raw_digest(files["linked_positioned_ast"])
    _select_fixture_lock(marker, files, lock)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_RETAINED_OWNER"):
        prepare(marker, files, linked_tree=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-provider-typing"])
def test_provider_types_preparation_binds_three_original_return_judgments(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, provider_types=True)

    assert result["format"] == ingress.PROVIDER_TYPES_RESULT
    assert result["expected_provider_return_types"] == [
        {"function": "equal", "arguments": ["Relation", "Rational", "Rational"], "result": "Comparison"},
        {"function": "less", "arguments": ["Relation", "Rational", "Rational"], "result": "Comparison"},
        {"function": "and", "arguments": ["Comparison", "Comparison"], "result": "Conjunction"},
    ]
    projection = result["source_provider_projection"]
    assert [row["name"] for row in projection["functions"]] == ["equal", "less", "and"]
    assert originals[raw_digest(files["provider_positioned_ast"])] == files["provider_positioned_ast"]
    assert b"deriveOriginalProviderReturns defaultLimits providerBytes provider = some expectedReturns" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["v1-provider-input"])
def test_provider_types_preparation_requires_a_selected_provider_projection(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_PROVIDER_TYPES"):
        prepare(marker, files, provider_types=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-owner-types"])
def test_owner_function_types_preparation_selects_original_record_and_returns(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, owner_function_types=True)

    assert result["format"] == ingress.OWNER_FUNCTION_TYPES_RESULT
    assert result["expected_owner_function_types"] == [
        {"function": "boost", "parameter": "Separation", "result": "Separation"},
        {"function": "interval_value", "parameter": "Separation", "result": "Rational"},
    ]
    projected = json.loads(files["positioned_ast"])["declarations"]
    assert result["expected_following_function_body"]["return_statement"] == projected[2]["fields"]["body"][0]
    assert result["expected_second_function_body"]["return_statement"] == projected[3]["fields"]["body"][0]
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert b"deriveOriginalOwnerFunctionReturns defaultLimits original record firstHeader firstBody" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-owner-types"])
def test_owner_function_types_preparation_refuses_replaced_positioned_return(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    original = files["positioned_ast"]
    changed = original.replace(b'"text":"5"', b'"text":"6"', 1)
    assert changed != original and len(changed) == len(original)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_ORIGINAL"):
        prepare(marker, files, override={raw_digest(original): changed}, owner_function_types=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-binding-types"])
def test_owner_binding_types_preparation_selects_all_four_lexical_bindings(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, owner_binding_types=True)

    assert result["format"] == ingress.OWNER_BINDING_TYPES_RESULT
    assert result["expected_owner_binding_types"] == [
        {"binding": "original", "type": "Separation"},
        {"binding": "transformed", "type": "Separation"},
        {"binding": "invariant_preserved", "type": "Bool"},
        {"binding": "spacelike_order_changes", "type": "Bool"},
    ]
    positioned = json.loads(files["positioned_ast"])["declarations"]
    roles = ("expected_first_typed_let", "expected_call_let", "expected_equality_let", "expected_conjunction_let")
    for role, declaration in zip(roles, positioned[4:8], strict=True):
        assert result[role]["name"] == declaration["fields"]["name"]
        assert result[role]["value"] == declaration["fields"]["value"]
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert b"deriveOriginalOwnerBindingTypes defaultLimits original record firstHeader firstBody" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-binding-types"])
def test_owner_binding_types_preparation_refuses_an_omitted_binding(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    positioned = json.loads(files["positioned_ast"])
    del positioned["declarations"][7]
    files["positioned_ast"] = canonical(positioned)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_CONJUNCTION_LET"):
        prepare(marker, files, owner_binding_types=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-claim-role-types"])
def test_claim_role_types_preparation_retains_exact_original_declarations(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, claim_role_types=True)

    assert result["format"] == ingress.CLAIM_ROLE_TYPES_RESULT
    assert result["expected_claim_input_types"] == [
        {"input": "checked_evidence", "type": "Certificate"},
        {"input": "assumptions", "type": "AssumptionSet"},
        {"input": "assurance_plan", "type": "AssurancePlan"},
        {"input": "protocol", "type": "ValidationProtocol"},
    ]
    assert result["expected_claim_roles"] == [
        {"property": "subject", "reference": "transformed", "type": "Separation"},
        {"property": "assumptions", "reference": "assumptions", "type": "AssumptionSet"},
        {"property": "evidence", "reference": "checked_evidence", "type": "Certificate"},
    ]
    positioned = json.loads(files["positioned_ast"])["declarations"]
    assert result["expected_claim"]["members"] == positioned[12]["fields"]["members"]
    for original, projected in zip(result["expected_evidence_inputs"], positioned[8:12], strict=True):
        assert original["name"] == projected["fields"]["name"]
        assert original["type"]["name"] == projected["fields"]["type"]["fields"]["name"]
    assert originals[raw_digest(files["positioned_ast"])] == files["positioned_ast"]
    assert b"deriveOriginalRelativityClaimRoles defaultLimits original earlier inputs claim" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-claim-role-types"])
def test_claim_role_types_preparation_refuses_an_omitted_input(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    positioned = json.loads(files["positioned_ast"])
    del positioned["declarations"][11]
    files["positioned_ast"] = canonical(positioned)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_EVIDENCE_INPUTS"):
        prepare(marker, files, claim_role_types=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-statement-types"])
def test_statement_types_preparation_selects_exact_nominal_symbols(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, statement_types=True)

    assert result["format"] == ingress.STATEMENT_TYPES_RESULT
    lock = json.loads(files["module_lock"])
    by_name = {symbol["original_name"]: symbol for symbol in lock["symbols"]}
    assert result["expected_imported_statement_types"] == {
        "owner_record": by_name["Separation"],
        "calls": [
            {"function": by_name["and"], "arguments": ["Comparison", "Comparison"], "result": by_name["Conjunction"]},
            {"function": by_name["equal"], "arguments": ["Rational", "Rational"], "result": by_name["Comparison"]},
            {"function": by_name["less"], "arguments": ["Rational", "Rational"], "result": by_name["Comparison"]},
        ],
    }
    roles = ("provider_positioned_ast", "positioned_ast", "module_lock")
    assert all(originals[raw_digest(files[role])] == files[role] for role in roles)
    assert b"deriveOriginalRelativityStatementTypes defaultLimits providerBytes original packet" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["v1-source-without-provider-tree"])
def test_statement_types_preparation_refuses_missing_provider_projection(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_STATEMENT_TYPES"):
        prepare(marker, files, statement_types=True)


_PROTOCOL_SOURCE = (
    b"from __future__ import annotations\n\n"
    b"class ValidationProtocol:\n"
    b'    """Original declaration layout for a local schema test."""\n\n'
    b"    intended_use: str\n"
    b"    threshold_digest: str\n"
)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-study-types"])
def test_study_types_preparation_retains_exact_schema_and_excerpt(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    schema_pin = raw_digest(_PROTOCOL_SOURCE)
    result, lean, originals = prepare(marker, files, study_types=True, protocol_schema_source=_PROTOCOL_SOURCE,
                                      expected_protocol_schema=schema_pin)

    assert result["format"] == ingress.STUDY_TYPES_RESULT
    schema = result["protocol_schema"]
    assert schema["source"] == ingress._index(_PROTOCOL_SOURCE)
    assert schema["class"] == "ValidationProtocol" and schema["field"] == "intended_use"
    assert schema["annotation"] == "str"
    excerpt = _PROTOCOL_SOURCE[schema["start"]:schema["end"]]
    assert excerpt.startswith(b"class ValidationProtocol:\n") and excerpt.endswith(b"    intended_use: str\n")
    assert originals[schema_pin] == _PROTOCOL_SOURCE
    assert originals[schema["excerpt"]["sha256"]] == excerpt
    assert result["expected_study_property_types"] == {
        "assurance": {"reference": "assurance_plan", "type": "AssurancePlan"},
        "execute": {"execution_count": 0},
        "claims": {"references": ["invariance"]},
        "use": {"reference": "protocol", "field": "intended_use", "type": "String"},
        "report": {"value": "relativity-invariant", "type": "String"},
    }
    assert b"deriveOriginalRelativityStudyTypes defaultLimits providerBytes original packet" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-study-types"])
@pytest.mark.parametrize("select_changed", [False, True], ids=["changed-bytes", "wrong-annotation"])
def test_study_types_preparation_refuses_an_unbound_or_nonstr_schema(publication, select_changed):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    wrong = _PROTOCOL_SOURCE.replace(b"intended_use: str", b"intended_use: int")
    chosen = raw_digest(wrong if select_changed else _PROTOCOL_SOURCE)
    code = "SCICERT_W39_SYNTAX_PROTOCOL_SCHEMA"
    if not select_changed:
        code += "_PIN"
    with pytest.raises(VerificationError, match=code):
        prepare(marker, files, study_types=True, protocol_schema_source=wrong, expected_protocol_schema=chosen)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-types"])
def test_linked_types_preparation_retains_symbol_names_and_owner_types(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    result, lean, originals = prepare(marker, files, linked_types=True, protocol_schema_source=_PROTOCOL_SOURCE,
                                      expected_protocol_schema=raw_digest(_PROTOCOL_SOURCE))
    lock = json.loads(files["module_lock"])
    symbols = {entry["original_name"]: entry for entry in lock["symbols"]}
    linked = result["expected_linked_types"]
    comparison = symbols["Comparison"]["linked_name"]

    assert result["format"] == ingress.LINKED_TYPES_RESULT
    assert linked["provider_nominals"] == [symbols[name] for name in ("Relation", "Comparison", "Conjunction")]
    assert linked["statement"]["owner_record"] == symbols["Separation"]
    assert linked["statement"]["calls"][0] == {
        "function": symbols["and"], "arguments": [comparison, comparison], "result": symbols["Conjunction"],
    }
    assert len(linked["owner_bindings"]) == len(linked["claim_inputs"]) == 4
    assert linked["study"]["use"] == {"reference": "protocol", "field": "intended_use", "type": "String"}
    assert [row["linked_index"] for row in result["retained_owner_declarations"]] == [*range(6, 17), 18]
    assert originals[raw_digest(files["linked_positioned_ast"])] == files["linked_positioned_ast"]
    assert originals[raw_digest(_PROTOCOL_SOURCE)] == _PROTOCOL_SOURCE
    assert b"deriveOriginalW39LinkedTypes defaultLimits providerBytes original packet" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2-linked-types"])
def test_linked_types_preparation_requires_the_separately_selected_schema(publication):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_PROTOCOL_SCHEMA_SELECTION"):
        prepare(marker, files, linked_types=True)


@pytest.mark.parametrize("publication", [_PROVIDER.read_bytes()], indirect=True, ids=["local-v2"])
@pytest.mark.parametrize("case", ["observed-check", "observed-refusal", "foreign-syntax", "wrong-span"])
def test_linked_types_ingests_a_selected_installed_schema_observation(publication, case, tmp_path, capsys):
    marker, files = publication
    with_local_projected_linked_provider(marker, files)
    syntax = {**marker, "roles": {role: ingress._index(raw) for role, raw in files.items()}}
    syntax_raw = canonical(syntax)
    wheel_pin = raw_digest(b"local test wheel")
    observation = {role: files[role] for role in ("original_source", "logic_source", "module_lock", "positioned_ast")}
    observation.update(
        syntax_publication=syntax_raw, protocol_schema=_PROTOCOL_SOURCE,
        installed_build=canonical({
            "source_commit": marker["source_commit"], "wheel_sha256": wheel_pin,
            "source_inventory": {"scicert/language/v1/observations.py": raw_digest(_PROTOCOL_SOURCE)},
        }),
        language_check_launcher=b"local observer launcher\n",
        language_check_stdout=b"", language_check_stderr=b"",
    )
    positioned = json.loads(observation["positioned_ast"])
    lock_pin = raw_digest(observation["module_lock"])
    check = {
        "entry_point": "scicert.cli:main", "isolated_python_flags": ["-I", "-B", "-c"],
        "argv": ["language", "check", "relativity.sci", "--dependency", "logic.sci", "--module-lock",
                 "module-lock.json", "--module-lock-sha256", lock_pin],
    }
    if case in ("observed-refusal", "wrong-span"):
        span = next(row["span"] for row in positioned["declarations"] if row["kind"] == "input")
        check.update(exit_code=2, status="SCIENTIFIC_EXTERNAL_INPUT")
        diagnostic_span = {**span, "start": span["start"] + 1} if case == "wrong-span" else span
        observation["language_check_stderr"] = canonical({
            "status": "ERROR", "diagnostic": {"code": check["status"], "span": diagnostic_span},
        })
    else:
        check.update(exit_code=0, status="CHECKED")
        observation["language_check_stdout"] = canonical({
            "status": "CHECKED",
            "authority": {"static_checking": True, "verified_compilation": False,
                          "general_semantic_preservation": False, "scientific_qualification": False},
            "front_end": {"source_sha256": raw_digest(files["original_source"]), "original_syntax": positioned,
                          "original_lock_sha256": lock_pin, "resolved_lock_sha256": marker["module_lock_sha256"],
                          "resolved_lock": json.loads(files["module_lock"])},
        })
    if case == "foreign-syntax":
        observation["logic_source"] = b"different selected provider"
    observed_raw = canonical({
        "format": ingress.OBSERVED_SCHEMA_PUBLICATION, "status": "ORIGINAL_SCHEMA_PUBLISHED",
        "source_commit": marker["source_commit"], "candidate": marker["candidate"],
        "installed_wheel_sha256": wheel_pin, "schema_path": "scicert/language/v1/observations.py",
        "syntax_proof_request": syntax["roles"]["proof_request"],
        "roles": {role: ingress._index(raw) for role, raw in observation.items()},
        "native_replay_established": False, "scientific_qualification_established": False, "language_check": check,
    })

    def publish(directory, filename, raw, originals):
        store = ContentStore(directory / "store")
        for content in originals.values():
            store.put_attachment(content)
        path = directory / filename
        path.write_bytes(raw)
        return str(path)

    root = tmp_path.resolve()
    syntax_path = publish(root / "syntax", "w39-syntax-originals.json", syntax_raw, files)
    observation_path = publish(root / "observation", "w39-protocol-schema-originals.json", observed_raw, observation)
    output = root / "prepared"
    exit_code = ingress.main([
        "--publication", syntax_path, "--publication-sha256", raw_digest(syntax_raw),
        "--request-sha256", raw_digest(files["proof_request"]), "--linked-types",
        "--protocol-schema-publication", observation_path, "--protocol-schema-publication-sha256",
        raw_digest(observed_raw), "--scicert-return-context", "--output", str(output),
    ])
    if case in ("foreign-syntax", "wrong-span"):
        assert exit_code == 2 and not output.exists()
        suffix = "SYNTAX" if case == "foreign-syntax" else "CHECK"
        assert f"SCICERT_W39_SYNTAX_PROTOCOL_SCHEMA_OBSERVATION_{suffix}" in capsys.readouterr().err
        return
    assert exit_code == 0
    result = json.loads((output / ingress.LINKED_TYPES_MARKER).read_bytes())
    scope = result["protocol_schema"]["installed_observation"]
    assert scope["publication"] == ingress._index(observed_raw) and scope["language_check"] == check
    assert result["scicert_return_context"] == {
        "check_id": "W39-LANG01", "candidate": syntax["candidate"], "source_commit": syntax["source_commit"],
        "profile": syntax["scope"], "publication_sha256": raw_digest(syntax_raw),
        "proof_request_sha256": raw_digest(files["proof_request"]), "public_check_sha256": raw_digest(observed_raw),
        "original_inventory_sha256": raw_digest(canonical(syntax["roles"])),
        "execution_sha256": raw_digest(canonical({
            "parser_limits": syntax["parser_limits"], "module_lock_sha256": syntax["module_lock_sha256"],
            "language_check": check,
        })),
    }
    store = ContentStore(output / "store")
    assert all(store.get_attachment(ref["sha256"]) == observation[role] for role, ref in scope["roles"].items())
    assert result["kernel_checked"] is result["scientific_qualification_established"] is False
