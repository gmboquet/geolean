"""Render owned bounded-worker proof inputs from admitted original publications."""

import json
import re

from .errors import require


MODULE = "GeoLean.Language.Compilation.BoundedIterationRequests"
CODE = "W39_WORKER_PROOF_SOURCE"
COMPILER_NAMESPACE = "GeoLean.CoupledTrajectoryEvidence"
TERMINAL_NAMESPACE = "GeoLean.LoopFailureEvidence"
COMPILER_DECLARATIONS = (
    "original_source", "original_request", "original_full_detailed_replay",
    "original_translation_preserves_execution", "original_steps_and_events",
)
TERMINAL_DECLARATIONS = (
    "division_failure_trace", "while_limit_failure_trace", "changed_request_succeeds",
    "parallel_failures_do_not_project_to_legacy_results", "profile_rejection_has_no_runtime_diagnostic",
)
_CASES = ("division_failure", "while_exhaustion", "success")

_TYPES = {"stmt", "integer", "rational", "length", "boolean", "integerArray"}
_STRING_ARGS = {
    "program": 2, "inputRational": 1, "construct": 1, "collectFn": 3, "parallelCollect": 3,
    "emitCall": 2, "binding": 0, "call": 1, "array": 0, "range": 0, "num": 1, "decimal": 1,
    "qty": 2, "ref": 1, "varDecl": 1, "varRational": 1, "letDecl": 1, "assign": 1, "ret": 0,
    "forLoop": 1, "whileLoop": 0, "stopLoop": 0, "nextLoop": 0,
}
_BOOLEAN_ARGS = {"add", "sub", "mul", "div", "lt", "neg"}
_FAILURES = {"DIVISION_BY_ZERO": "divisionByZero", "RESOURCE_LIMIT": "resourceLimit"}
_EVENTS = {
    "call": ("call", ("function",)), "return": ("returned", ("function",)),
    "call_failed": ("callFailed", ("function", "reason")), "binding": ("binding", ("name",)),
    "iteration": ("iteration", ("iteration",)), "break": ("stopLoop", ()), "continue": ("nextLoop", ()),
    "parallel_start": ("parallelStart", ("tasks",)), "task_start": ("taskStart", ("index",)),
    "task_success": ("taskSuccess", ("index",)), "task_failed": ("taskFailed", ("index", "reason")),
    "parallel_aborted": ("parallelAborted", ("never_started",)),
}
_LIMIT_FIELDS = ("max_steps", "max_depth", "max_bits", "max_trace_events", "max_calls", "max_elements")


def _list(terms):
    return "[" + ", ".join(terms) + "]"


def _natural(value, maximum=2**32 - 1):
    require(type(value) is int and 0 <= value <= maximum, CODE + "_NATURAL")
    return str(value)


def _string(value):
    require(type(value) is str and re.fullmatch(r"[A-Za-z0-9_.-]{1,256}", value), CODE + "_STRING")
    return json.dumps(value)


def _rational(value):
    require(type(value) is str and len(value) <= 4096 and re.fullmatch(
        r"(0|-?[1-9][0-9]*)/([1-9][0-9]*)", value
    ), CODE + "_RATIONAL")
    numerator, denominator = value.split("/")
    return f"(({numerator} : Rat) / {denominator})"


def _span(value, original_size):
    require(type(value) is list and len(value) == 2 and all(type(i) is int for i in value)
            and 0 <= value[0] <= value[1] <= original_size, CODE + "_SPAN")
    return f"⟨{value[0]}, {value[1]}⟩"


def _type(value):
    if type(value) is str:
        require(value in _TYPES, CODE + "_TYPE")
        return "." + value
    require(type(value) is list and len(value) == 2 and type(value[0]) is str, CODE + "_TYPE")
    kind, detail = value
    if kind == "array":
        return ".array " + ("none" if detail is None else f"(some {_natural(detail)})")
    require(kind in {"record", "recordArray"}, CODE + "_TYPE")
    return f".{kind} {_string(detail)}"


def _instruction(row, index, *, typed):
    keys = {"op", "args", "children"} | ({"span", "type"} if typed else set())
    require(type(row) is dict and row.keys() == keys and type(row["op"]) is str
            and type(row["args"]) is list and type(row["children"]) is list
            and len(row["children"]) <= 128, CODE + "_ROW")
    op, args = row["op"], row["args"]
    if op in _STRING_ARGS:
        require(len(args) == _STRING_ARGS[op], CODE + "_ROW")
        rendered = list(map(_string, args))
    elif op in _BOOLEAN_ARGS:
        require(len(args) == 1 and type(args[0]) is bool, CODE + "_ROW")
        rendered = ["true" if args[0] else "false"]
    elif op in {"fn", "fnInteger"}:
        require(len(args) == 3, CODE + "_ROW")
        name, parameter, result = args
        if op == "fn":
            param = "none" if parameter is None else f"(some {_string(parameter)})"
        else:
            param = _string(parameter)
        rendered = [_string(name), param, f"({_type(result)})"]
    else:
        require(op == "recordDecl" and len(args) == 2 and type(args[1]) is list
                and 0 < len(args[1]) <= 128, CODE + "_ROW")
        rendered = [_string(args[0]), _list(map(_string, args[1]))]
    children = _list(_natural(i, index - 1) for i in row["children"])
    return f"⟨{'.' + ' '.join([op, *rendered])}, {children}⟩"


def _event(event, original_size):
    require(type(event) is dict and type(event.get("event")) is str
            and event["event"] in _EVENTS, CODE + "_EVENT")
    constructor, fields = _EVENTS[event["event"]]
    require(event.keys() == {"event", "span", *fields}, CODE + "_EVENT")
    args = [_span(event["span"], original_size)]
    for key in fields:
        item = event[key]
        if key == "function":
            args.append(_string(item))
        elif key == "name":
            require(item == "result", CODE + "_EVENT")
        elif key == "reason":
            require(type(item) is str and item in _FAILURES, CODE + "_EVENT")
            args.append("." + _FAILURES[item])
        elif key == "never_started":
            require(type(item) is list and len(item) <= 4096, CODE + "_EVENT")
            args.append(_list(_natural(i, 4096) for i in item))
        else:
            args.append(_natural(item, 4096))
    return f".{constructor} " + " ".join(args)


def _number(value):
    require(type(value) is dict and value.keys() == {"kind", "value"} and value["kind"] == "number",
            CODE + "_NUMBER")
    return _rational(value["value"])


def _result_array(value, rows):
    # Both selected W39 successes return the record array declared by their collector.
    require(type(value) is dict and value.keys() == {"kind", "items"} and value["kind"] == "array"
            and type(value["items"]) is list and len(value["items"]) <= 4096, CODE + "_RESULT")
    root = rows[-1]
    require(root["op"] == "program" and root["children"], CODE + "_RESULT")
    binding = rows[root["children"][-1]]
    require(binding["op"] == "binding" and len(binding["children"]) == 1, CODE + "_RESULT")
    result_type = rows[binding["children"][0]]["type"]
    require(type(result_type) is list and result_type[0] == "recordArray", CODE + "_RESULT")
    schema = result_type[1]
    matching = [row["args"][1] for row in rows if row["op"] == "recordDecl" and row["args"][0] == schema]
    require(len(matching) == 1 and len(matching[0]) == len(set(matching[0])), CODE + "_RESULT")
    labels = matching[0]
    entries = []
    for item in value["items"]:
        require(type(item) is dict and item.keys() == {"kind", "type", "fields"} and item["kind"] == "record"
                and item["type"] == schema and type(item["fields"]) is dict
                and item["fields"].keys() == set(labels), CODE + "_RESULT")
        entries.append(_list(f"({_string(label)}, {_number(item['fields'][label])})" for label in labels))
    return f".recordArray {_string(schema)} {_list(entries)}"


def _execution(execution, rows, original_size):
    require(type(execution) is dict and execution.keys() == {"status", "code", "value", "steps", "failure_span", "trace"}
            and type(execution["trace"]) is list and len(execution["trace"]) <= 4096, CODE + "_EXECUTION")
    code, value, span = execution["code"], execution["value"], execution["failure_span"]
    if execution["status"] == "SUCCESS":
        require(code is None and span is None, CODE + "_EXECUTION")
        result = f".success ({_result_array(value, rows)})"
    else:
        require(type(code) is str and code in _FAILURES and value is None
                and execution["status"] == ("RESOURCE_LIMIT" if code == "RESOURCE_LIMIT" else "FAILED"),
                CODE + "_EXECUTION")
        result = f".failure ⟨.{_FAILURES[code]}, {_span(span, original_size)}⟩"
    return f"⟨{result}, {_natural(execution['steps'], 4096)}, {_list(_event(e, original_size) for e in execution['trace'])}⟩"


def _render_case(original, original_request, worker):
    require(type(original) is bytes and 0 < len(original) <= 8192 and original.isascii()
            and type(original_request) is bytes and 0 < len(original_request) <= 16384 and original_request.isascii(),
            CODE + "_ORIGINAL")
    syntax, lowered, inputs, limits = (worker[key] for key in ("native_source", "native_typed_ir", "inputs", "limits"))
    require(type(syntax) is list and type(lowered) is list and 0 < len(syntax) == len(lowered) <= 128
            and type(inputs) is dict and len(inputs) <= 16 and type(limits) is dict
            and limits.keys() == set(_LIMIT_FIELDS), CODE + "_PROFILE")
    source_terms = [_instruction(row, index, typed=False) for index, row in enumerate(syntax)]
    ir_terms = [
        f"⟨⟨{_instruction(row, index, typed=True)}, {_span(row['span'], len(original))}⟩, {_type(row['type'])}⟩"
        for index, row in enumerate(lowered)
    ]
    names = [row["args"][0] for row in syntax if row["op"] == "inputRational"]
    require(len(names) == len(set(names)) and inputs.keys() == set(names), CODE + "_INPUT_REQUEST")
    values = _list(f"({_string(name)}, {_number(inputs[name])})" for name in names)
    expected = _execution(worker["execution"], lowered, len(original))
    limits_term = ", ".join(_natural(limits[name]) for name in _LIMIT_FIELDS)
    source_rows, ir_rows = ",\n  ".join(source_terms), ",\n  ".join(ir_terms)
    return f"""
def original : List UInt8 := {_list(map(str, original))}
def inputBytes : List UInt8 := {_list(map(str, original_request))}
def syntaxRows : List Instr := [
  {source_rows}]
def lowered : List Row := [
  {ir_rows}]
def marks := lowered.map fun row => (row.site, row.ty)
def limits : Limits := ⟨{limits_term}⟩
def names : List String := {_list(map(_string, names))}
def request : InputRequest := {values}
def expected : Execution := {expected}

theorem typed_translation : sourceProgram original syntaxRows marks = some lowered := by decide +kernel
theorem input_request :
    inputNames lowered = some names ∧ decodeRequestBytes limits names inputBytes = some request :=
  by decide +kernel
theorem lowered_execution : executeDetailed limits lowered request = some expected :=
  by decide +kernel
theorem source_execution :
    replayDetailed limits original syntaxRows marks inputBytes = some expected :=
  by decide +kernel
"""


def _render_file(namespace, body, declarations):
    audits = "\n".join("#print axioms " + name for name in declarations)
    return f"""import {MODULE}

namespace {namespace}
open GeoLean.Language.V1.CompilerNative (Limits)
open GeoLean.Language.V1.CompilerIteration
open GeoLean.Language.Compilation.BoundedIterationRequests

set_option maxRecDepth 24000
set_option maxHeartbeats 24000000

{body}
{audits}
end {namespace}
""".encode("utf-8")


def render_compiler(original, original_request, worker):
    """Build the named proof input for the selected compiler publication."""
    body = _render_case(original, original_request, worker) + """
theorem original_source : sourceProgram original syntaxRows marks = some lowered := typed_translation
theorem original_request : decodeRequestBytes limits names inputBytes = some request := input_request.2
theorem original_full_detailed_replay :
    replayDetailed limits original syntaxRows marks inputBytes = some expected := source_execution
theorem original_translation_preserves_execution :
    replayDetailed limits original syntaxRows marks inputBytes = executeDetailed limits lowered request :=
  source_execution.trans lowered_execution.symm
theorem original_steps_and_events : expected.steps = 1323 ∧ expected.trace.length = 54 :=
  by decide +kernel
"""
    return _render_file(COMPILER_NAMESPACE, body, COMPILER_DECLARATIONS)


def render_terminal(cases):
    """Build one proof input for the division, exhaustion and changed-request cases."""
    require(cases.keys() == set(_CASES), CODE + "_CASES")
    blocks = [
        f"namespace {case}\n{_render_case(*cases[case])}\nend {case}" for case in _CASES
    ]
    blocks.append("""
theorem division_failure_trace :
    replayDetailed division_failure.limits division_failure.original division_failure.syntaxRows
      division_failure.marks division_failure.inputBytes = some division_failure.expected :=
  division_failure.source_execution
theorem while_limit_failure_trace :
    replayDetailed while_exhaustion.limits while_exhaustion.original while_exhaustion.syntaxRows
      while_exhaustion.marks while_exhaustion.inputBytes = some while_exhaustion.expected :=
  while_exhaustion.source_execution
theorem changed_request_succeeds :
    replayDetailed success.limits success.original success.syntaxRows success.marks success.inputBytes =
      some success.expected := success.source_execution
theorem parallel_failures_do_not_project_to_legacy_results :
    executeValue division_failure.limits division_failure.lowered division_failure.request = none ∧
    executeValue while_exhaustion.limits while_exhaustion.lowered while_exhaustion.request = none :=
  by decide +kernel
theorem profile_rejection_has_no_runtime_diagnostic :
    executeDetailed division_failure.limits
      (division_failure.lowered.map fun row =>
        match row.op with
        | .parallelCollect index collected _ => { row with op := .parallelCollect index collected "4097" }
        | _ => row)
      division_failure.request = none := by decide +kernel
""")
    return _render_file(TERMINAL_NAMESPACE, "\n".join(blocks), TERMINAL_DECLARATIONS)
