#!/usr/bin/env python3
"""Stage a selected OneStrata original fusion trace for fresh GeoLean replay."""

import argparse
import json
from math import prod
from pathlib import Path
import re
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import _float, _pairs, canonical, decode, raw_digest, validate_value
from geolean.core.errors import VerificationError, require
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document
from tools.approved_publication_replay import read_original


MODULE = "GeoLean.OneStrata.R01.OriginalFusionTrace"
NONLINEAR_MODULE = "GeoLean.OneStrata.R01.OriginalFusionNonlinear"
NAMESPACE = "OneStrataOriginalFusionInput"
CLAIM = NAMESPACE + ".registeredFusionWords"
NONLINEAR_CLAIM = NAMESPACE + ".registeredFusionProbabilities"
REGISTRATION = "scicert-onestrata-r01-fusion-registration/1"
TRACE = "onestrata-fit-inference-trace/1"
CAPTURE = "onestrata-single-context-forward-capture/2"
PUBLICATION = "scicert-onestrata-r01-fusion-originals/1"
MANIFEST = "fusion-replay-inputs.json"
_CODE = "ONESTRATA_FUSION_TRACE"
_PIN = re.compile(r"sha256:[a-f0-9]{64}")
_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000, string_chars=4096)
_MAX_TENSOR_BYTES = 24 * 1024 * 1024
_MAX_SOURCE = 64 * 1024 * 1024
_WIDTHS = {"float16": 2, "bfloat16": 2, "float32": 4, "float64": 8}
_AXES = ["batch", "context_position", "age_bin"]
_ROLES = (
    "global_probabilities", "global_floor", "global_log", "local_logits", "scaled_local", "fused_logits",
    "fused_log_probability", "learned_probabilities", "working_age_grid_ma", "fusion_scale",
)
_META_ROLES = ("checkpoint", "config", "runtime_registration", "fusion_registration", "forward_capture", "fused_export")


def _is_pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _fields(value, keys, role):
    require(type(value) is dict and value.keys() == set(keys), _CODE + "_" + role)
    return value


def _selected_raw(path, pin, blocked):
    require(_is_pin(pin) and pin not in blocked, _CODE + "_SELECTION")
    raw = read_original(Path(path).absolute(), _LIMITS.bytes, _CODE)
    require(raw_digest(raw) == pin, _CODE + "_SELECTION", str(path))
    return raw


def _capture(raw):
    try:
        return decode(raw, _LIMITS)
    except VerificationError as error:
        if error.code != "INTEGER_LIMIT":
            raise

    # The normal decoder has already checked the byte, UTF-8 and depth bounds.
    # The original capture also admits the two unsigned PyTorch seed fields.
    def number(token):
        require(len(token) <= 20 and token != "-0", _CODE + "_CAPTURE")
        value = int(token)
        require(-(2**63) <= value < 2**64, _CODE + "_CAPTURE")
        return value

    capture = json.loads(raw, parse_int=number, parse_float=_float, parse_constant=_float, object_pairs_hook=_pairs)
    runtime = capture.get("runtime") if type(capture) is dict else None
    if type(runtime) is dict and runtime.get("format") == "onestrata-forward-runtime-observation/1":
        for name in ("forward_entry", "forward_exit"):
            row = runtime.get(name, {})
            generator = row.get("pytorch_generators", {}).get("cpu", {})
            seed = generator.get("initial_seed")
            if type(seed) is int and seed >= 2**63:
                generator["initial_seed"] = str(seed)
    return validate_value(capture, _LIMITS)


def select_materials(trace_raw, registration_raw, capture_raw, *, read, blocked=frozenset()):
    """Audit every reference and layout before reading original tensor words."""
    trace_pin, registration_pin, capture_pin = map(raw_digest, (trace_raw, registration_raw, capture_raw))
    selected_pins = (trace_pin, registration_pin, capture_pin)
    require(len(set(selected_pins)) == 3 and blocked.isdisjoint(selected_pins), _CODE + "_SELECTION")
    trace = _fields(decode(trace_raw, _LIMITS), (
        "format", "release_id", "source_tree_sha256", "code_git_commit", "entry_point", "branch", "originals", "stages",
    ), "MANIFEST")
    registration = _fields(decode(registration_raw, _LIMITS), (
        "format", "stage", "checkpoint_sha256", "config_sha256", "runtime_registration_sha256", "shape",
        "global_dtype", "local_dtype", "axis_dtype", "output_dtype", "scale", "max_bytes", "absolute_allowances",
    ), "REGISTRATION")
    capture = _capture(capture_raw)
    require(trace["format"] == TRACE and registration["format"] == REGISTRATION and type(capture) is dict
            and capture.get("format") == CAPTURE, _CODE + "_FORMAT")
    originals = trace["originals"]
    require(type(originals) is dict and set(_META_ROLES) <= originals.keys(), _CODE + "_ORIGINALS")
    known = set()
    for row in originals.values():
        row = _fields(row, ("sha256", "bytes"), "ORIGINALS")
        pin = row["sha256"]
        require(_is_pin(pin) and pin not in blocked and type(row["bytes"]) is int and row["bytes"] > 0,
                _CODE + "_ORIGINALS")
        known.add(pin)
    runtime = registration["runtime_registration_sha256"]
    meta = (registration["checkpoint_sha256"], registration["config_sha256"], runtime, registration_pin,
            capture_pin, capture["fused_export_sha256"])
    require(len(set(meta)) == len(meta) and tuple(originals[role]["sha256"] for role in _META_ROLES) == meta
            and originals["fusion_registration"]["bytes"] == len(registration_raw)
            and originals["forward_capture"]["bytes"] == len(capture_raw)
            and (capture["checkpoint_sha256"], capture["config_sha256"]) == meta[:2], _CODE + "_LINEAGE")
    observed = capture["fused_native_words_sha256"]["local_time_probs"]
    require(_is_pin(observed) and observed not in blocked | known, _CODE + "_OBSERVED_OUTPUT")

    shape = registration["shape"]
    global_type, local_type, output_type, axis_type = (registration[key] for key in (
        "global_dtype", "local_dtype", "output_dtype", "axis_dtype",
    ))
    require(type(shape) is list and len(shape) == 3 and all(type(n) is int and n > 0 for n in shape)
            and shape[0] == 1 and prod(shape) <= 300_000
            and all(type(dtype) is str and dtype in _WIDTHS for dtype in (global_type, local_type, output_type, axis_type)),
            _CODE + "_SHAPE")
    capture_tensor = capture["runtime"]["forward_exit"]["tensor_roles"]["local_time_probs"]
    require(capture_tensor["shape"] == shape and capture_tensor["dtype"] == capture["probability_dtype"] == "torch." + output_type,
            _CODE + "_SHAPE")
    stage = _fields(trace["stages"].get(registration["stage"]), ("decision", "inputs", "outputs"), "STAGE")
    require(stage["decision"] == "observed" and type(stage["inputs"]) is dict and type(stage["outputs"]) is dict,
            _CODE + "_STAGE")
    outputs = stage["outputs"]
    dtypes = (global_type,) * 3 + (local_type,) * 2 + (output_type,) * 3 + (axis_type, "float64")
    layouts = [(shape, _AXES)] * 8 + [([shape[-1]], ["age_bin"]), ([], [])]
    roster, amount = {}, 0
    for role, dtype, (extents, axes) in zip(_ROLES, dtypes, layouts, strict=True):
        size = prod(extents) * _WIDTHS[dtype]
        row = _fields(outputs.get(role), ("format", "dtype", "shape", "axes", "bytes", "sha256"), "TENSOR")
        pin = row["sha256"]
        expected = {"format": "onestrata-tensor/1", "dtype": dtype, "shape": extents, "axes": axes,
                    "bytes": size, "sha256": pin}
        require(_is_pin(pin) and pin not in blocked | known | {trace_pin}
                and canonical(row, _LIMITS) == canonical(expected, _LIMITS), _CODE + "_TENSOR", role)
        roster[role] = (pin, size)
        amount += size
    require(roster["learned_probabilities"][0] == observed, _CODE + "_OBSERVED_OUTPUT")
    maximum = registration["max_bytes"]
    require(type(maximum) is int and 0 < amount <= min(maximum, _MAX_TENSOR_BYTES), _CODE + "_TENSOR_BUDGET")

    data = {}
    for role, (pin, size) in roster.items():
        raw = read(pin, size)
        require(type(raw) is bytes and len(raw) == size and raw_digest(raw) == pin, _CODE + "_WORDS", role)
        data[role] = (pin, raw)
    return (*meta, observed), data


def render(trace_raw, registration_raw, capture_raw, *, read, blocked=frozenset(), reject=False, nonlinear=False):
    selected, data = select_materials(trace_raw, registration_raw, capture_raw, read=read, blocked=blocked)
    sections = [
        f"import {WIRE_MODULE}", f"import {MODULE}", "set_option maxRecDepth 60000",
        "set_option maxHeartbeats 25000000", f"namespace {NAMESPACE}", f"open {MODULE}",
        render_document("chosenRegistration", registration_raw, limits=_LIMITS, source_limit=_MAX_SOURCE),
        render_document("chosenTrace", trace_raw, limits=_LIMITS, source_limit=_MAX_SOURCE),
        "def selection : Selection := ⟨" + ", ".join(map(json.dumps, selected)) + "⟩",
    ]
    if nonlinear:
        sections.insert(2, f"import {NONLINEAR_MODULE}")
    for index, (pin, raw) in enumerate(data.values()):
        chunks = []
        for offset in range(0, len(raw), 512):
            name = f"tensor{index}Part{len(chunks)}"
            chunks.append(name)
            values = ", ".join(map(str, raw[offset:offset + 512]))
            sections.append(f"def {name} : List UInt8 := [{values}]")
        sections.append(f"def tensor{index} : TensorOriginal := ⟨{json.dumps(pin)}, [" + ", ".join(chunks) + "].flatten⟩")
    sections.append("def selectedWords : OriginalWords := ⟨" +
                    ", ".join(f"tensor{index}" for index in range(len(data))) + "⟩")
    result = "none" if reject else "some ()"
    claim = (NONLINEAR_CLAIM if nonlinear else CLAIM).rsplit(".", 1)[1]
    entry_point = f"{NONLINEAR_MODULE}.replay" if nonlinear else "replayTrace"
    sections.extend((
        f"theorem {claim} :",
        "    GeoLean.Wire.Grammar.ByteDocument chosenRegistrationBytes chosenRegistrationValue ∧",
        "    GeoLean.Wire.Grammar.ByteDocument chosenTraceBytes chosenTraceValue ∧",
        f"    {entry_point} selection chosenRegistrationValue chosenTraceValue selectedWords = {result} := by",
        "  exact ⟨chosenRegistrationValid, chosenTraceValid, by decide +kernel⟩",
        f"#print axioms {claim}",
    ))
    if nonlinear:
        sections.append(f"#print axioms {NONLINEAR_MODULE}.replayTrace_of_replay")
    sections.extend((f"end {NAMESPACE}", ""))
    raw = "\n".join(sections).encode("utf-8")
    require(len(raw) <= _MAX_SOURCE, _CODE + "_SOURCE_BUDGET")
    return raw


def render_publication(path, pin, *, blocked=frozenset(), nonlinear=False):
    """Open the exact observer-bound closure prepared by the installed publisher."""
    path = Path(path).absolute()
    require(path.name == MANIFEST, _CODE + "_PUBLICATION")
    raw = _selected_raw(path, pin, blocked)
    publication = _fields(decode(raw, _LIMITS), (
        "format", "status", "provider_issue_sha256", "issue_sha256", "observer_attestation_sha256",
        "trust_snapshot_sha256", "checker_sha256", "fusion_receipt_sha256", "fusion_status",
        "roles", "tensor_members", "files", "geolean_kernel_replay_established", "field_qualification_established",
    ), "PUBLICATION")
    require(raw == canonical(publication, _LIMITS)
            and (publication["format"], publication["status"]) == (PUBLICATION, "EXACT_OBSERVED_FIT_ORIGINALS_PREPARED")
            and publication["geolean_kernel_replay_established"] is publication["field_qualification_established"] is False
            and publication["fusion_status"] in ("WITHIN", "EXCEEDS", "UNRESOLVED"), _CODE + "_PUBLICATION")
    scope = (publication[key] for key in (
        "provider_issue_sha256", "issue_sha256", "observer_attestation_sha256",
        "trust_snapshot_sha256", "checker_sha256", "fusion_receipt_sha256",
    ))
    require(all(_is_pin(digest) and digest not in blocked for digest in scope), _CODE + "_PUBLICATION")
    roles = _fields(publication["roles"], ("trace", "registration", "capture"), "PUBLICATION")
    members = _fields(publication["tensor_members"], _ROLES, "PUBLICATION")
    require(all(map(_is_pin, members.values())), _CODE + "_PUBLICATION")
    files = publication["files"]
    require(type(files) is dict and all(map(_is_pin, files)) and files.keys().isdisjoint(blocked | {pin}),
            _CODE + "_PUBLICATION")
    for role, ref in roles.items():
        _fields(ref, ("path", "bytes", "sha256"), "PUBLICATION")
        require(_is_pin(ref["sha256"]) and files.get(ref["sha256"]) == ref, _CODE + "_PUBLICATION", role)
    require(files.keys() == {*(row["sha256"] for row in roles.values()), *members.values()}, _CODE + "_CLOSURE")
    for digest, ref in files.items():
        _fields(ref, ("path", "bytes", "sha256"), "PUBLICATION")
        require(ref["sha256"] == digest and ref["path"] == "objects/" + digest[7:]
                and type(ref["bytes"]) is int and 0 < ref["bytes"] <= _LIMITS.bytes, _CODE + "_PUBLICATION", digest)

    def selected(digest, size):
        ref = files.get(digest)
        require(ref is not None and ref["bytes"] == size, _CODE + "_CLOSURE", digest)
        return read_original(path.parent / ref["path"], size, _CODE + "_WORDS")

    traced, registered, captured = (
        _selected_raw(path.parent / roles[role]["path"], roles[role]["sha256"], blocked)
        for role in ("trace", "registration", "capture")
    )
    for role, original in zip(("trace", "registration", "capture"), (traced, registered, captured), strict=True):
        require(len(original) == roles[role]["bytes"], _CODE + "_CLOSURE", role)
    trace = decode(traced, _LIMITS)
    registration = decode(registered, _LIMITS)
    selected_outputs = trace["stages"][registration["stage"]]["outputs"]
    require(all(selected_outputs[role]["sha256"] == digest for role, digest in members.items()),
            _CODE + "_CLOSURE")
    return render(traced, registered, captured, read=selected, blocked=blocked, nonlinear=nonlinear)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("publication", "trace", "registration", "capture"):
        parser.add_argument(f"--{role}", type=Path)
        parser.add_argument(f"--{role}-sha256")
    parser.add_argument("--originals", type=Path)
    parser.add_argument("--blocked-sha256", action="append", default=[])
    parser.add_argument("--nonlinear", action="store_true", help="check represented arithmetic and original nonlinear tensors")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        blocked = frozenset(args.blocked_sha256)
        require(all(map(_is_pin, blocked)), _CODE + "_SELECTION")
        manual = (args.trace, args.trace_sha256, args.registration, args.registration_sha256,
                  args.capture, args.capture_sha256, args.originals)
        if args.publication is not None:
            require(all(value is None for value in manual), _CODE + "_SELECTION")
            source = render_publication(args.publication, args.publication_sha256, blocked=blocked,
                                        nonlinear=args.nonlinear)
        else:
            require(args.publication_sha256 is None and all(value is not None for value in manual), _CODE + "_SELECTION")
            root = args.originals.absolute()
            require(root.resolve(strict=True) == root and root.is_dir(), _CODE + "_SELECTION")
            traced, registered, captured = (
                _selected_raw(getattr(args, name), getattr(args, name + "_sha256"), blocked)
                for name in ("trace", "registration", "capture")
            )
            source = render(traced, registered, captured, blocked=blocked, nonlinear=args.nonlinear,
                            read=lambda pin, size: read_original(root / pin[7:], size, _CODE + "_WORDS"))
        with args.output.open("xb") as stream:
            stream.write(source)
    except (OSError, VerificationError, ValueError, TypeError, KeyError, AttributeError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
