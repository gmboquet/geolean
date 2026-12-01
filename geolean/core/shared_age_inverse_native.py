"""Check an original shared-age publication in an approved Lean environment."""

from fractions import Fraction
import json
from pathlib import Path, PurePosixPath
import re

from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .observation_native import publication_literal
from .owned_kernel import check_owned_source
from .registered_fem_native import _verify_custody

MODULE = "GeoLean.Dynamics.SharedAgeInverseInputs"
THEOREM = "SharedAgeCandidateInput.certified"
OBSERVED_MODULE = "InverseCandidateObserved"
INVENTORY_FORMAT = "scicert-e2e-shared-age-original-inputs/1"
INVERSE_REPORT_FORMAT = "scicert-e2e-shared-age-inverse-uq/1"
ALIGNMENT_FORMAT = "scicert-e2e-shared-bp-acquisition-alignment/8"
FORCING_FORMAT = "scicert-e2e-upstream-fem-forcing/2"
_FORWARD_FORMAT = "scicert-e2e-forward-original-publication/1"
_SHARED_ROLES = {
    "execution": "protocol", "numerical": "numerical", "request": "fem_request", "registration": "registration",
}
_INVERSE_DOCUMENTS = (
    "protocol", "alignment", "numerical", "fem_request", "registration",
    "affine_source", "base_trajectory", "base_publication", "chronology",
    "readouts", "inverse_report",
)
_OBSERVATION_DOCUMENTS = ("observation_context", "fossils")
DOCUMENTS = (*_INVERSE_DOCUMENTS, *_OBSERVATION_DOCUMENTS, "observation_publication", "identification")
_REQUEST_HEADER = {
    "format": "scicert-formal-proof-request/1",
    "task_id": "PROOF-REQUEST-E2E-INVERSE-UQ",
    "requested_handoff": "GL-E2E-INVERSE-UQ-HANDOFF",
    "candidate_binding_task": "GL-E2E-INVERSE-UQ-BIND-REQUEST",
    "original_publication_task": "E2E-INVERSE-UQ-PUBLISH-INPUTS",
    "scicert_intake_task": "GEOLEAN-IN-E2E-INVERSE-UQ",
    "target": "registered_continuum_fem_qoi",
    "model": "Registered two-cell mixed FEM, affine forced histories and shared integer BP ages",
    "proposition": (
        "For the original controlled protocol, prove the reported joint fit support, posterior normalizer bounds "
        "and history probability bounds, temporal ordering and signed BP age-difference sections under the "
        "registered continuum quantity, input custody and model scope."
    ),
    "expected_theorem": THEOREM,
    "upstream_receipts": [
        "GL-E2E-COUPLED-DYNAMICS-HANDOFF", "GL-E2E-FOSSIL-LIKELIHOOD-HANDOFF", "GL-W45-A02-HANDOFF",
    ],
}
_REQUEST_VERSIONS = {
    "alignment": ALIGNMENT_FORMAT,
    "inverse_report": INVERSE_REPORT_FORMAT,
    "geoLean_original_input_inventory": INVENTORY_FORMAT,
}
_HISTORY_PATH = "histories/{history_index}/trajectory.json"
_CELL_PATH = "histories/{history_index}/cells/{cell_index}.json"
_MAX_SOURCE = 16 * 1024 * 1024
_MAX_AGE = 10_000_000
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


def _object(value, fields):
    require(type(value) is dict and set(value) == set(fields), "INVERSE_INPUT_FIELDS")
    return value


def _sha256(value):
    require(type(value) is str and _DIGEST.fullmatch(value), "INVERSE_INPUT_DIGEST")
    return value


def _read(path, limit):
    require(path.is_file(), "INVERSE_INPUT_FILE", str(path))
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    require(0 < len(raw) <= limit, "INVERSE_INPUT_BYTES", path.name)
    return raw


def _artifact_path(root, original, role):
    require(type(original) is str and len(original) <= 512 and all(
        re.fullmatch(r"[A-Za-z0-9_.-]+", part) and part not in (".", "..")
        for part in original.split("/")
    ), "INVERSE_INPUT_PATH", role)
    resolved = (root / PurePosixPath(original)).resolve()
    require(resolved.is_relative_to(root), "INVERSE_INPUT_PATH", role)
    return resolved


def _request_original(path, expected, limits):
    raw = _read(Path(path), min(256 * 1024, limits.bytes))
    require(raw_digest(raw) == _sha256(expected), "INVERSE_PROOF_REQUEST", "original request digest")
    request = decode(raw, limits)
    require(type(request) is dict, "INVERSE_REQUEST_SCOPE")
    for key, value in _REQUEST_HEADER.items():
        require(request.get(key) == value, "INVERSE_REQUEST_SCOPE", key)
    versions = request.get("wire_versions")
    require(versions in (_REQUEST_VERSIONS, {**_REQUEST_VERSIONS, "forcing_registration": FORCING_FORMAT}),
            "INVERSE_REQUEST_VERSION")
    require(request.get("history_artifacts") == [
        {"path": _HISTORY_PATH, "role": "whole history"},
        {"path": _CELL_PATH, "role": "original cell trajectory"},
    ], "INVERSE_REQUEST_HISTORY")
    names = request.get("history_order")
    require(type(names) is list and len(names) == 2 and all(type(name) is str and name for name in names)
            and names[0] != names[1], "INVERSE_REQUEST_HISTORY")
    return request


def _match_request_roles(request, files, histories):
    roles = request.get("source_roles")
    require(type(roles) is dict and roles.keys() == files.keys(), "INVERSE_REQUEST_ROLES")
    selected_sizes = {}
    for role, declared in roles.items():
        entry = _object(files[role], ("path", "sha256"))
        require(type(declared) is dict and type(declared.get("publisher")) is str and declared["publisher"],
                "INVERSE_REQUEST_ROLES", role)
        require(type(declared.get("publication_path")) is str and entry["path"] == declared["publication_path"],
                "INVERSE_REQUEST_ROLE_PATH", role)
        if "available_original" in declared:
            original = declared["available_original"]
            require(type(original) is dict and type(original.get("bytes")) is int and original["bytes"] > 0
                    and _sha256(entry["sha256"]) == _sha256(original.get("sha256")),
                    "INVERSE_REQUEST_ORIGINAL", role)
            selected_sizes[role] = original["bytes"]

    require([row["history_id"] for row in histories] == request["history_order"], "INVERSE_REQUEST_HISTORY")
    for history_index, row in enumerate(histories):
        trajectory = _object(row["trajectory"], ("path", "sha256"))
        require(trajectory["path"] == _HISTORY_PATH.format(history_index=history_index),
                "INVERSE_REQUEST_HISTORY_PATH", f"history[{history_index}]")
        for cell_index, cell in enumerate(row["cells"]):
            entry = _object(cell, ("path", "sha256"))
            require(entry["path"] == _CELL_PATH.format(history_index=history_index, cell_index=cell_index),
                    "INVERSE_REQUEST_HISTORY_PATH", f"history[{history_index}].cell[{cell_index}]")
    return selected_sizes


def _match_forward_originals(path, expected, request, documents, measured, exact_output, budget):
    limits = budget.limits
    shared = request.get("shared_study") if request is not None else None
    require(type(shared) is dict and shared.get("required_protocol") == "forward.execution"
            and shared.get("theorem_scope") == "GeoLean.Historical.SharedStudyIdentification.SameOriginals"
            and shared.get("raw_byte_pairs") == {key: f"inverse.{value}" for key, value in _SHARED_ROLES.items()}
            and shared.get("independent_host_pins") == list(_SHARED_ROLES.values()),
            "INVERSE_FORWARD_REQUEST")
    linked = shared.get("forward_proof_request")
    require(type(linked) is dict, "INVERSE_FORWARD_REQUEST")
    request_pin = _sha256(linked.get("sha256"))
    path = Path(path)
    raw = _read(path, min(256 * 1024, limits.bytes))
    require(raw_digest(raw) == _sha256(expected), "INVERSE_FORWARD_INVENTORY")
    forward = decode(raw, limits)
    require(type(forward) is dict and forward.get("format") == _FORWARD_FORMAT, "INVERSE_FORWARD_INVENTORY")
    require(forward.get("proof_request_sha256") == request_pin, "INVERSE_FORWARD_REQUEST")
    files = forward.get("files")
    require(type(files) is dict and files.keys() == {"source", "publication", *_SHARED_ROLES},
            "INVERSE_FORWARD_ROLES")
    pins = {role: measured[role] for role in _SHARED_ROLES.values()}
    require(forward.get("inverse_original_pins") == pins, "INVERSE_FORWARD_ORIGINAL")
    bounds = forward.get("requested_fem_bounds")
    require(type(bounds) is dict and bounds.get("discreteOutput") == exact_output, "INVERSE_FORWARD_FEM_OUTPUT")
    root = path.parent.resolve()
    remaining = min(_MAX_SOURCE, limits.bytes) - len(raw)
    for forward_role, inverse_role in _SHARED_ROLES.items():
        entry = _object(files[forward_role], ("path", "sha256", "bytes"))
        original = documents[inverse_role]
        require(entry["sha256"] == pins[inverse_role] and type(entry["bytes"]) is int
                and entry["bytes"] == len(original), "INVERSE_FORWARD_ORIGINAL", forward_role)
        selected = _artifact_path(root, entry["path"], f"forward.{forward_role}")
        found = _read(selected, min(remaining, len(original)))
        require(found == original, "INVERSE_FORWARD_ORIGINAL", forward_role)
        remaining -= len(found)
        budget.tick()
    return forward


def _inventory(path, expected, expected_request, budget, request):
    limits = budget.limits
    raw = _read(path, min(256 * 1024, limits.bytes))
    require(raw_digest(raw) == _sha256(expected), "INVERSE_INVENTORY_DIGEST")
    manifest = _object(decode(raw, limits), (
        "format", "proof_request_sha256", "files", "histories", "exact_discrete_output",
    ))
    require(manifest["format"] == INVENTORY_FORMAT, "INVERSE_INVENTORY_VERSION")
    require(manifest["proof_request_sha256"] == _sha256(expected_request), "INVERSE_PROOF_REQUEST")
    files = _object(manifest["files"], DOCUMENTS)
    histories = manifest["histories"]
    require(type(histories) is list and len(histories) == 2, "INVERSE_HISTORY_ROSTER")
    for row in histories:
        _object(row, ("history_id", "trajectory", "cells"))
        cells = row["cells"]
        require(type(cells) is list and 0 < len(cells) <= 8, "INVERSE_CELL_ROSTER")
    sizes = _match_request_roles(request, files, histories) if request is not None else {}
    root = path.parent.resolve()
    available = min(_MAX_SOURCE, limits.bytes) - len(raw)
    read_files = {}
    measured = {}

    def artifact(entry, role):
        nonlocal available
        record = _object(entry, ("path", "sha256"))
        original = record["path"]
        resolved = _artifact_path(root, original, role)
        if original not in read_files:
            contents = _read(resolved, available)
            read_files[original] = contents, raw_digest(contents)
            available -= len(contents)
        contents, pin = read_files[original]
        require(pin == _sha256(record["sha256"]), "INVERSE_ARTIFACT_DIGEST", role)
        require(role not in sizes or len(contents) == sizes[role], "INVERSE_REQUEST_ORIGINAL", role)
        measured[role] = pin
        budget.tick()
        return contents

    documents = {role: artifact(files[role], role) for role in DOCUMENTS}
    originals = []
    for index, row in enumerate(histories):
        prefix = f"history[{index}]"
        originals.append((
            row["history_id"], artifact(row["trajectory"], prefix),
            [artifact(cell, f"{prefix}.cell[{ordinal}]") for ordinal, cell in enumerate(row["cells"])],
        ))
    return documents, originals, manifest["exact_discrete_output"], measured


def _rational(value, bits):
    require(type(value) is str and len(value) <= 2 * bits + 3
            and re.fullmatch(r"-?[0-9]+/[1-9][0-9]*", value), "INVERSE_FEM_BOUND")
    rational = Fraction(value)
    require(value == f"{rational.numerator}/{rational.denominator}" and
            max(rational.numerator.bit_length(), rational.denominator.bit_length()) <= bits,
            "INVERSE_FEM_BOUND")
    return f"(({rational.numerator} : ℚ) / {rational.denominator})"


def _ages(value):
    require(type(value) is list and len(value) <= 4096 and all(
        type(age) is int and 0 <= age <= _MAX_AGE for age in value
    ), "INVERSE_AGE_WITNESS")
    return json.dumps(value)


def _witnesses(names, originals, identification, count):
    support = identification["shared_age_support"]["candidate_support"]
    require(type(support) is dict and set(support) == set(names), "INVERSE_HISTORY_ROSTER")
    require(identification["assessed_history_ids"] == names, "INVERSE_HISTORY_ROSTER")
    outer, inner = [], []
    for name, trajectory, raws in originals:
        history = support[name]
        require(history["trajectory_sha256"] == raw_digest(trajectory), "INVERSE_HISTORY_DIGEST", name)
        coarse = history["groups"]
        require(type(coarse) is list and 0 < len(coarse) <= 1024, "INVERSE_GROUP_ROSTER", name)
        groups = [(group["readout_group"], group["partition"]) for group in coarse]
        require(len(set(groups)) == len(groups) and all(
            partition in ("fit", "calibration", "confirmation") for _, partition in groups
        ), "INVERSE_GROUP_ROSTER", name)
        cells = history["shared_continuum_support"]["cells"]
        require(type(cells) is list and len(cells) == len(raws) == count, "INVERSE_CELL_ROSTER", name)
        cell_witnesses, inner_rows = [], []
        for ordinal, (cell, raw) in enumerate(zip(cells, raws, strict=True)):
            require(cell["trajectory_sha256"] == raw_digest(raw), "INVERSE_CELL_DIGEST", f"{name}/{ordinal}")
            rows = cell["groups"]
            require([(row["readout_group"], row["partition"]) for row in rows] == groups,
                    "INVERSE_GROUP_ROSTER", f"{name}/{ordinal}")
            possible, chosen, certain = [], [], []
            for row in rows:
                possible.append(_ages(row["possible_shared_ages_bp"]))
                age = row["witness_shared_age_bp"]
                require(age is None or (type(age) is int and 0 <= age <= _MAX_AGE), "INVERSE_AGE_WITNESS")
                chosen.append("none" if age is None else f"some {age}")
                if row["partition"] != "confirmation":
                    certain.append(_ages(row["certain_shared_ages_bp"]))
            cell_witnesses.append(f"⟨[{', '.join(possible)}], [{', '.join(chosen)}]⟩")
            inner_rows.append(f"[{', '.join(certain)}]")
        coarse_ages = ", ".join(_ages(group["possible_shared_ages_bp"]) for group in coarse)
        outer.append(f"⟨[{coarse_ages}], [{', '.join(cell_witnesses)}]⟩")
        inner.append(inner_rows)
    paired = [f"⟨{left}, {right}⟩" for left, right in zip(*inner, strict=True)]
    return ", ".join(outer), f"[{', '.join(paired)}]"


def _source_bytes(name, raw):
    require(all(32 <= byte < 127 or byte in (9, 10, 13) for byte in raw), "INVERSE_INPUT_ASCII", name)
    text = raw.decode("ascii")
    pieces = (json.dumps(text[index:index + 4096]) for index in range(0, len(text), 4096))
    values = ",\n  ".join(f"{piece}.toUTF8.data.toList" for piece in pieces)
    return f"def {name} : List UInt8 := List.flatten [\n  {values}]\n"


def candidate_declarations(inventory, expected, expected_request, *, budget, proof_request=None,
                           forward_inventory=None, expected_forward_inventory=None,
                           include_identification=False, forward_originals=None, forward_custody=None):
    """Measure the selected inputs and emit their declarations in a shared namespace."""
    limits = budget.limits
    require((forward_inventory is None) == (expected_forward_inventory is None), "INVERSE_FORWARD_SELECTION")
    require(forward_inventory is None or proof_request is not None, "INVERSE_FORWARD_REQUEST")
    require((forward_originals is None) == (forward_custody is None)
            and (forward_originals is None or forward_inventory is not None), "INVERSE_FORWARD_SELECTION")
    request = _request_original(proof_request, expected_request, limits) if proof_request is not None else None
    doc, originals, output, measured = _inventory(Path(inventory), expected, expected_request, budget, request)
    if forward_inventory is not None:
        selected = _match_forward_originals(forward_inventory, expected_forward_inventory, request, doc, measured,
                                            output, budget)
        if forward_originals is not None:
            require(type(forward_originals) is dict and forward_originals.keys() == selected["files"].keys()
                    and forward_custody == selected.get("custody"), "INVERSE_FORWARD_SELECTION")
            for role, raw in forward_originals.items():
                entry = _object(selected["files"][role], ("path", "sha256", "bytes"))
                require(type(raw) is bytes and 0 < len(raw) <= limits.bytes
                        and type(entry["bytes"]) is int and len(raw) == entry["bytes"]
                        and raw_digest(raw) == _sha256(entry["sha256"]), "INVERSE_FORWARD_ORIGINAL", role)
                budget.tick()
    _verify_custody(*(doc[key] for key in (
        "numerical", "fem_request", "registration", "affine_source", "base_trajectory",
    )), limits)
    try:
        protocol, alignment, numerical, identification, report = (decode(doc[key], limits) for key in (
            "protocol", "alignment", "numerical", "identification", "inverse_report",
        ))
        protocol_id = raw_digest(b"scicert-core/0.2\0" + canonical({
            "format": "scicert-e2e-geoscience-protocol-identity/0.1",
            "protocol": {key: value for key, value in protocol.items() if key != "identity"},
        }, limits))
        require(protocol["identity"] == {"digest": protocol_id, "algorithm": "scicert-canonical-json-sha256-domain"},
                "INVERSE_PROTOCOL_DIGEST")
        require(type(report) is dict and report.get("format") == INVERSE_REPORT_FORMAT,
                "INVERSE_REPORT_VERSION")
        if request is not None:
            require(alignment.get("format") == ALIGNMENT_FORMAT, "INVERSE_REQUEST_VERSION", "alignment")
            if "forcing_registration" in request["wire_versions"]:
                registration = decode(doc["registration"], limits)
                require(type(registration) is dict and registration.get("format") == FORCING_FORMAT,
                        "INVERSE_REQUEST_VERSION", "forcing registration")
        require(identification["protocol_digest"] == protocol_id, "INVERSE_PROTOCOL_DIGEST")
        names = [row["history_id"] for row in protocol["candidates"]]
        require(len(names) == 2 and len(set(names)) == 2 and names == [row[0] for row in originals],
                "INVERSE_HISTORY_ROSTER")
        depth = alignment["continuum_dyadic_depth"]
        require(type(depth) is int and 1 <= depth <= 3, "INVERSE_PARTITION_DEPTH")
        enclosure = numerical["flux"]["qoi"]["enclosure"]
        bits = min(4096, limits.input_integer_bits)
        radius, exact, lower, upper = (_rational(value, bits) for value in (
            numerical["solver"]["algebraic_radius"], output, enclosure["lower"], enclosure["upper"],
        ))
        count = 1 if lower == upper else 2 ** depth
        histories, ages = _witnesses(names, originals, identification, count)
        posterior = identification["fitted_shared_age_posterior"]
        require(type(posterior) is dict, "INVERSE_POSTERIOR")
        pin_fields = {
            "protocol_digest": protocol_id,
            "alignment_sha256": measured["alignment"],
            "continuum_fem_packet_sha256": numerical["identities"]["packet_sha256"],
            "continuum_dyadic_depth": depth,
            "identification_sha256": raw_digest(canonical(identification, limits)),
        }
        posterior_pin = raw_digest(canonical(posterior, limits))
        require(all(type(report.get(key)) is type(value) and report[key] == value for key, value in pin_fields.items())
                and report["fitted_posterior"]["posterior_sha256"] == posterior_pin,
                "INVERSE_REPORT_CUSTODY")
        inverse_pins = [*pin_fields.values(), posterior_pin]
    except (AttributeError, KeyError, TypeError, ValueError) as exc:
        raise VerificationError("INVERSE_PUBLICATION_FIELDS", "Invalid inverse publication or identification fields") from exc

    def pins(values):
        return "⟨" + ", ".join(json.dumps(value) for value in values) + "⟩"

    parts = ["""namespace SharedAgeCandidateInput
open GeoLean.Wire GeoLean.Dynamics.SharedAgeInverseInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000
"""]
    emitted = {}

    def original_bytes(name, raw):
        pin = raw_digest(raw)
        if pin in emitted:
            parts.append(f"def {name} : List UInt8 := {emitted[pin]}\n")
        else:
            emitted[pin] = name
            parts.append(_source_bytes(name, raw))

    for index, (_, trajectory, cells) in enumerate(originals):
        original_bytes(f"candidate{index}", trajectory)
        for ordinal, cell in enumerate(cells):
            original_bytes(f"candidate{index}Cell{ordinal}", cell)
    for role in (*_INVERSE_DOCUMENTS, *_OBSERVATION_DOCUMENTS):
        original_bytes(role, doc[role])
    if include_identification:
        original_bytes("identificationBytes", doc["identification"])
    history_roles = ", ".join(
        f"⟨candidate{index}, [{', '.join(f'candidate{index}Cell{i}' for i in range(count))}]⟩"
        for index in range(len(originals))
    )
    age_pins = pins(measured[key] for key in ("affine_source", "chronology", "readouts", "registration"))
    observation_pins = pins(measured[key] for key in ("protocol", "chronology", "fossils"))
    publication = publication_literal(doc["observation_publication"], limits)
    parts.append(f"""
def wireLimits : Limits :=
  ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def original : OriginalRequest :=
  ⟨⟨{', '.join(_INVERSE_DOCUMENTS)}, [{history_roles}]⟩, {', '.join(_OBSERVATION_DOCUMENTS)}⟩
def custody : Custody := ⟨{pins(inverse_pins)}, {age_pins}, {observation_pins}⟩
def witnesses : Witnesses := ⟨⟨{radius}, {exact}, {lower}, {upper}⟩, {publication},
  {histories}, {ages}⟩
end SharedAgeCandidateInput
""")
    source = "".join(parts)
    require(len(source.encode("utf-8")) <= min(_MAX_SOURCE, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def _render_candidate(inventory, expected, expected_request, *, budget, proof_request,
                      forward_inventory, expected_forward_inventory, observed_interface):
    declarations, measured = candidate_declarations(
        inventory, expected, expected_request, budget=budget, proof_request=proof_request,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
    )
    limits = budget.limits
    bits = min(4096, limits.input_integer_bits)
    admission = ""
    premise = " (accepted : result.isSome = true)"
    admission_audit = ""
    if not observed_interface:
        admission = """theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have denied : ¬ (result.isSome = true) := by decide +kernel
    fail "INVERSE_REPORT_REPLAY: kernel verified the negation"

"""
        premise = ""
        admission_audit = "#print axioms accepted\n"
    source = f"""import {MODULE}

{declarations}
namespace SharedAgeCandidateInput
open GeoLean.Wire GeoLean.Dynamics.SharedAgeInverseInputs
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

def result := replay wireLimits {bits} {min(16384, limits.arithmetic_bits)} custody original witnesses

{admission}theorem certified{premise} : ∃ checked, result = some checked ∧
    Grammar.ByteDocument original.inverse.inverse checked.result.document ∧
    Grammar.Admissible wireLimits original.inverse.inverse checked.result.document ∧
    GeoLean.Statistics.E2EObservationReplay.FromOriginal custody.observations original.inverse.protocol
      original.observationContext original.inverse.chronology original.fossils witnesses.observationPublication ∧
    GeoLean.Dynamics.SharedAgeInversePublication.Consequences checked.inputs.context custody.inverse
      checked.inputs.histories (checked.inputs.counts witnesses) checked.result.document checked.result.projection := by
  let checked := result.get accepted
  have found : result = some checked := Option.eq_some_of_isSome accepted
  exact ⟨checked, found, replay_sound found⟩

{admission_audit}#print axioms certified
end SharedAgeCandidateInput
"""
    require(len(source.encode("utf-8")) <= min(_MAX_SOURCE, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def render_candidate(inventory, expected, expected_request, *, budget, proof_request=None,
                     forward_inventory=None, expected_forward_inventory=None):
    """Measure the file inventory and generate an exact input proposition."""
    return _render_candidate(
        inventory, expected, expected_request, budget=budget, proof_request=proof_request,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
        observed_interface=False,
    )


def render_observed_candidate(inventory, expected, expected_request, *, budget, proof_request,
                              forward_inventory=None, expected_forward_inventory=None):
    """Emit the conditional proof and a separate observer of the exact compiled input."""
    require(proof_request is not None, "INVERSE_PROOF_REQUEST")
    source, measured = _render_candidate(
        inventory, expected, expected_request, budget=budget, proof_request=proof_request,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
        observed_interface=True,
    )
    observer = f"""import {OBSERVED_MODULE}

def main : IO Unit := do
  unless SharedAgeCandidateInput.result.isSome do
    throw (IO.userError "INVERSE_REPORT_REPLAY: original input was refused")
  IO.println "SharedAgeCandidateInput.result.isSome = true"
"""
    return source, observer, measured


def replay(inventory, expected, expected_request, installation, proof_source, *, budget=None, proof_request=None,
           forward_inventory=None, expected_forward_inventory=None):
    """Prove the same candidate's original report and retain its audited object."""
    budget = budget or Budget()
    source, measured = render_candidate(
        inventory, expected, expected_request, budget=budget, proof_request=proof_request,
        forward_inventory=forward_inventory, expected_forward_inventory=expected_forward_inventory,
    )
    evidence = check_owned_source(
        installation, (MODULE,), (MODULE + ".replay_sound",),
        ("SharedAgeCandidateInput.accepted", THEOREM), source, proof_source, budget,
        helpers=(Path(__file__), Path(__file__).with_name("observation_native.py"),
                 Path(__file__).with_name("registered_fem_native.py")),
        source_limit=min(_MAX_SOURCE, budget.limits.bytes),
    )
    report = {
        "format": "geolean-shared-age-original-publication-replay/1",
        "inventory_sha256": expected,
        "proof_request_sha256": expected_request,
        "input_sha256": measured,
        "theorem": THEOREM,
        **({"proof_request_roles_checked": True} if proof_request is not None else {}),
        "kernel_evidence": evidence,
    }
    if forward_inventory is not None:
        report["shared_study_originals"] = {
            "forward_inventory_sha256": expected_forward_inventory,
            "paired_inputs": {role: measured[role] for role in _SHARED_ROLES.values()},
        }
    return report
