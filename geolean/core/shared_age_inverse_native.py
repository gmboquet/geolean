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
INVENTORY_FORMAT = "scicert-e2e-shared-age-original-inputs/1"
_INVERSE_DOCUMENTS = (
    "protocol", "alignment", "numerical", "fem_request", "registration",
    "affine_source", "base_trajectory", "base_publication", "chronology",
    "readouts", "inverse_report",
)
_OBSERVATION_DOCUMENTS = ("observation_context", "fossils")
DOCUMENTS = (*_INVERSE_DOCUMENTS, *_OBSERVATION_DOCUMENTS, "observation_publication", "identification")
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


def _inventory(path, expected, expected_request, budget):
    limits = budget.limits
    raw = _read(path, min(256 * 1024, limits.bytes))
    require(raw_digest(raw) == _sha256(expected), "INVERSE_INVENTORY_DIGEST")
    manifest = _object(decode(raw, limits), (
        "format", "proof_request_sha256", "files", "histories", "exact_discrete_output",
    ))
    require(manifest["format"] == INVENTORY_FORMAT, "INVERSE_INVENTORY_VERSION")
    require(manifest["proof_request_sha256"] == _sha256(expected_request), "INVERSE_PROOF_REQUEST")
    root = path.parent.resolve()
    available = min(_MAX_SOURCE, limits.bytes) - len(raw)
    read_files = {}
    measured = {}

    def artifact(entry, role):
        nonlocal available
        record = _object(entry, ("path", "sha256"))
        original = record["path"]
        require(type(original) is str and len(original) <= 512 and all(
            re.fullmatch(r"[A-Za-z0-9_.-]+", part) and part not in (".", "..")
            for part in original.split("/")
        ), "INVERSE_INPUT_PATH", role)
        name = PurePosixPath(original)
        if name not in read_files:
            resolved = (root / name).resolve()
            require(resolved.is_relative_to(root), "INVERSE_INPUT_PATH", role)
            contents = _read(resolved, available)
            read_files[name] = contents, raw_digest(contents)
            available -= len(contents)
        contents, pin = read_files[name]
        require(pin == _sha256(record["sha256"]), "INVERSE_ARTIFACT_DIGEST", role)
        measured[role] = pin
        budget.tick()
        return contents

    files = _object(manifest["files"], DOCUMENTS)
    documents = {role: artifact(files[role], role) for role in DOCUMENTS}
    histories = manifest["histories"]
    require(type(histories) is list and len(histories) == 2, "INVERSE_HISTORY_ROSTER")
    originals = []
    for index, row in enumerate(histories):
        row = _object(row, ("history_id", "trajectory", "cells"))
        cells = row["cells"]
        require(type(cells) is list and 0 < len(cells) <= 8, "INVERSE_CELL_ROSTER")
        prefix = f"history[{index}]"
        originals.append((
            row["history_id"], artifact(row["trajectory"], prefix),
            [artifact(cell, f"{prefix}.cell[{ordinal}]") for ordinal, cell in enumerate(cells)],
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


def render_candidate(inventory, expected, expected_request, *, budget):
    """Measure the file inventory and generate an exact input proposition."""
    limits = budget.limits
    doc, originals, output, measured = _inventory(Path(inventory), expected, expected_request, budget)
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
        require(type(report) is dict and report.get("format") == "scicert-e2e-shared-age-inverse-uq/1",
                "INVERSE_REPORT_VERSION")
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

    parts = [f"""import {MODULE}

namespace SharedAgeCandidateInput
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
def result := replay wireLimits {bits} {min(16384, limits.arithmetic_bits)} custody original witnesses

theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have denied : ¬ (result.isSome = true) := by decide +kernel
    fail "INVERSE_REPORT_REPLAY: kernel verified the negation"

theorem certified : ∃ checked, result = some checked ∧
    Grammar.ByteDocument original.inverse.inverse checked.result.document ∧
    Grammar.Admissible wireLimits original.inverse.inverse checked.result.document ∧
    GeoLean.Statistics.E2EObservationReplay.FromOriginal custody.observations original.inverse.protocol
      original.observationContext original.inverse.chronology original.fossils witnesses.observationPublication ∧
    GeoLean.Dynamics.SharedAgeInversePublication.Consequences checked.inputs.context custody.inverse
      checked.inputs.histories (checked.inputs.counts witnesses) checked.result.document checked.result.projection := by
  let checked := result.get accepted
  have found : result = some checked := Option.eq_some_of_isSome accepted
  exact ⟨checked, found, replay_sound found⟩

#print axioms accepted
#print axioms certified
end SharedAgeCandidateInput
""")
    source = "".join(parts)
    require(len(source) <= min(_MAX_SOURCE, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def replay(inventory, expected, expected_request, installation, proof_source, *, budget=None):
    """Prove the same candidate's original report and retain its audited object."""
    budget = budget or Budget()
    source, measured = render_candidate(inventory, expected, expected_request, budget=budget)
    evidence = check_owned_source(
        installation, (MODULE,), (MODULE + ".replay_sound",),
        ("SharedAgeCandidateInput.accepted", THEOREM), source, proof_source, budget,
        helpers=(Path(__file__), Path(__file__).with_name("observation_native.py"),
                 Path(__file__).with_name("registered_fem_native.py")),
        source_limit=min(_MAX_SOURCE, budget.limits.bytes),
    )
    return {
        "format": "geolean-shared-age-original-publication-replay/1",
        "inventory_sha256": expected,
        "proof_request_sha256": expected_request,
        "input_sha256": measured,
        "theorem": THEOREM,
        "kernel_evidence": evidence,
    }
