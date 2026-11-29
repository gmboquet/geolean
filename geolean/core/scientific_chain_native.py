"""Replay the selected scientific-chain originals with a verifier-owned proof."""

import json
from pathlib import Path
import re

from . import wire_document_native
from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Proof.ScientificChainReplay"
_NAMESPACE = "ScientificChainInput"
_THEOREM = _NAMESPACE + ".originalsAndReplaySoundness"
_ROLE_THEOREMS = (
    ("coupledPhysicsFromOriginals", "CoupledPhysicsFromOriginals"),
    ("datedChronologyFromOriginals", "DatedChronologyFromOriginals"),
    ("fossilObservationsFromOriginals", "FossilObservationsFromOriginals"),
    ("historicalIdentificationFromOriginals", "HistoricalIdentificationFromOriginals"),
)
_INPUT_THEOREMS = (_THEOREM, *(_NAMESPACE + "." + theorem for theorem, _ in _ROLE_THEOREMS))
_METHODS = (
    MODULE + ".Replayed.original_identity",
    MODULE + ".Replayed.report_premises",
    "GeoLean.Proof.ScientificChainSource.CheckedForcing.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedAffinePhysics.source_meaning",
    "GeoLean.Dynamics.ScientificChainAffineSchedule.Checked.encloses",
    "GeoLean.Dynamics.AffineForcingWindow.encloseWindow_contains_actual",
    "GeoLean.Dynamics.AffineForcingWindow.checked_encloseWindow_contains_actual",
    "GeoLean.Proof.ScientificChainTargetTransport.transportJoint_sound",
    "GeoLean.Proof.ScientificChainTargetTransport.windowParameterBand_sound",
    "GeoLean.Statistics.AffineProjection.covers_normalize",
    "GeoLean.Proof.ScientificChainContinuousAge.replay_source_meaning",
    "GeoLean.Proof.ScientificChainContinuousAge.affine_density_mass_integral",
    "GeoLean.Proof.ScientificChainDiscriminators.readRoster_matches",
    "GeoLean.Proof.ScientificChainDiscriminators.condition_preserves",
    "GeoLean.Proof.ScientificChainSource.CheckedChronology.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedCalibration.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedFossil.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedFossilStudy.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedHistorical.source_meaning",
    "GeoLean.Proof.ScientificChainSource.CheckedWorlds.source_meaning",
    "GeoLean.Proof.ScientificChainMeasurements.CheckedAcquisitions.source_meaning",
)
_ROLES = ("source", "request", "physics")
_SUPPORTS = {
    "coupled-physics": "coupled_physics",
    "dated-chronology": "chronology_observations",
    "fossil-observations": "fossil_observations",
    "historical-identification": "historical_identification",
}
_SOURCE_LIMIT = 4_194_304
_INPUT_LIMIT = 1_048_576
_REPORT_PREFIX = "GEOLEAN_SCIENTIFIC_CHAIN_REPORT="
_REPORT_LINE = re.compile(r"(?m)^" + re.escape(_REPORT_PREFIX) + r"([^\r\n]+)$")
_PHYSICS_DOMAIN = b"scicert-core/0.2\x00"


def _one(rows, key, selected):
    require(type(rows) is list and all(type(row) is dict for row in rows), "SCIENTIFIC_SOURCE_SHAPE")
    chosen = [row for row in rows if row.get(key) == selected]
    require(len(chosen) == 1, "SCIENTIFIC_SOURCE_SELECTION", key)
    return chosen[0]


def _physics_preimages(physics, limits):
    model = {"format": "scicert-multirate-model/0.1", "scheme": physics["scheme"], "models": physics["models"]}
    preimages = [model]
    for stage in physics["stages"]:
        state = {key: stage[key] for key in ("start", "end", "micro_steps", "slow_state", "fast_states")}
        preimages.append({"format": "scicert-multirate-state/0.1", **state})
        preimages.append({
            "format": "scicert-multirate-stage/0.1", "model_digest": physics["model_digest"],
            "stage": {**state, "defect_bound": stage["defect_bound"], "roundoff_bound": stage["roundoff_bound"]},
        })
    return [_PHYSICS_DOMAIN + canonical(value, limits) for value in preimages]


def _preimages(document, attachments, limits):
    """Reconstruct only hash preimages. Shapes, bounds and decisions replay in Lean."""
    try:
        supports = {role: document[field] for role, field in _SUPPORTS.items()}
        physics, dated, fossil, identification = supports.values()
        original_uq = identification["historical_uq"]
        digests = {role: raw_digest(canonical(value, limits)) for role, value in supports.items()}
        maps = document["scale_maps"]
        chrono_map, forcing_map, fossil_map = (maps[name] for name in ("chronology", "forcing", "fossil"))
        control = _one(dated["dated_controls"], "control_id", chrono_map["dated_control_id"])
        observation = _one(fossil["observations"], "observation_id", fossil_map["fossil_observation_id"])
        preimages = [
            *supports.values(), original_uq,
            {"format": "scicert-chronology-remap-source/0.1", "dated_control": control,
             "remap": {key: value for key, value in chrono_map.items() if key != "source_digest"}},
            {"format": "scicert-study-sampling-source/0.1", "request": document["request"],
             "supporting_document_digests": digests},
            {"format": "scicert-structural-uncertainty-source/0.1", "worlds": identification["worlds"],
             "claim": identification["claim"], "fossil_remap": fossil_map,
             **({"discriminators": maps["discriminators"]} if "discriminators" in maps else {})},
            {"format": "scicert-forcing-remap-source/0.1", "coupled_physics_digest": digests["coupled-physics"],
             "remap": {key: value for key, value in forcing_map.items() if key != "source_digest"}},
            {"format": "scicert-fossil-remap-source/0.1", "fossil_observation": observation,
             "remap": {key: value for key, value in fossil_map.items() if key != "source_digest"}},
            {"format": "scicert-fossil-identification-source/0.1", "fossil_observation": observation,
             "remap": fossil_map},
        ]
        for role in ("inverse_state", "held_out_state"):
            reference = forcing_map[role]
            index = reference["stage_index"]
            require(type(index) is int and 0 <= index < len(physics["stages"]),
                    "SCIENTIFIC_SOURCE_SELECTION", role)
            preimages.append({"format": "scicert-forcing-observation-source/0.1", "role": role,
                              "physics_stage": physics["stages"][index], "state_reference": reference,
                              "remap": forcing_map})
        physics_preimages = _physics_preimages(physics, limits)
        acquisition_rows = [*dated["dated_controls"], *fossil["observations"]]
        if "climate_proxy" in document:
            acquisition_rows.append(document["climate_proxy"])
        for row in acquisition_rows:
            descriptor = row.get("acquisition_attachment")
            if descriptor is not None and descriptor["representation"] in (
                    "canonical-json/v1", "measurement-record-json/v1"):
                original = attachments.get(descriptor["sha256"])
                if original is not None:
                    preimages.append(decode(original, limits))
    except (AttributeError, KeyError, IndexError, TypeError) as error:
        raise VerificationError("SCIENTIFIC_SOURCE_SHAPE") from error
    return [*(canonical(value, limits) for value in preimages), *physics_preimages]


def _byte_definition(name, original):
    # Only generated numerals or safely quoted ASCII enter Lean source.
    if all(32 <= byte <= 126 or byte in (9, 10, 13) for byte in original):
        text = original.decode("ascii")
        pieces = [json.dumps(text[start:start + 2048]) + ".toUTF8.data.toList"
                  for start in range(0, len(text), 2048)]
    else:
        pieces = ["[" + ",".join(map(str, original[start:start + 256])) + "]"
                  for start in range(0, len(original), 256)]
    return f"def {name} : List UInt8 := List.flatten [\n  " + ",\n  ".join(pieces) + "\n]\n"


def render_source(source, request, physics, attachments, expected, *, budget, refusal=False):
    """Embed independently selected bytes and fixed proof terms, with no producer proof source."""
    limits = budget.limits
    originals = dict(zip(_ROLES, (source, request, physics), strict=True))
    require(type(expected) is dict and set(expected) == set(_ROLES), "SCIENTIFIC_EXPECTED_IDENTITIES")
    require(type(attachments) is dict and len(attachments) <= 512, "SCIENTIFIC_ATTACHMENT_SET")
    require(type(refusal) is bool, "SCIENTIFIC_REFUSAL_MODE")
    cap = min(_INPUT_LIMIT, limits.bytes)
    require(all(type(raw) is bytes and 0 < len(raw) <= cap for raw in originals.values()), "SCIENTIFIC_INPUT_BYTES")
    require(all(type(raw) is bytes and len(raw) <= cap for raw in attachments.values()),
            "SCIENTIFIC_ATTACHMENT_BYTES")
    measured = {kind: raw_digest(raw) for kind, raw in originals.items()}
    require(expected == measured, "SCIENTIFIC_ORIGINAL_IDENTITY")
    require(all(pin == raw_digest(raw) for pin, raw in attachments.items()), "SCIENTIFIC_ATTACHMENT_IDENTITY")
    require(sum(map(len, (*originals.values(), *attachments.values()))) <= limits.bytes, "BYTE_LIMIT")

    material = decode(source, limits)
    payloads = (*originals.values(), *attachments.values(), *_preimages(material, attachments, limits))
    labels = {source: "sourceBytes", request: "requestBytes", physics: "physicsBytes"}
    require(len(labels) == len(_ROLES), "SCIENTIFIC_ORIGINAL_ROLES")
    definitions = []
    for index, raw in enumerate(dict.fromkeys(payloads)):
        if raw not in labels:
            labels[raw] = f"b{index}"
            definitions.append(_byte_definition(labels[raw], raw))
    source_limit = min(_SOURCE_LIMIT, limits.bytes)
    parts = [
        f"import {MODULE}\nimport {wire_document_native.MODULE}\nnamespace {_NAMESPACE}\n",
        "open GeoLean.Wire GeoLean.Proof.ScientificChainReplay Lean\n",
        "open GeoLean.Proof.ControlledStudyOriginals (Pinned)\n",
        "set_option maxRecDepth 100000\nset_option maxHeartbeats 40000000\n",
        *(wire_document_native.render_document(role, raw, limits=limits, source_limit=source_limit,
                                               piece_length=512)
          for role, raw in originals.items()),
        *definitions,
        "def hashTable : List (List UInt8 × String) := [\n",
        ",\n".join(f"  ({label}, {json.dumps(raw_digest(raw))})" for raw, label in labels.items()),
        "\n]\ndef hashBytes (input : List UInt8) : String :=\n"
        "  ((hashTable.find? fun pair => pair.1 == input).map Prod.snd).getD \"\"\n",
        "def attachments : GeoLean.Proof.ScientificChainMeasurements.Originals := [",
        ", ".join(f"({json.dumps(pin)}, {labels[raw]})" for pin, raw in sorted(attachments.items())),
        "]\n",
        f"def wireLimits : Limits := ⟨{cap}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩\n",
        f"def replayed := replay hashBytes {json.dumps(measured['request'])} {labels[source]} {labels[request]} "
        f"{labels[physics]} attachments wireLimits {limits.input_integer_bits}\n",
    ]
    parts.append(f"""
def projection := replayed.map Replayed.report
theorem originalsAndReplaySoundness :
    Grammar.ByteDocument sourceBytes sourceValue ∧
    Grammar.ByteDocument requestBytes requestValue ∧
    Grammar.ByteDocument physicsBytes physicsValue ∧
    (∀ result, replayed = some result → projection = some result.report ∧
      Pinned hashBytes sourceBytes result.checked.declared.source ∧
      Pinned hashBytes requestBytes {json.dumps(measured['request'])} ∧
      Pinned hashBytes physicsBytes result.assessment.dependencies.measured.physics) := by
  refine ⟨sourceValid, requestValid, physicsValid, ?_⟩
  intro result exactResult
  exact ⟨by simp only [projection, exactResult, Option.map_some], result.original_identity⟩
#print axioms originalsAndReplaySoundness
""")
    for theorem, predicate in _ROLE_THEOREMS:
        parts.append(f"""
theorem {theorem} :
    ∀ result, replayed = some result → projection = some result.report ∧ result.{predicate} := by
  intro result exactResult
  exact ⟨by simp only [projection, exactResult, Option.map_some], result.{theorem}⟩
#print axioms {theorem}
""")
    parts.append(f'#eval IO.println ("{_REPORT_PREFIX}" ++ (projection.getD Json.null).compress)\nend {_NAMESPACE}\n')
    generated = "".join(parts)
    require(len(generated.encode("utf-8")) <= min(_SOURCE_LIMIT, limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return generated, measured


def replay(source, request, physics, attachments, expected, installation, proof_source, *, budget=None, refusal=False):
    """Run the owned proof and return its measured origins, audited object and projection."""
    budget = budget or Budget()
    generated, measured = render_source(source, request, physics, attachments, expected, budget=budget, refusal=refusal)
    evidence = check_owned_source(
        installation, [MODULE, wire_document_native.MODULE], _METHODS, _INPUT_THEOREMS,
        generated, proof_source, budget, helpers=(Path(__file__), Path(wire_document_native.__file__)),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    printed = _REPORT_LINE.findall(evidence["input_diagnostics"])
    require(len(printed) == 1, "SCIENTIFIC_KERNEL_REPORT")
    report = decode(printed[0].encode("utf-8"), budget.limits)
    require(report is None if refusal else type(report) is dict,
            "SCIENTIFIC_EXPECTED_REFUSAL" if refusal else "SCIENTIFIC_REPLAY_REFUSED")
    return {
        "format": "geolean-original-scientific-chain-replay/1",
        "inputs": measured, "attachments": {pin: len(raw) for pin, raw in sorted(attachments.items())},
        "theorem": _THEOREM, "refused": refusal, "report": report,
        "proof_scope": "original-document-grammar-and-conditional-report-soundness",
        "report_sha256": None if refusal else raw_digest(canonical(report, budget.limits)),
        "kernel_evidence": evidence,
    }
