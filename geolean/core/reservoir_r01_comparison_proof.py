"""Stage the measured Reservoir R01 scoring originals for Lean replay."""

from .codec import canonical
from .errors import require
from .reservoir_r01_request import PREPARATION, _fields, _LIMITS, _pin, _pinned


METHOD = "GeoLean.ReservoirFormation.R01.MaturityComparison"
NAMESPACE = "GeoLean.SciCertReservoirR01Comparison"
PROOF = "ReservoirR01ComparisonProof.lean"
AUDIT = tuple(METHOD + "." + name for name in ("pointwise_bounds", "retained_error_sound", "score_within", "score_outside"))
_ROLES = ("registration", "forecast", "assay", "review")
_VERDICTS = {"WITHIN_TOLERANCE": "within", "OUTSIDE_TOLERANCE": "outside", "UNRESOLVED": "unresolved"}
_CODE = "RESERVOIR_R01_COMPARISON_PROOF"


def _render(selection, originals, verdict):
    documents = "\n  ".join(f'{name} := original "{pin}" (include_str "{name}.json")'
                           for name, pin in originals.items())
    pins = ", ".join(f'"{pin}"' for pin in originals.values())
    fields = "\n  ".join(f'{field} := "{pin}"' for field, pin in selection.items())
    audits = "\n".join(f"#print axioms {name}" for name in (*AUDIT, "exact_original_comparison"))
    return f'''import {METHOD}

namespace {NAMESPACE}
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private def original (digest contents : String) : Original := ⟨digest, contents.toUTF8.data.toList⟩

private def originals : Originals where
  {documents}

private def selected : Selected where
  pins := [{pins}]
  {fields}

private def wireLimits : GeoLean.Wire.Limits := ⟨{_LIMITS.bytes}, {_LIMITS.depth}, {_LIMITS.nodes}, {_LIMITS.string_chars}⟩

theorem exact_original_comparison :
    (replay selected originals wireLimits).map Projection.decision = some Verdict.{verdict} := by
  decide +kernel

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def stage(preparation, measured_originals, review_raw):
    """Keep the four bytes read by the proof and the host binding that selected them."""
    require(type(preparation) is dict and preparation.get("format") == PREPARATION
            and preparation.get("status") == "OPEN_ACTUAL_WITNESS_AND_PROOF_REQUIRED", _CODE)
    roles = _fields(preparation.get("original_roles"), ("registration", "forecast", "assay", "proof_request", "thermal_request"), _CODE)
    candidate = _fields(preparation.get("candidate"), ("source_digest", "build_digest", "registry_digest"), _CODE)
    selected = {"proofRequest": preparation.get("proof_request_sha256"), "thermalRequest": roles["thermal_request"],
                "selection": preparation.get("selection_sha256"), "trust": preparation.get("trust_snapshot_sha256"),
                "sourceDigest": candidate["source_digest"], "buildDigest": candidate["build_digest"],
                "registryDigest": candidate["registry_digest"], "resultDigest": preparation.get("result_sha256")}
    pins = {name: preparation.get("review_sha256") if name == "review" else roles[name] for name in _ROLES}
    verdict = preparation.get("projection_decision")
    all_pins = (*selected.values(), *pins.values())
    require(all(map(_pin, all_pins)) and len(set(all_pins)) == len(all_pins)
            and selected["proofRequest"] == roles["proof_request"]
            and type(verdict) is str and verdict in _VERDICTS, _CODE)
    materials = {name + ".json": _pinned(review_raw if name == "review" else measured_originals.get(pin), pin, _CODE)
                 for name, pin in pins.items()}
    return {**materials, "preparation.json": canonical(preparation, _LIMITS),
            PROOF: _render(selected, pins, _VERDICTS[verdict])}
