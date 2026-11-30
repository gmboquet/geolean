"""Stage the selected R01 execution report and original chronology for Lean."""

from .codec import canonical, decode
from .errors import require
from .reservoir_r01_request import PREPARATION, _fields, _LIMITS, _pin, _pinned


METHOD = "GeoLean.ReservoirFormation.R01.MaturityDose"
NAMESPACE = "GeoLean.SciCertReservoirR01Dose"
PROOF = "ReservoirR01DoseProof.lean"
AUDIT = tuple(METHOD + "." + name for name in (
    "elapsed_at", "nonnegative_elapsed_on_support", "add_stage_sound", "accumulate_sound",
))
_CODE = "RESERVOIR_R01_DOSE_PROOF"


def _render(inputs, dating):
    def original(value):
        path, pin = value
        return f'original "{pin}" (include_str "{path}")'

    objects = "\n  ".join(f"{key} := {original(value)}" for key, value in inputs.items())
    attachments = ",\n    ".join(map(original, dating))
    pins = ", ".join(f'"{pin}"' for _, pin in (*inputs.values(), *dating))
    audits = "\n".join(f"#print axioms {name}" for name in (*AUDIT, "exact_original_dose"))
    return f'''import {METHOD}

namespace {NAMESPACE}
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private def original (digest contents : String) : GeoLean.ReservoirFormation.R01.MaturityComparison.Original :=
  ⟨digest, contents.toUTF8.data.toList⟩

private def originals : Inputs where
  {objects}
  dating := [{attachments}]

private def selected : Selected := ⟨[{pins}]⟩
private def wireLimits : GeoLean.Wire.Limits := ⟨{_LIMITS.bytes}, {_LIMITS.depth}, {_LIMITS.nodes}, {_LIMITS.string_chars}⟩

theorem exact_original_dose : (replay selected originals wireLimits).isSome = true := by
  decide +kernel

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def stage_dose(preparation, measured, report_raw, report_sha256, *, unavailable=frozenset()):
    """Add a dose proof to the comparison bundle, sharing registration and forecast bytes."""
    require(type(preparation) is dict and preparation.get("format") == PREPARATION
            and preparation.get("status") == "OPEN_ACTUAL_WITNESS_AND_PROOF_REQUIRED", _CODE)
    roles = _fields(preparation.get("original_roles"), ("proof_request", "registration", "thermal_request", "forecast", "assay"), _CODE)
    opened = preparation["opened_original_sha256s"]
    require(_pin(report_sha256) and report_sha256 not in {*opened, *preparation["unopened_protected_sha256s"], *unavailable,
            preparation["review_sha256"], preparation["result_sha256"], preparation["selection_sha256"]}, _CODE)

    def load(pin):
        require(_pin(pin) and pin in opened and pin not in unavailable, _CODE)
        return _pinned(measured.get(pin), pin, _CODE)

    thermal = decode(load(roles["thermal_request"]), _LIMITS)
    dated_pin, model_pin = (preparation[key] for key in ("original_dated_request_sha256", "thermal_model_sha256"))
    require((thermal.get("chronology"), thermal.get("model")) == (dated_pin, model_pin), _CODE)
    dated = _fields(decode(load(dated_pin), _LIMITS), ("format", "request_id", "model", "calibration", "controls", "events", "contrasts"), _CODE)
    controls = dated["controls"]
    require(type(controls) is list and 0 < len(controls) <= 64, _CODE)
    pins = [dated["model"], dated["calibration"], *(_fields(row, ("id", "source", "role"), _CODE)["source"] for row in controls)]
    inputs = {"registration": ("registration.json", roles["registration"]), "forecast": ("forecast.json", roles["forecast"]),
              "thermalRequest": ("thermal-request.json", roles["thermal_request"]), "thermalModel": ("thermal-model.json", model_pin),
              "datedRequest": ("dated-request.json", dated_pin), "provenanceReport": ("thermal-report.json", report_sha256)}
    expected = [pin for _, pin in inputs.values()] + pins
    require(all(map(_pin, expected)) and len(set(expected)) == len(expected), _CODE)
    dating = [(f"dating-{index}.json", pin) for index, pin in enumerate(pins)]
    raw = {path: load(pin) for key, (path, pin) in inputs.items() if key != "provenanceReport"}
    raw["thermal-report.json"] = _pinned(report_raw, report_sha256, _CODE)
    raw.update({path: load(pin) for path, pin in dating})
    binding = {"format": "geolean-reservoir-r01-dose-proof-preparation/1", "status": "OPEN_ACTUAL_WITNESS_AND_RATE_PROOF_REQUIRED",
               "selection_sha256": preparation["selection_sha256"], "proof_request_sha256": preparation["proof_request_sha256"],
               "candidate": preparation["candidate"], "originals": {path: pin for path, pin in (*inputs.values(), *dating)}}
    return {**raw, "dose-preparation.json": canonical(binding, _LIMITS), PROOF: _render(inputs, dating)}
