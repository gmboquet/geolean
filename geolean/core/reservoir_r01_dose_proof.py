"""Stage the selected R01 execution report and original chronology for Lean."""

import json

from .codec import canonical, decode
from .errors import require
from .reservoir_r01_request import PREPARATION, _fields, _LIMITS, _pin, _pinned


METHOD = "GeoLean.ReservoirFormation.R01.MaturityDose"
NAMESPACE = "GeoLean.SciCertReservoirR01Dose"
PROOF = "ReservoirR01DoseProof.lean"
RATE_PROOF = "ReservoirR01RateProof.lean"
RATE_NAMESPACE = "GeoLean.SciCertReservoirR01Rates"
CONVERSION_PROOF = "ReservoirR01ConversionProof.lean"
CONVERSION_DOCUMENTS = "ReservoirR01ConversionDocuments.lean"
CONVERSION_NAMESPACE = "GeoLean.SciCertReservoirR01Conversion"
AUDIT = tuple(METHOD + "." + name for name in (
    "elapsed_at", "nonnegative_elapsed_on_support", "add_stage_sound", "accumulate_sound",
    "matches_original_eq", "replay_from_decoded",
))
_RATE_METHOD = "GeoLean.ReservoirFormation.R01.ThermalRateOutward"
RATE_AUDIT = (
    _RATE_METHOD + ".survival_sound", _RATE_METHOD + ".rate_band_sound", _RATE_METHOD + ".checked_rate_sound",
    METHOD + ".original_rate_roster_sound", METHOD + ".replay_rates_from_decoded", METHOD + ".replay_rate_evidence",
)
_CONVERSION_METHOD = "GeoLean.ReservoirFormation.R01.ThermalConversion"
CONVERSION_AUDIT = (*(_CONVERSION_METHOD + "." + name for name in (
    "converted_fraction_sound", "observed_index_sound", "projection_sound",
)), METHOD + ".replay_conversion_from_decoded")
_CODE = "RESERVOIR_R01_DOSE_PROOF"


def _literal(value):
    if value is None:
        return ".null"
    if type(value) is bool:
        return "(.bool true)" if value else "(.bool false)"
    if type(value) is int:
        return f"(.integer ({value}))"
    if type(value) is str:
        return f"(.string {json.dumps(value)})"
    if type(value) is list:
        return f"(.array [{', '.join(map(_literal, value))}])"
    fields = ", ".join(f"({json.dumps(key)}, {_literal(item)})" for key, item in value.items())
    return f"(.object [{fields}])"


def _render(inputs, dating, raw, *, proof="dose"):
    selections = tuple(inputs.values()) + tuple(dating)
    sources = "\n".join(f'private def source_{index} := original "{pin}" (include_str "{path}")'
                        for index, (path, pin) in enumerate(selections))
    objects = "\n  ".join(f"{key} := source_{index}" for index, key in enumerate(inputs))
    dating_indexes = range(len(inputs), len(selections))
    attachments = ", ".join(f"source_{index}" for index in dating_indexes)
    pins = ", ".join(f'"{pin}"' for _, pin in selections)
    values = "\n\n".join(f"private def expected_{index} : GeoLean.Wire.Value := {_literal(decode(raw[path], _LIMITS))}"
                         for index, (path, _) in enumerate(selections))
    expected = "\n  ".join(f"{key} := expected_{index}" for index, key in enumerate(inputs))
    dated_values = ", ".join(f"(source_{index}.digest, expected_{index})" for index in dating_indexes)
    checks = "\n\n".join(f'''private theorem checked_{index} :
    matchesOriginal wireLimits source_{index} expected_{index} = true := by
  decide +kernel

private theorem decoded_{index} : readOriginal wireLimits source_{index} = some expected_{index} :=
  matches_original_eq checked_{index}''' for index in range(len(selections)))
    dates = "(show readDating wireLimits [] = some [] from rfl)"
    for index in reversed(dating_indexes):
        dates = f"(read_dating_cons decoded_{index} {dates})"
    assembled = " ".join(f"decoded_{index}" for index in range(len(inputs)))

    visibility = "private "
    recurrence = '''private theorem exactRecurrence : replayDecoded originals expected = some () := by
  decide +kernel

'''
    if proof == "rates":
        namespace = RATE_NAMESPACE
        declarations = (*RATE_AUDIT, "exact_original_rates")
        claim = '''private theorem exactRates : checkRateEnclosures expected = some () := by
  decide +kernel

theorem exact_original_rates : replayWithRates selected originals wireLimits = some () :=
  replay_rates_from_decoded exactPins exactDocuments exactRecurrence exactRates'''
    elif proof == "conversion-documents":
        namespace = CONVERSION_NAMESPACE
        visibility = recurrence = claim = ""
        declarations = (METHOD + ".matches_original_eq", "exactDocuments", "exactPins")
    else:
        namespace = NAMESPACE
        declarations = (*AUDIT, "exact_original_dose")
        claim = '''theorem exact_original_dose : replay selected originals wireLimits = some () :=
  replay_from_decoded exactPins exactDocuments exactRecurrence'''
    audits = "\n".join(f"#print axioms {name}" for name in declarations)
    return f'''import {METHOD}

namespace {namespace}
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private def original (digest contents : String) : GeoLean.ReservoirFormation.R01.MaturityComparison.Original :=
  ⟨digest, contents.toUTF8.data.toList⟩

{sources}

{visibility}def originals : Inputs where
  {objects}
  dating := [{attachments}]

{visibility}def selected : Selected := ⟨[{pins}]⟩
{visibility}def wireLimits : GeoLean.Wire.Limits := ⟨{_LIMITS.bytes}, {_LIMITS.depth}, {_LIMITS.nodes}, {_LIMITS.string_chars}⟩

-- Kernel checks of the original documents and the resulting recurrence.
{values}

{visibility}def expected : Documents where
  {expected}
  dating := [{dated_values}]

{checks}

private theorem decodedDating : readDating wireLimits originals.dating = some expected.dating :=
  {dates}

{visibility}theorem exactDocuments : readDocuments wireLimits originals = some expected :=
  read_documents_assembled {assembled} decodedDating

{visibility}theorem exactPins : checkPins selected originals = true := by
  decide +kernel

{recurrence}{claim}

{audits}
end {namespace}
'''.encode("utf-8")


def _render_conversion():
    audits = "\n".join(f"#print axioms {name}" for name in (*CONVERSION_AUDIT, "exact_original_conversion"))
    documents = CONVERSION_DOCUMENTS.removesuffix(".lean")
    return f'''import {documents}

namespace {CONVERSION_NAMESPACE}
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

private theorem exactRecurrence : replayConversionDecoded originals expected = some () := by
  decide +kernel

theorem exact_original_conversion : replayWithConversion selected originals wireLimits = some () :=
  replay_conversion_from_decoded exactPins exactDocuments exactRecurrence

{audits}
end {CONVERSION_NAMESPACE}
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
    return {**raw, "dose-preparation.json": canonical(binding, _LIMITS), PROOF: _render(inputs, dating, raw),
            RATE_PROOF: _render(inputs, dating, raw, proof="rates"), CONVERSION_PROOF: _render_conversion(),
            CONVERSION_DOCUMENTS: _render(inputs, dating, raw, proof="conversion-documents")}
