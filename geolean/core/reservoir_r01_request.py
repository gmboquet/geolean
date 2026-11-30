"""Check the original identities and finite comparison of a SciCert R01 review."""

from fractions import Fraction
from pathlib import PurePosixPath
import re

from .budget import Limits
from .codec import canonical, decode, raw_digest
from .errors import require


INTERFACE = "PILOT-RESERVOIR_FORMATION-R01"
REQUEST = "PROOF-REQUEST-" + INTERFACE
WITNESS = INTERFACE + "-WITNESS"
BIND = "GL-" + INTERFACE + "-BIND-REQUEST"
HANDOFF = "GL-" + INTERFACE + "-HANDOFF"
INTAKE = "GEOLEAN-IN-" + INTERFACE
UPSTREAM = ("GL-W38-PIL01", "GL-W48-PIL01", "GL-W51-PIL01")
CASE = "RESERVOIR_FORMATION"
REGIME = "source_quality_and_thermal_maturation"
SELECTION = "scicert-reservoir-formation-regime-selection/1"
REVIEW = "scicert-reservoir-formation-regime-review/1"
PREPARATION = "geolean-reservoir-r01-request-preparation/1"
WIRE = {
    "registration": "scicert-reservoir-r01-maturity-registration/2",
    "forecast": "scicert-reservoir-r01-fit-only-maturity-forecast/1",
    "measurement": "scicert-reservoir-r01-maturity-field-measurement/1",
    "result": "scicert-reservoir-r01-maturity-comparison/1",
}
WITNESS_ROLES = {
    "adoption": ("signed_charter", "frozen_independent_partition", "original_maturity_registration", "physical_support_map"),
    "model": ("original_thermal_request", "original_thermal_model", "original_fit_measurements", "original_dated_request",
              "original_chronology_model", "original_chronology_calibration", "original_dated_controls", "fit_exposure_roster"),
    "production": ("producer_source", "environment", "measured_workload", "observer_attestation", "issued_forecast_original",
                   "forecast_issue_custody", "conditional_maturity_comparison"),
    "reference": ("original_released_maturity_acquisition", "laboratory_calibration_and_error", "release_custody",
                  "original_information_matched_reference", "native_witness"),
}
SOURCE = "examples/pilots/reservoir_formation/delivery/maturity_r01.py"
_ROLES = ("proof_request", "registration", "thermal_request", "forecast", "assay")
_SUPPORT = ("formation", "checkpoint", "target")
_EXPOSURE = ("well_id", "lab_id", "source_family")
_CODE = "RESERVOIR_R01_REQUEST"
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)/[1-9][0-9]*")
_LIMITS = Limits(bytes=16 * 1024 * 1024, depth=32, nodes=250_000)
_SELECTION_MAX = 256 * 1024
_TOTAL_MAX = 32 * 1024 * 1024
_READINESS = (WITNESS, *(role + "-HANDOFF" for role in UPSTREAM))


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _fields(value, keys, code):
    require(type(value) is dict and set(value) == set(keys), code)
    return value


def _pinned(raw, pin, code, limit=_LIMITS.bytes):
    require(_pin(pin) and type(raw) is bytes and 0 < len(raw) <= limit and raw_digest(raw) == pin, code)
    return raw


def _record(raw, version, keys, code):
    value = _fields(decode(raw, _LIMITS), ("format", *keys), code)
    require(value["format"] == version, code)
    return value


def _roster(value, code):
    require(type(value) is list and len(value) <= 128 and all(map(_pin, value)) and len(set(value)) == len(value), code)
    return set(value)


def _label(value):
    return type(value) is str and 0 < len(value) <= 128 and value == value.strip()


def _qtext(value):
    require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <= 14_000, "ARITHMETIC_LIMIT")
    return f"{value.numerator}/{value.denominator}"


def _q(value, code):
    require(type(value) is str and len(value) <= 4096 and _RATIONAL.fullmatch(value), code)
    number = Fraction(value)
    require(value == _qtext(number), code)
    return number


def _band(value, code, *, unit_interval=False):
    require(type(value) is list and len(value) == 2, code)
    lower, upper = (_q(item, code) for item in value)
    require(0 <= lower <= upper and (not unit_interval or upper <= 1), code)
    return lower, upper


def _selection(raw, candidate, trust, anchors, unavailable):
    code = _CODE + "_SELECTION"
    value = _record(raw, SELECTION, ("candidate", "regime_cell", "checker_source_sha256", "roles", "fit_originals",
                                    "withheld", "originals"), code)
    require(value["candidate"] == candidate and value["regime_cell"] == REGIME, code)
    roles = _fields(value["roles"], _ROLES, code)
    require(all(map(_pin, roles.values())) and len(set(roles.values())) == len(roles), code)
    fit, protected = (_roster(value[key], code) for key in ("fit_originals", "withheld"))
    required = set(roles.values()) | fit | protected
    require(fit and fit.isdisjoint(protected | set(roles.values())) and protected & set(roles.values()) == {roles["assay"]}
            and len(required) <= 128 and _pin(value["checker_source_sha256"])
            and required.isdisjoint({trust, *candidate.values(), *anchors, value["checker_source_sha256"], *unavailable}), code)
    refs = _fields(value["originals"], required, code)
    paths = set()
    for pin, ref in refs.items():
        ref = _fields(ref, ("path", "sha256"), code)
        name = ref["path"]
        require(type(name) is str and 0 < len(name) <= 1024 and "\\" not in name, code)
        path = PurePosixPath(name)
        require(path.parts and not path.is_absolute() and ".." not in path.parts and str(path) == name
                and name not in paths and ref["sha256"] == pin, code)
        paths.add(name)
    return value, roles, fit, protected


def _request(raw, checker, checker_pin, candidate):
    code = _CODE + "_PROOF"
    request = decode(raw, _LIMITS)
    require(type(request) is dict and tuple(request.get(key) for key in (
        "format", "task_id", "interface", "case", "regime_cell", "requested_handoff", "scicert_intake_task", "wire_formats",
    )) == ("scicert-formal-proof-request/1", REQUEST, INTERFACE, CASE, REGIME, HANDOFF, INTAKE, WIRE), code)
    scope = request.get("scope")
    require(type(scope) is dict and "adopted_model_sha256" in scope and "signed_charter_sha256" in scope
            and "installed_candidate" in scope and scope["installed_candidate"] in (None, candidate), code)
    publication = request.get("publication")
    require(type(publication) is dict and publication.get("task") == WITNESS
            and publication.get("required_roles") == {key: list(roles) for key, roles in WITNESS_ROLES.items()}, code)
    upstream = request.get("upstream_receipts")
    require(type(upstream) is list and all(type(row) is dict and set(row) == {"producer", "role"}
            and type(row["role"]) is str and row["role"] for row in upstream)
            and tuple(row["producer"] for row in upstream) == UPSTREAM, code)
    builder = request.get("source_builder")
    source_module = SOURCE.removesuffix(".py").replace("/", ".")
    require(type(builder) is dict and builder.get("declarations") == [
        source_module + ".prepare_maturity_forecast", source_module + ".compare_maturity_reference",
    ], code)
    source = _fields(builder.get("source"), ("revision", "path", "bytes", "sha256"), code)
    require(source["path"] == SOURCE and source["sha256"] == checker_pin and type(source["bytes"]) is int
            and source["bytes"] == len(_pinned(checker, checker_pin, code, _SELECTION_MAX)), code)
    return scope


def _controls(rows, keys, partition, code):
    require(type(rows) is list and 0 < len(rows) <= 64, code)
    result = [_fields(row, keys, code) for row in rows]
    require(all(row[partition] in ("fit", "tuned") and _pin(row["source"]) for row in result), code)
    return result


def _history_ids(model, code):
    rows = model.get("histories")
    require(type(rows) is list and 0 < len(rows) <= 16 and all(type(row) is dict and _label(row.get("id")) for row in rows), code)
    ids = {row["id"] for row in rows}
    require(len(ids) == len(rows), code)
    return ids


def _fit_model(plan, thermal, fit, read, scope):
    code = _CODE + "_FIT"
    target = _fields(plan["target"], ("sample_id", *_EXPOSURE, "depth_datum", "depth_m", "method", "observable", "unit"), code)
    require(all(_label(target[key]) for key in ("sample_id", *_EXPOSURE, "depth_datum", "method", "observable"))
            and {"transformed-fraction": "1", "vitrinite-reflectance-percent": "%"}.get(target["observable"]) == target["unit"]
            and type(target["unit"]) is str, code)
    _band(target["depth_m"], code)
    timeline = thermal["checkpoints_oldest_first"]
    require(type(timeline) is list and 2 <= len(timeline) <= 25 and all(map(_label, timeline))
            and len(set(timeline)) == len(timeline) and plan["checkpoint"] in timeline[1:]
            and thermal["formation"] == plan["formation"], code)

    def original(pin):
        require(_pin(pin) and pin in fit, code + "_CLOSURE")
        return read(pin)

    dated_pin, model_pin = thermal["chronology"], thermal["model"]
    dated = _record(original(dated_pin), "scicert-joint-chronology-request/1",
                    ("request_id", "model", "calibration", "controls", "events", "contrasts"), code)
    model = _record(original(model_pin), "scicert-source-rock-thermal-histories/1",
                    ("law", "formation", "initial_unconverted_fraction", "observable", "observation_method",
                     "initial_organic_potential_kg_per_tonne", "histories"), code)
    require((model["law"], model["formation"], model["initial_unconverted_fraction"], model["observable"],
             model["observation_method"]) == ("first-order-Arrhenius/equilibrium-geothermal-gradient/1", plan["formation"],
                                              "1/1", target["observable"], target["method"])
            and scope["adopted_model_sha256"] in (None, model_pin), code + "_MODEL")
    controls = _controls(dated["controls"], ("id", "source", "role"), "role", code)
    samples = _controls(thermal["observations"], ("sample", "source", "family", "partition"), "partition", code)
    records = [row["source"] for row in (*controls, *samples)]
    roots = [dated_pin, model_pin, dated["model"], dated["calibration"], *records]
    require(all(map(_pin, roots)) and len(set(roots)) == len(roots) and set(roots) == fit, code + "_CLOSURE")
    exposures = _fields(plan["fit_exposure"], records, code + "_EXPOSURE")
    for pin, row in exposures.items():
        exposure = _fields(row, _EXPOSURE, code)
        require(_label(exposure["source_family"]) and all(row[key] != target[key] for key in _EXPOSURE)
                and all(row[key] is None or _label(row[key]) for key in _EXPOSURE[:2]), code + "_EXPOSURE")
    chrono_model, calibration = (decode(original(dated[key]), _LIMITS) for key in ("model", "calibration"))
    require(type(chrono_model) is dict and chrono_model.get("format") == "scicert-joint-age-depth-histories/1"
            and type(calibration) is dict and calibration.get("format") == "scicert-shared-calibration-curve/1", code)
    require(type(dated["events"]) is list and all(type(row) is dict and _label(row.get("id")) for row in dated["events"])
            and set(timeline) <= {row["id"] for row in dated["events"]}, code)
    for row in controls:
        control = decode(original(row["source"]), _LIMITS)
        require(type(control) is dict and control.get("format") == "scicert-joint-dated-control/1"
                and type(control.get("location")) is dict and control["location"].get("id") == row["id"]
                and control["location"].get("family") == exposures[row["source"]]["source_family"], code + "_CONTROL")
    for row in samples:
        sample = decode(original(row["source"]), _LIMITS)
        exposure = exposures[row["source"]]
        require(type(sample) is dict and sample.get("format") == "scicert-source-rock-maturity-acquisition/1"
                and (sample.get("sample"), sample.get("family"), sample.get("formation"), sample.get("observable"),
                     sample.get("method")) == (row["sample"], row["family"], plan["formation"], target["observable"], target["method"])
                and sample.get("after_event") in timeline[1:] and row["family"] == exposure["source_family"]
                and all(_label(exposure[key]) for key in _EXPOSURE[:2]), code + "_SAMPLE")
    return model_pin, dated_pin, _history_ids(chrono_model, code), _history_ids(model, code)


def _score(predictions, observed, ceiling, unit_interval, code):
    control = []
    for band in predictions:
        lower, upper = _band(band, code, unit_interval=unit_interval)
        left, right = lower - observed[1], upper - observed[0]
        control.append((max(0, left, -right), max(abs(left), abs(right))))
    if not control:
        return {"absolute_error": None, "decision": "UNRESOLVED"}
    closest = min(lower for lower, _ in control)
    farthest = max(upper for _, upper in control)
    verdict = "UNRESOLVED"
    if farthest <= ceiling:
        verdict = "WITHIN_TOLERANCE"
    elif closest > ceiling:
        verdict = "OUTSIDE_TOLERANCE"
    return {"absolute_error": [_qtext(closest), _qtext(farthest)], "decision": verdict}


def _forecast_scope(plan, roles, forecast, dated_ids, thermal_ids):
    code = _CODE + "_FORECAST_SUPPORT"
    require(all(forecast[key] == plan[key] for key in _SUPPORT)
            and forecast["registration_sha256"] == roles["registration"]
            and forecast["thermal_request_sha256"] == roles["thermal_request"]
            and type(forecast["issued_at_s"]) is int and forecast["issued_at_s"] == plan["issued_at_s"], code)
    for models in _fields(forecast["scenarios"], dated_ids, code).values():
        _fields(models, thermal_ids, code)


def _comparison(plan, roles, forecast, assay):
    code = _CODE + "_PROJECTION"
    common = {key: plan[key] for key in _SUPPORT}
    require(all(assay[key] == expected for key, expected in common.items())
            and assay["registration_sha256"] == roles["registration"], code + "_SUPPORT")
    acquired, available = assay["acquired_at_s"], assay["available_at_s"]
    require(type(acquired) is type(available) is int and plan["issued_at_s"] < acquired <= available, code + "_CLOCK")
    unit_interval = common["target"]["observable"] == "transformed-fraction"
    observed = _band(assay["interval"], code, unit_interval=unit_interval)
    ceiling = _q(plan["maximum_absolute_error"], code)
    require(ceiling >= 0, code)
    decision_set, outcomes = set(), {}
    for dated, models in forecast["scenarios"].items():
        outcomes[dated] = {}
        for model, row in models.items():
            row = _fields(row, ("fit_decision", "prediction"), code)
            fit, predictions = row["fit_decision"], row["prediction"]
            require(type(predictions) is list and len(predictions) <= 4096, code)
            if fit in ("DISCONFIRMED", "NO_DATED_CHRONOLOGY"):
                require(not predictions, code)
                outcomes[dated][model] = {"fit_decision": fit, "decision": "EXCLUDED_BY_FIT"}
                continue
            require(fit in ("NO_MEASUREMENTS", "UNRESOLVED", "WITNESSED_COMPATIBLE"), code)
            score = _score(predictions, observed, ceiling, unit_interval, code)
            outcomes[dated][model] = {**row, **score}
            decision_set.add(score["decision"])
    return {
        "format": WIRE["result"], "status": "CONDITIONAL_MATURITY_COMPARISON",
        "decision": decision_set.pop() if len(decision_set) == 1 else "UNRESOLVED", **common,
        "registration_sha256": roles["registration"], "forecast_sha256": roles["forecast"],
        "measurement_sha256": roles["assay"], "measurement_interval": assay["interval"],
        "maximum_absolute_error": plan["maximum_absolute_error"], "scenarios": outcomes,
        "fit_forecast_replayed": True, "forecast_custody_authenticated": False,
        "observation_origin_authenticated": False, "field_qualification_established": False,
    }


def bind(selection_raw, review_raw, *, selection_sha256, review_sha256, proof_request_sha256,
         candidate, trust_sha256, checker_source, read_original, unavailable=frozenset()):
    """Prepare a scoped binding from installed-review wires, with publication still required.

    The host supplies selections and the original reader. The reader receives
    only selected references. This method checks byte identity and reproduces
    the finite comparison independently, without conferring custody or proof.
    """
    code = _CODE + "_ANCHORS"
    candidate = _fields(candidate, ("source_digest", "build_digest", "registry_digest"), code)
    roots = (*candidate.values(), trust_sha256, selection_sha256, review_sha256, proof_request_sha256)
    require(all(map(_pin, roots)) and len(set(roots)) == len(roots)
            and type(unavailable) is frozenset and all(map(_pin, unavailable)) and unavailable.isdisjoint(roots), code)
    _pinned(selection_raw, selection_sha256, code, _SELECTION_MAX)
    _pinned(review_raw, review_sha256, code)
    selection, roles, fit, protected = _selection(selection_raw, candidate, trust_sha256,
                                                  (selection_sha256, review_sha256), unavailable)
    require(roles["proof_request"] == proof_request_sha256 and selection["checker_source_sha256"] not in roots
            and selection["checker_source_sha256"] not in unavailable, code)
    opened, remaining = {}, _TOTAL_MAX - len(selection_raw) - len(review_raw)

    def read(pin):
        nonlocal remaining
        if pin not in opened:
            require(pin in selection["originals"] and (pin not in protected or pin == roles["assay"]), _CODE + "_ORIGINAL")
            limit = min(remaining, _LIMITS.bytes)
            original = _pinned(read_original(selection["originals"][pin], limit), pin, _CODE + "_ORIGINAL", limit)
            opened[pin] = original
            remaining -= len(original)
        return opened[pin]

    scope = _request(read(proof_request_sha256), checker_source, selection["checker_source_sha256"], candidate)
    require(scope["signed_charter_sha256"] is None or (_pin(scope["signed_charter_sha256"])
            and scope["signed_charter_sha256"] not in unavailable), _CODE + "_PROOF")
    plan = _record(read(roles["registration"]), WIRE["registration"], (*_SUPPORT, "issued_at_s", "maximum_absolute_error",
                   "thermal_request_sha256", "fit_originals", "fit_exposure"), _CODE + "_REGISTRATION")
    require(_roster(plan["fit_originals"], code) == fit and plan["thermal_request_sha256"] == roles["thermal_request"]
            and type(plan["issued_at_s"]) is int and plan["issued_at_s"] >= 0
            and _label(plan["formation"]) and _label(plan["checkpoint"]), _CODE + "_REGISTRATION")
    thermal = _record(read(roles["thermal_request"]), "scicert-basin-thermal-history-request/1",
                      ("request_id", "formation", "chronology", "model", "checkpoints_oldest_first", "observations"),
                      _CODE + "_THERMAL")
    model, chronology, dated_ids, thermal_ids = _fit_model(plan, thermal, fit, read, scope)
    forecast = _record(read(roles["forecast"]), WIRE["forecast"], ("registration_sha256", "thermal_request_sha256", *_SUPPORT,
                       "issued_at_s", "scenarios"), _CODE + "_FORECAST")
    _forecast_scope(plan, roles, forecast, dated_ids, thermal_ids)
    assay_pin = roles["assay"]
    assay = _record(read(assay_pin), WIRE["measurement"], ("registration_sha256", *_SUPPORT, "acquired_at_s", "available_at_s",
                    "interval"), _CODE + "_ASSAY")
    comparison = _comparison(plan, roles, forecast, assay)
    projection = {
        "format": REVIEW, "status": "REJECTED" if comparison["decision"] == "OUTSIDE_TOLERANCE" else "OPEN",
        "case_id": CASE, "regime_cell": REGIME, "endpoint": "source_maturity", "candidate": candidate,
        "trust_snapshot_sha256": trust_sha256, "selection_sha256": selection_sha256, "original_roles": roles,
        "fit_original_sha256s": sorted(fit), "protected_original_sha256s": sorted(protected),
        "checker_source_sha256": selection["checker_source_sha256"], "registered_proof_source_matches": True,
        "registered_proof_source_sha256": selection["checker_source_sha256"], "comparison": comparison,
        "formal_handoff_authenticated": False, "field_qualification_established": False,
    }
    result_pin = raw_digest(canonical(projection, _LIMITS))
    projection["result_sha256"] = result_pin
    require(canonical(decode(review_raw, _LIMITS), _LIMITS) == canonical(projection, _LIMITS)
            and result_pin not in unavailable, _CODE + "_REVIEW")
    return {
        "format": PREPARATION, "task_id": BIND, "status": "OPEN_ACTUAL_WITNESS_AND_PROOF_REQUIRED",
        "candidate": candidate, "trust_snapshot_sha256": trust_sha256, "selection_sha256": selection_sha256,
        "review_sha256": review_sha256, "result_sha256": result_pin, "proof_request_sha256": proof_request_sha256,
        "checker_source_sha256": selection["checker_source_sha256"], "required_charter_sha256": scope["signed_charter_sha256"],
        "original_roles": roles, "opened_original_sha256s": sorted(opened),
        "unopened_protected_sha256s": sorted(protected - {assay_pin}),
        "thermal_model_sha256": model, "original_dated_request_sha256": chronology,
        "formation": plan["formation"], "checkpoint": plan["checkpoint"], "target": plan["target"],
        "projection_decision": comparison["decision"], "forecast_reconstructed": False,
        "upstream_handoff_authenticated": False, "field_qualification_established": False,
        "required_external_tasks": list(_READINESS),
        "required_witness_roles": {key: list(roles) for key, roles in WITNESS_ROLES.items()},
    }
