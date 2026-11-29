"""Prepare a physical-clock relief enclosure for accelerated finite incision."""

from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Budget, Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.geolean_handoff_common import fields
from scicert.numerics.rational import format_q, rational


REQUEST = "scicert-river-r04-acceleration-request/1"
CLOCK = "scicert-river-r04-relief-clock/1"
HISTORY = "scicert-river-r04-forcing-history/1"
CANDIDATE = "scicert-river-r04-accelerated-trajectory/1"
RESULT = "scicert-river-r04-physical-relief-enclosure/1"
_ROLES = ("clock_sha256", "history_sha256", "candidate_sha256")
_DRIVERS = ("uplift_m_s", "base_level_m_s", "incision_per_s")
_CHANNELS = ("opening", "solver", "time_step", "acceleration", "uplift", "base_level", "climate", "engineering")
_CODE = "RIVER_R04_ACCELERATION"
_HASH = re.compile(r"sha256:[0-9a-f]{64}")


def _number(raw, budget):
    return budget.fraction(rational(raw, budget.limits.input_integer_bits))


def _label(value):
    return type(value) is str and 0 < len(value) <= 128 and value == value.strip()


def _document(raw, format_id, names, budget, code):
    body = fields(decode(raw, budget.limits), ("format", *names), code)
    require(body["format"] == format_id, code)
    return body


def _window(value, budget):
    require(type(value) is list and len(value) == 2, _CODE + "_CLOCK")
    start, end = (_number(item, budget) for item in value)
    require(start < end, _CODE + "_CLOCK")
    return start, end


def _nominal_band(value, budget, code):
    """Return the chosen nominal and its maximum deviation within the original band."""
    chosen = fields(value, ("nominal", "lower", "upper"), code)
    center, lo, hi = (_number(chosen[name], budget) for name in ("nominal", "lower", "upper"))
    require(lo <= center <= hi, code)
    radius = budget.fraction(max(center - lo, hi - center))
    return center, radius, lo


def _enclosure(center, radius, budget):
    return [format_q(budget.fraction(center - radius)), format_q(budget.fraction(center + radius))]


def _advance(selected, capture, opening, left, right, events, budget):
    code = _CODE + "_STEP"
    plan = fields(selected, ("window_s", "acceleration_factor", *_DRIVERS, "solver_tolerance_m", "engineering"), code)
    row = fields(capture, ("window_s", "morphology_duration_s", "opening_relief_m", "pre_action_relief_m",
                           "closing_relief_m", "engineering_id"), code)
    require(_window(plan["window_s"], budget) == (left, right) == _window(row["window_s"], budget), code)
    dt = budget.fraction(right - left)
    factor = _number(plan["acceleration_factor"], budget)
    require(factor >= 1 and _number(row["morphology_duration_s"], budget) == budget.fraction(factor * dt),
            _CODE + "_MORPHOLOGY_CLOCK")
    require(_number(row["opening_relief_m"], budget) == opening, _CODE + "_STOCK_CHAIN")
    pre, closing = (_number(row[key], budget) for key in ("pre_action_relief_m", "closing_relief_m"))
    (uplift, u_radius, _), (base, b_radius, _), (coefficient, k_radius, lower) = (
        _nominal_band(plan[name], budget, _CODE + "_DRIVER") for name in _DRIVERS
    )
    require(lower >= 0, _CODE + "_DRIVER")
    solver_limit = _number(plan["solver_tolerance_m"], budget)
    require(solver_limit >= 0, code)

    start_erosion, end_erosion = max(opening, Fraction(0)), max(pre, Fraction(0))
    predicted = budget.fraction(opening + dt * (uplift - base - factor * coefficient * start_erosion))
    solver_error = budget.fraction(abs(pre - predicted))
    require(solver_error <= solver_limit, _CODE + "_SOLVER")
    channels = {
        "solver": solver_error,
        "time_step": budget.fraction(dt * coefficient * abs(end_erosion - start_erosion)),
        "acceleration": budget.fraction(dt * (factor - 1) * coefficient * start_erosion),
        "uplift": budget.fraction(dt * u_radius),
        "base_level": budget.fraction(dt * b_radius),
        "climate": budget.fraction(dt * k_radius * max(start_erosion, end_erosion)),
    }

    action = plan["engineering"]
    jump = jump_radius = Fraction(0)
    event = None
    if action is not None:
        action = fields(action, ("id", "at_s", "relief_jump_m"), _CODE + "_ENGINEERING")
        event = action["id"]
        require(_label(event) and event not in events and _number(action["at_s"], budget) == right,
                _CODE + "_ENGINEERING")
        events.add(event)
        jump, jump_radius, _ = _nominal_band(action["relief_jump_m"], budget, _CODE + "_ENGINEERING")
    require(row["engineering_id"] == event and closing == budget.fraction(pre + jump), _CODE + "_ENGINEERING")
    return pre, closing, event, channels, jump_radius


def prepare_relief_enclosure(request: bytes, *, adopted_digest: str,
                             originals: Mapping[str, bytes], limits: Limits | None = None) -> dict:
    """Carry a nonexpansive relief-error bound on the selected physical clock."""
    budget = Budget(limits)
    require(isinstance(originals, Mapping) and type(request) is bytes and 0 < len(request) <= budget.limits.bytes
            and raw_digest(request) == adopted_digest, _CODE + "_REQUEST")
    plan = _document(request, REQUEST, (*_ROLES, "maximum_relief_error_m"), budget, _CODE + "_REQUEST")
    pins = {key: plan[key] for key in _ROLES}
    require(all(type(pin) is str and _HASH.fullmatch(pin) for pin in pins.values())
            and len({adopted_digest, *pins.values()}) == len(pins) + 1, _CODE + "_PIN")
    remaining = budget.limits.bytes - len(request)
    raw = {}
    for role, pin in pins.items():
        value = originals.get(pin)
        require(type(value) is bytes and 0 < len(value) <= remaining and raw_digest(value) == pin,
                _CODE + "_ORIGINAL", role)
        remaining -= len(value)
        raw[role] = value
    tolerance = _number(plan["maximum_relief_error_m"], budget)
    require(tolerance >= 0, _CODE + "_ACCURACY")

    scope = ("reach_id", "vertical_datum", "time_epoch")
    clock = _document(raw["clock_sha256"], CLOCK, (*scope, "window_s"), budget, _CODE + "_CLOCK")
    require(all(_label(clock[name]) for name in scope), _CODE + "_CLOCK")
    start, finish = _window(clock["window_s"], budget)
    history = _document(raw["history_sha256"], HISTORY, ("clock_sha256", "opening_relief_m", "segments"),
                        budget, _CODE + "_HISTORY")
    observed = _document(raw["candidate_sha256"], CANDIDATE, ("clock_sha256", "history_sha256", "segments"),
                         budget, _CODE + "_TRAJECTORY")
    require(observed["clock_sha256"] == history["clock_sha256"] == pins["clock_sha256"]
            and observed["history_sha256"] == pins["history_sha256"], _CODE + "_SCOPE")
    selected, captures = history["segments"], observed["segments"]
    require(type(selected) is list and type(captures) is list and 0 < len(selected) == len(captures),
            _CODE + "_CLOCK")

    current, opening_radius, _ = _nominal_band(history["opening_relief_m"], budget, _CODE + "_OPENING")
    accumulated = dict.fromkeys(_CHANNELS, Fraction(0))
    accumulated["opening"] = opening_radius
    cursor, radius = start, opening_radius
    events = set()
    stages = []
    for declared, capture in zip(selected, captures, strict=True):
        require(type(declared) is dict and "window_s" in declared, _CODE + "_STEP")
        left, right = _window(declared["window_s"], budget)
        require(cursor == left < right <= finish, _CODE + "_CLOCK")
        before, closing, event, increments, jump_radius = _advance(
            declared, capture, current, left, right, events, budget,
        )
        # For every allowed physical coefficient the drift is nonincreasing in relief.
        # Defect magnitudes therefore accumulate without a growth factor.
        for channel, value in increments.items():
            accumulated[channel] = budget.fraction(accumulated[channel] + value)
        pre_radius = budget.fraction(sum(accumulated.values()))
        accumulated["engineering"] = budget.fraction(accumulated["engineering"] + jump_radius)
        radius = budget.fraction(pre_radius + jump_radius)
        stages.append({
            "window_s": [format_q(left), format_q(right)], "engineering_id": event,
            "morphology_duration_s": capture["morphology_duration_s"],
            "pre_action_relief_enclosure_m": _enclosure(before, pre_radius, budget),
            "closing_relief_enclosure_m": _enclosure(closing, radius, budget),
            "added_error_m": {name: format_q(value) for name, value in
                              {**increments, "engineering": jump_radius}.items()},
        })
        current, cursor = closing, right
    require(cursor == finish, _CODE + "_CLOCK")

    return {
        "format": RESULT, "status": "CONDITIONAL_PHYSICAL_RELIEF_ENCLOSURE",
        "request_sha256": adopted_digest, "originals": pins, "scope": {name: clock[name] for name in scope},
        "window_s": [format_q(start), format_q(finish)], "stages": stages,
        "terminal_candidate_relief_m": format_q(current),
        "terminal_relief_enclosure_m": _enclosure(current, radius, budget),
        "accumulated_error_m": {channel: format_q(value) for channel, value in accumulated.items()},
        "maximum_relief_error_m": format_q(tolerance), "terminal_radius_m": format_q(radius),
        "accuracy_status": "WITHIN_TOLERANCE" if radius <= tolerance else "OPEN",
        "native_proof_established": False, "physical_model_applicability_established": False,
        "field_qualification_established": False,
    }
