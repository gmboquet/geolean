"""Check GeoLean's joint affine report against independently bound original bytes."""

from copy import deepcopy
from fractions import Fraction
import json
from math import factorial
import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.budget import Budget
from geolean.core import scientific_chain_native as native
from test_scientific_chain_affine_schedule import _json_bytes, _sha256, tight_affine_packet  # noqa: F401


_FIXTURES = Path(__file__).parent / "fixtures/w48_scientific_chain"
_METHOD = "verified-stage-error-through-joint-affine-history/v2"
_SUPPORTS = {
    "coupled-physics": "coupled_physics",
    "dated-chronology": "chronology_observations",
    "fossil-observations": "fossil_observations",
    "historical-identification": "historical_identification",
}


def _digest(document):
    return _sha256(_json_bytes(document))


def _q(value):
    value = Fraction(value)
    return f"{value.numerator}/{value.denominator}"


def _band(lower, upper):
    return {"lower": _q(lower), "upper": _q(upper)}


def _bind_source(physics, observation):
    source = json.loads((_FIXTURES / "source.json").read_bytes())
    source["request"].update(forcing_propagation=_METHOD, maximum_useful_width="2/1")
    source["coupled_physics"] = physics
    physics_pin = _digest(physics)
    identification = source["historical_identification"]
    identification["model"]["target"]["dimension"] = [0] * 7
    history = identification["historical_uq"]
    maps = source["scale_maps"]
    maps["inverse_target"] = {
        "target_id": source["request"]["target_id"], "dimension": [0] * 7, "scale": "-1/4", "offset": "5/4",
    }
    forcing = maps["forcing"]
    forcing.update(scale="1024/63", offset="62/63")
    forcing["source_digest"] = _digest({
        "format": "scicert-forcing-remap-source/0.1",
        "coupled_physics_digest": physics_pin,
        "remap": {key: forcing[key] for key in ("scale", "offset", "inverse_state", "held_out_state")},
    })
    for role, field in (("inverse_state", "inverse_observation"), ("held_out_state", "held_out")):
        reference = forcing[role]
        history[field]["source_digest"] = _digest({
            "format": "scicert-forcing-observation-source/0.1", "role": role,
            "physics_stage": physics["stages"][reference["stage_index"]], "state_reference": reference,
            "remap": forcing,
        })

    support = {role: _digest(source[field]) for role, field in _SUPPORTS.items()}
    for edge in source["dependency_edges"]:
        edge["document_digest"] = support[edge["role"]]
    for channel in ("numerical", "closure"):
        source["uncertainties"][channel]["source_digest"] = physics_pin
    source["uncertainties"]["sampling"]["source_digest"] = _digest({
        "format": "scicert-study-sampling-source/0.1",
        "request": source["request"], "supporting_document_digests": support,
    })

    measured = json.loads(observation)
    source["climate_proxy"] = {
        "support": measured["support"], "time_unit": measured["time_unit"], "age_window": measured["age"],
        "reading_unit": measured["unit"], "model_unit": {**measured["unit"], "scale": "2/1", "offset": "1/1"},
        "acquisition_attachment": {
            "format": "scicert-bounded-acquisition-content/0.1", "representation": "measurement-record-json/v1",
            "sha256": _sha256(observation), "bytes": len(observation),
        },
    }
    return source, support


def _replay(destination, compiler, source, observation, *, refusal=False):
    destination.mkdir()
    source_raw = _json_bytes(source)
    physics_raw = _json_bytes(source["coupled_physics"])
    semantic_request = json.loads((_FIXTURES / "request.json").read_bytes())
    semantic_request.update(source=_sha256(source_raw), claim=source["request"])
    request_raw = _json_bytes(semantic_request)
    roles = {"source": source_raw, "request": request_raw, "physics": physics_raw, "observation": observation}
    for role, raw in roles.items():
        (destination / f"{role}.json").write_bytes(raw)
    pins = {role: _sha256(roles[role]) for role in ("source", "request", "physics")}
    generated, measured = native.render_source(
        source_raw, request_raw, physics_raw, {_sha256(observation): observation}, pins, budget=Budget(), refusal=refusal,
    )
    assert measured == pins
    driver = destination / "ScientificChain.lean"
    driver.write_text(generated, encoding="utf-8")
    completed = subprocess.run([compiler, driver], capture_output=True, text=True, timeout=120)
    assert completed.returncode == 0, completed.stdout + completed.stderr
    reports = native._REPORT_LINE.findall(completed.stdout)
    assert len(reports) == 1, completed.stdout
    report_raw = reports[0].encode("utf-8")
    report = json.loads(report_raw)
    if report is not None:
        (destination / "report.json").write_bytes(report_raw)
    return report


def test_original_joint_affine_target_retains_only_the_rapid_history(tmp_path, tight_affine_packet):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    observation = (_FIXTURES / "climate-point-observation.json").read_bytes()
    source, support = _bind_source(tight_affine_packet, observation)
    report = _replay(tmp_path / "positive", compiler, source, observation)
    assert report is not None
    assert report["branch_digests"] == support
    assert report["status"] == "OPEN" and report["study_sampling"] == "synthetic"
    assert report["baseline_worlds"] == ["climate-forcing", "preservation-shift"]
    assert report["retained_worlds"] == ["preservation-shift"]
    assert report["target_usefulness"] == "WITHIN_LIMIT"
    assert report["requested_eligible"] is False
    assert not any(report["eligible_scopes"].values())
    assert "discriminator_bounds_over_propagated_forcing_domain" in report["unmet_obligations"]

    # A degree-64 Taylor sum and geometric tail independently bound Grönwall
    # growth. The one-stage defect contributes (growth - 1) / 16.
    argument = Fraction(1, 32)
    growth = sum(argument ** degree / factorial(degree) for degree in range(65))
    growth += argument**65 / factorial(65) / (1 - argument / 66)
    trajectory_error = (growth - 1) / 16
    radius = Fraction(1024, 63) * trajectory_error
    assert report["affine_accuracy_checked"] is True and report["trajectory_error"] == _q(trajectory_error)

    forcing = source["scale_maps"]["forcing"]
    history = source["historical_identification"]["historical_uq"]
    anchors = {}
    for role, raw_label, field, micro, time, state, mapped in (
        ("inverse_state", "inverse_forcing", "inverse_observation", 2, "1/2", "127/1024", 3),
        ("held_out_state", "held_out_forcing", "held_out", 1, "1/4", "1/16", 2),
    ):
        assert forcing[role] == {"stage_index": 0, "micro_state_index": micro}
        anchor = {"stage_index": 0, "micro_state_index": micro, "fast_state": state, "mapped_forcing": _q(mapped)}
        assert report[raw_label] == {
            **anchor, "time": time, "source_digest": history[field]["source_digest"],
        }
        anchors[role] = {
            **anchor, "state_time": time, "forcing_error_upper": _q(radius),
            "forcing_enclosure": _band(mapped - radius, mapped + radius),
        }
    assert report["forcing_transport"] == {
        "trajectory_error": _q(trajectory_error), "trajectory_accuracy_met": True,
        **anchors,
        "window": {
            "time_window": _band("1/4", "1/4"), "nominal_forcing_over_window": _band(2, 2),
            "forcing_time_variation_upper": "0/1", "numerical_forcing_error_upper": _q(radius),
            "stages": [{
                "stage_index": 0, "time": _band("1/4", "1/4"), "nominal_forcing": _band(2, 2),
                "stage_state_error_upper": _q(trajectory_error), "numerical_forcing_error_upper": _q(radius),
                "forcing_enclosure": _band(2 - radius, 2 + radius),
            }],
        },
    }
    assert report["climate_proxy"]["age"] == ["1/4", "1/4"]
    assert report["climate_proxy"]["observed_model_interval"] == _band("37/5", "38/5")
    assert report["climate_proxy"]["content_digests"] == [
        _sha256(observation), _digest(json.loads(observation)),
    ]

    # The rapid joint parameter is [183/40 - r, 253/40 + r]. Mapping
    # with negative scale reverses its endpoints. The gradual band misses
    # the shared reading, even after expanding by the stage radius.
    lower = -Fraction(53, 160) - radius / 4
    upper = Fraction(17, 160) + radius / 4
    enclosure = _band(lower, upper)
    assert report["target_enclosure"] == enclosure
    assert report["target_width"] == _q(upper - lower)
    target = report["propagated_target"]
    assert target["method"] == _METHOD and target["result_kind"] == "outer-enclosure"
    assert target["target_id"] == "diversity-change"
    assert target["continuous_components"] == []
    assert target["possibly_retained_worlds"] == ["preservation-shift"]
    assert target["target_enclosure_intervals"] == [[_q(lower), _q(upper)]]
    assert target["target_enclosure"] == enclosure and target["task_useful_accuracy_met"] is True
    assert target["nominal_discriminators_requiring_robust_bounds"] == ["independent-biological-marker"]
    gradual, rapid = target["worlds"]
    assert gradual["world_id"] == "climate-forcing" and gradual["history_id"] == "gradual-uplift"
    assert gradual["held_out_proxy_compatible"] is False and gradual["joint_inverse_and_proxy_enclosure"] is None
    assert gradual["target_enclosure"] is None
    assert rapid["world_id"] == "preservation-shift" and rapid["history_id"] == "rapid-uplift"
    assert rapid["held_out_proxy_compatible"] is True and rapid["target_enclosure"] == enclosure
    assert rapid["joint_inverse_and_proxy_enclosure"] == _band(Fraction(183, 40) - radius, Fraction(253, 40) + radius)

    changed = deepcopy(source)
    changed["scale_maps"]["inverse_target"]["dimension"][0] = 1
    assert _replay(tmp_path / "foreign-dimension", compiler, changed, observation, refusal=True) is None
