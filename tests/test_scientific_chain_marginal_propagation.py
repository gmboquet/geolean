"""Exercise the original point and window forms of marginal forcing propagation."""

from copy import deepcopy
from fractions import Fraction
import json
from math import factorial
import os

import pytest

from test_scientific_chain_affine_schedule import tight_affine_packet  # noqa: F401
from test_scientific_chain_propagation import _FIXTURES, _band, _bind_source, _digest, _q, _replay


_MARGINAL = "verified-stage-error-through-affine-history/v1"
_JOINT = "verified-stage-error-through-joint-affine-history/v2"


def _original(physics, observation, *, method, window):
    source, support = _bind_source(physics, observation)
    source["request"]["forcing_propagation"] = method
    if not window:
        # Change only the fitted reading. Both profiles see the same original
        # measured proxy, physics, target map, and shifted inverse claims.
        del source["climate_proxy"]["age_window"]
        history = source["historical_identification"]["historical_uq"]
        history["inverse_observation"]["observed_value"] = "15/2"
        claim = history["claim"]
        for band in [*claim["inverse_enclosures"].values(), claim["global_inverse_enclosure"]]:
            for endpoint in ("lower", "upper"):
                band[endpoint] = _q(Fraction(band[endpoint]) - Fraction(1, 2))
        support["historical-identification"] = _digest(source["historical_identification"])
        for edge in source["dependency_edges"]:
            if edge["role"] == "historical-identification":
                edge["document_digest"] = support[edge["role"]]
    source["uncertainties"]["sampling"]["source_digest"] = _digest({
        "format": "scicert-study-sampling-source/0.1", "request": source["request"],
        "supporting_document_digests": support,
    })
    return source, support


def _radius():
    # The one-stage degree-64 Grönwall enclosure has argument (1/16)(1/2).
    z = Fraction(1, 32)
    growth = sum(z ** k / factorial(k) for k in range(65))
    growth += z**65 / factorial(65) / (1 - z / 66)
    return Fraction(64, 63) * (growth - 1)


def _expected_worlds(radius, *, window):
    # These are the independently integrated original fitted and forward
    # bands with the gain-weighted stage error applied separately. The point
    # fixture's fitted reading is one half below the window fixture's.
    changed = 0 if window else Fraction(1, 2)
    fitted = {
        "climate-forcing": (-Fraction(4, 5) - changed - 2 * radius, Fraction(13, 5) - changed + 2 * radius),
        "preservation-shift": (Fraction(163, 40) - changed - radius, Fraction(253, 40) - changed + radius),
    }
    base_prediction = {
        "climate-forcing": (Fraction(9, 2) - 2 * radius, Fraction(77, 10) + 2 * radius),
        "preservation-shift": (Fraction(231, 40) - radius, Fraction(313, 40) + radius),
    }
    observed = (Fraction(37, 5), Fraction(38, 5))
    expectations = {}
    mapped_ranges = []
    for world, history, uplift, gain in (
        ("climate-forcing", "gradual-uplift", 1, 2),
        ("preservation-shift", "rapid-uplift", 5, 1),
    ):
        inverse = fitted[world]
        delta = tuple(endpoint - uplift for endpoint in inverse)
        prediction = tuple(bound + shift for bound, shift in zip(base_prediction[world], delta, strict=True))
        assert prediction[0] <= observed[1] and observed[0] <= prediction[1]
        inverse_target = inverse
        if window:
            # At the exact held-out knot the signed forcing change is
            # [-gain*r,gain*r]. Project the windowed proxy back through a
            # shared additive inverse parameter, without sharing chronology.
            opened = base_prediction[world]
            inverse_target = (
                max(inverse[0], uplift + observed[0] - opened[1]),
                min(inverse[1], uplift + observed[1] - opened[0]),
            )
            assert inverse_target[0] <= inverse_target[1]
        target = tuple(Fraction(5, 4) - endpoint / 4 for endpoint in reversed(inverse_target))
        mapped_ranges.append(target)
        expectations[world] = {
            "world_id": world, "history_id": history,
            "inverse_enclosure": _band(*inverse), "prediction_enclosure": _band(*prediction),
            "prediction_parameter_shift": _band(*delta),
            "inverse_forcing_error": _q(gain * radius), "prediction_forcing_error": _q(gain * radius),
            "held_out_proxy_compatible": True, "target_enclosure": _band(*target),
            "nominal_discriminator_exclusions": [] if gain == 2 else ["independent-biological-marker"],
            **({"joint_inverse_and_proxy_enclosure": _band(*inverse_target)} if window else {}),
        }
    intervals = sorted(mapped_ranges)
    assert intervals[0][1] < intervals[1][0]
    return expectations, intervals


@pytest.mark.parametrize("window", [False, True], ids=["marginal-point", "selected-point-window"])
def test_original_marginal_forcing_retains_both_separate_target_ranges(tmp_path, tight_affine_packet, window):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    observation = (_FIXTURES / "climate-point-observation.json").read_bytes()
    source, support = _original(tight_affine_packet, observation, method=_MARGINAL, window=window)
    report = _replay(tmp_path / "marginal", compiler, source, observation)
    assert report is not None
    retained = ["climate-forcing", "preservation-shift"]
    assert report["status"] == "OPEN" and report["study_sampling"] == "synthetic"
    assert report["branch_digests"] == support
    assert report["retained_worlds"] == retained
    assert report["climate_proxy"]["age"] == ["1/4", "1/4"]
    assert report["climate_proxy"]["observed_model_interval"] == _band("37/5", "38/5")
    assert not any(report["eligible_scopes"].values())
    assert "discriminator_bounds_over_propagated_forcing_domain" in report["unmet_obligations"]
    assert ("window" in report["forcing_transport"]) is window

    radius = _radius()
    assert report["forcing_transport"]["inverse_state"]["forcing_error_upper"] == _q(radius)
    assert report["forcing_transport"]["held_out_state"]["forcing_error_upper"] == _q(radius)
    worlds, intervals = _expected_worlds(radius, window=window)
    hull = _band(intervals[0][0], intervals[1][1])
    target = report["propagated_target"]
    assert target["method"] == _MARGINAL and target["result_kind"] == "outer-enclosure"
    assert target["target_id"] == "diversity-change" and target["continuous_components"] == []
    assert target["worlds"] == list(worlds.values())
    assert target["possibly_retained_worlds"] == retained
    assert target["target_enclosure_intervals"] == [[_q(lo), _q(hi)] for lo, hi in intervals]
    assert target["target_enclosure"] == report["target_enclosure"] == hull
    assert report["target_width"] == _q(intervals[1][1] - intervals[0][0])
    assert target["task_useful_accuracy_met"] is True and report["target_usefulness"] == "WITHIN_LIMIT"

    if not window:
        joint_source, _ = _original(tight_affine_packet, observation, method=_JOINT, window=False)
        reconstructed = deepcopy(joint_source)
        reconstructed["request"] = source["request"]
        reconstructed["uncertainties"]["sampling"] = source["uncertainties"]["sampling"]
        assert reconstructed == source
        joint = _replay(tmp_path / "shared-state", compiler, joint_source, observation)
        assert joint is not None
        assert joint["climate_proxy"] == report["climate_proxy"]
        assert joint["status"] == "OPEN" and joint["target_usefulness"] == "EMPTY"
        assert joint["unmet_obligations"] == ["empty_identified_world_class"]
        assert joint["retained_worlds"] == []
        assert joint["target_enclosure"] is joint["target_width"] is None
        shared = joint["propagated_target"]
        assert shared["method"] == _JOINT
        assert shared["possibly_retained_worlds"] == shared["target_enclosure_intervals"] == []
        assert all(
            not world["held_out_proxy_compatible"] and world["joint_inverse_and_proxy_enclosure"] is None
            for world in shared["worlds"]
        )
