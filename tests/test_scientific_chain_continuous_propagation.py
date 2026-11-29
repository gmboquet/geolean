"""Check source-bound continuous history propagation and its separated target bands."""

from copy import deepcopy
from fractions import Fraction
import json
from math import factorial
import os

import pytest

from test_scientific_chain_affine_schedule import _sha256, tight_affine_packet  # noqa: F401
from test_scientific_chain_propagation import _FIXTURES, _band, _bind_source, _digest, _q, _replay


_METHOD = "verified-stage-error-through-continuous-joint-history/v3"


def _rebind_identification(source, support):
    role = "historical-identification"
    support = {**support, role: _digest(source["historical_identification"])}
    for edge in source["dependency_edges"]:
        if edge["role"] == role:
            edge["document_digest"] = support[role]
    source["uncertainties"]["sampling"]["source_digest"] = _digest({
        "format": "scicert-study-sampling-source/0.1",
        "request": source["request"], "supporting_document_digests": support,
    })
    return support


def _continuous_source(physics, observation):
    source, support = _bind_source(physics, observation)
    source["request"]["forcing_propagation"] = _METHOD
    original = json.loads((_FIXTURES.parent / "historical-identification-continuous.json").read_bytes())
    reference = original["historical_uq"]["continuous_reference"]
    claim = original["historical_uq"]["continuous_claim"]
    rapid_late = next(row for row in reference["components"] if row["component_id"] == "rapid-late")
    rapid_late["state"]["intercept"] = "24/5"
    reference["claim"]["state_means"]["rapid-late"] = "101/20"
    claim["inverse_enclosures"]["rapid-late"] = _band("5/2", "69/20")
    claim["prediction_enclosures"]["rapid-late"] = _band("173/20", "47/5")
    claim["model_conditional_coverage"] = "4/5"
    source["historical_identification"]["historical_uq"].update(
        continuous_reference=reference, continuous_claim=claim,
    )
    return source, _rebind_identification(source, support)


def _moments(component):
    lower, upper = (Fraction(component["age_interval"][side]) for side in ("lower", "upper"))
    prior, likelihood = (component[key] for key in ("prior_density", "likelihood"))
    a, b = (Fraction(prior[key]) for key in ("slope", "intercept"))
    c, d = (Fraction(likelihood[key]) for key in ("slope", "intercept"))
    density = (b * d, a * d + b * c, a * c)
    integrals = [sum(
        coefficient * (upper ** (degree + moment + 1) - lower ** (degree + moment + 1))
        / (degree + moment + 1)
        for degree, coefficient in enumerate(density)
    ) for moment in (0, 1)]
    mass, first_moment = integrals
    age_mean = first_moment / mass
    slope = Fraction(component["state"]["slope"])
    offset = Fraction(component["state"]["intercept"])
    state_range = sorted((slope * lower + offset, slope * upper + offset))
    return mass, age_mean, slope * age_mean + offset, state_range


def _expected_components(reference):
    moments = {component["component_id"]: _moments(component) for component in reference["components"]}
    normalizer = sum(row[0] for row in moments.values())
    age_error = Fraction(reference["integration_error"]["age"])
    return normalizer, {
        key: {
            "unnormalized_mass": _q(mass), "posterior_weight": _q(mass / normalizer),
            "age_mean": _q(age), "age_enclosure": _band(age - age_error, age + age_error),
            "state_mean": _q(state), "state_enclosure": _band(*state_range),
        }
        for key, (mass, age, state, state_range) in moments.items()
    }


def _forcing_radius():
    argument = Fraction(1, 32)
    growth = sum(argument ** k / factorial(k) for k in range(65))
    growth += argument**65 / factorial(65) / (1 - argument / 66)
    return Fraction(64, 63) * (growth - 1)


@pytest.fixture
def continuous_inputs(tight_affine_packet):
    original = (_FIXTURES / "climate-point-observation.json").read_bytes()
    source, support = _continuous_source(tight_affine_packet, original)
    return source, support, original


def test_continuous_fixture_moments_reconstruct_from_original_density(continuous_inputs):
    source, _, _ = continuous_inputs
    history = source["historical_identification"]["historical_uq"]
    reference = history["continuous_reference"]
    claim = reference["claim"]
    normalizer, expected = _expected_components(reference)
    assert normalizer == 5 and claim["normalizer"] == _q(normalizer)
    for name, row in expected.items():
        assert claim["component_weights"][name] == row["posterior_weight"]
        assert claim["age_enclosures"][name] == row["age_enclosure"]
        assert claim["age_means"][name] == row["age_mean"]
        assert claim["state_means"][name] == row["state_mean"]
    assert expected["rapid-early"]["posterior_weight"] == "3/10"
    assert expected["rapid-late"]["posterior_weight"] == "1/5"
    assert expected["rapid-late"]["state_enclosure"] == _band(5, "51/10")
    declared_inverse = history["continuous_claim"]["inverse_enclosures"]
    histories = {row["history_id"]: Fraction(row["uplift"]) for row in history["histories"]}
    covered = sum(
        Fraction(expected[component["component_id"]]["posterior_weight"])
        for component in reference["components"]
        if Fraction(declared_inverse[component["component_id"]]["lower"]) <= histories[component["history_id"]]
        <= Fraction(declared_inverse[component["component_id"]]["upper"])
    )
    assert covered == Fraction(4, 5) and history["continuous_claim"]["model_conditional_coverage"] == _q(covered)


def test_original_continuous_target_preserves_the_two_separate_ranges(tmp_path, continuous_inputs):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    source, support, original = continuous_inputs
    report = _replay(tmp_path / "positive", compiler, source, original)
    assert report is not None
    assert report["branch_digests"] == support
    assert report["status"] == "OPEN" and report["study_sampling"] == "synthetic"
    assert report["affine_accuracy_checked"] is True
    assert report["baseline_worlds"] == ["climate-forcing", "preservation-shift"]
    assert report["retained_worlds"] == ["preservation-shift"]
    assert report["target_usefulness"] == "WITHIN_LIMIT"
    assert report["requested_eligible"] is False
    assert not any(report["eligible_scopes"].values())

    radius = _forcing_radius()
    assert report["forcing_transport"]["inverse_state"]["forcing_error_upper"] == _q(radius)
    assert report["forcing_transport"]["held_out_state"]["forcing_error_upper"] == _q(radius)
    assert report["climate_proxy"]["content_digests"] == [_sha256(original), _digest(json.loads(original))]

    # With the same fitted and held-out chronology state in each component,
    # the transported rapid parameter intervals are [5-r,109/20+r] and
    # [3-r,69/20+r]. The target map 5/4-p/4 reverses both endpoint orders.
    left = (-Fraction(9, 80) - radius / 4, radius / 4)
    right = (Fraction(31, 80) - radius / 4, Fraction(1, 2) + radius / 4)
    assert left[1] < right[0]
    intervals = [[_q(lo), _q(hi)] for lo, hi in (left, right)]
    hull = _band(left[0], right[1])
    target = report["propagated_target"]
    assert target["method"] == _METHOD and target["result_kind"] == "outer-enclosure"
    assert target["target_id"] == "diversity-change"
    assert target["possibly_retained_worlds"] == ["preservation-shift"]
    assert target["target_enclosure_intervals"] == intervals
    assert target["target_enclosure"] == report["target_enclosure"] == hull
    assert report["target_width"] == _q(right[1] - left[0])
    assert target["task_useful_accuracy_met"] is True
    assert target["nominal_discriminators_requiring_robust_bounds"] == ["independent-biological-marker"]
    gradual, rapid = target["worlds"]
    assert (gradual["world_id"], gradual["target_enclosure"]) == ("climate-forcing", None)
    assert (rapid["world_id"], rapid["target_enclosure_intervals"]) == ("preservation-shift", intervals)
    assert rapid["target_enclosure"] == hull

    reference = source["historical_identification"]["historical_uq"]["continuous_reference"]
    _, expected = _expected_components(reference)
    reported = {row["component_id"]: row for row in target["continuous_components"]}
    assert len(reported) == len(target["continuous_components"]) == len(expected)
    assert set(reported) == set(expected)
    selected_targets = {"rapid-early": _band(*left), "rapid-late": _band(*right)}
    joint_parameters = {
        "rapid-early": _band(5 - radius, Fraction(109, 20) + radius),
        "rapid-late": _band(3 - radius, Fraction(69, 20) + radius),
    }
    for component in reference["components"]:
        name = component["component_id"]
        row = reported[name]
        expected_row = expected[name]
        assert row["history_id"] == component["history_id"] and row["age_mode_id"] == component["age_mode_id"]
        assert row["age_support"] == component["age_interval"]
        assert {key: row[key] for key in (
            "unnormalized_mass", "posterior_weight", "age_enclosure", "state_enclosure",
        )} == {key: expected_row[key] for key in (
            "unnormalized_mass", "posterior_weight", "age_enclosure", "state_enclosure",
        )}
        assert row["joint_inverse_and_proxy_enclosure"] == joint_parameters.get(name)
        assert row["target_enclosure"] == selected_targets.get(name)

    for kind in ("posterior-weight", "age-enclosure"):
        substituted = deepcopy(source)
        claim = substituted["historical_identification"]["historical_uq"]["continuous_reference"]["claim"]
        if kind == "posterior-weight":
            claim["component_weights"]["rapid-early"] = "2/5"
        else:
            claim["age_enclosures"]["rapid-late"]["upper"] = "5/2"
        _rebind_identification(substituted, support)
        assert _replay(tmp_path / kind, compiler, substituted, original, refusal=True) is None


def _conditioned_source(original, support, *, conflict):
    source = deepcopy(original)
    source["request"]["discriminator_propagation"] = "affine-inverse-parameter-bands/v1"
    identification = source["historical_identification"]
    laws = {
        world["world_id"]: {
            name: {
                "slope": "0/1", "offset": prediction["predicted_value"], "error": prediction["prediction_error"],
                "source_digest": prediction["source_digest"], "parameter_support": _band(-10, 10),
                "error_witness_digest": _sha256(f"full-parameter error {world['world_id']} {name}".encode()),
            }
            for name, prediction in world["predictions"].items()
        }
        for world in identification["worlds"]
    }
    rapid = laws["preservation-shift"]
    rapid["independent-biological-marker"].update(slope="20/1", offset="-100/1")
    slope, offset = ("20/1", "-90/1") if conflict else ("-4/1", "30/1")
    rapid["independent-common-temperature"].update(slope=slope, offset=offset)
    source["scale_maps"]["discriminators"] = laws
    source["uncertainties"]["structural"]["source_digest"] = _digest({
        "format": "scicert-structural-uncertainty-source/0.1",
        "worlds": identification["worlds"], "claim": identification["claim"],
        "fossil_remap": source["scale_maps"]["fossil"], "discriminators": laws,
    })
    _rebind_identification(source, support)
    return source


@pytest.mark.parametrize("conflict", [False, True], ids=["joint-narrowing", "incompatible-joint-constraints"])
def test_original_discriminators_condition_the_same_continuous_parameter(tmp_path, continuous_inputs, conflict):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    source, support, original = continuous_inputs
    source = _conditioned_source(source, support, conflict=conflict)
    report = _replay(tmp_path / "conditioned", compiler, source, original)
    assert report is not None
    assert report["status"] == "OPEN"
    assert report["eligible_scopes"]["empirical-scientific-discovery/v1"] is False
    assert report["eligible_scopes"]["training-reward/v1"] is False
    target = report["propagated_target"]
    assert target["method"] == _METHOD
    assert target["discriminator_method"] == "affine-inverse-parameter-bands/v1"
    assert target["nominal_discriminators_requiring_robust_bounds"] == []
    early = next(row for row in target["continuous_components"] if row["component_id"] == "rapid-early")
    late = next(row for row in target["continuous_components"] if row["component_id"] == "rapid-late")
    assert late["posterior_weight"] == "1/5" and late["target_enclosure"] is None

    checks = {row["observation_id"]: row["permitted_parameter_enclosure"]
              for row in early["discriminator_checks"]}
    assert checks["independent-biological-marker"] == _band("26/5", "53/10")
    if conflict:
        # The second law permits parameters through 51/10. That remains
        # disjoint from the independently nonempty marker subinterval.
        assert checks["independent-common-temperature"]["upper"] == "51/10"
        assert early["discriminators_compatible"] is False
        assert early["discriminator_conditioned_parameter_enclosure"] is None
        assert target["possibly_retained_worlds"] == []
        assert target["target_enclosure_intervals"] == []
        assert "empty_identified_world_class" in report["unmet_obligations"]
    else:
        # Under the unchanged compatible temperature law, the marker's
        # interval [26/5,53/10] is the intersection of both model preimages.
        assert early["discriminator_conditioned_parameter_enclosure"] == _band("26/5", "53/10")
        assert early["discriminators_compatible"] is True
        assert target["possibly_retained_worlds"] == ["preservation-shift"]
        assert target["target_enclosure_intervals"] == [["-3/40", "-1/20"]]
    assert early["posterior_weight"] == "3/10"
