"""Replay equivalent original scientific inputs through the joint Lean checker."""

from copy import deepcopy
from fractions import Fraction
import json
import os

import pytest

from geolean.core import scientific_chain_native as native
from test_scientific_chain_affine_schedule import _json_bytes, _sha256, tight_affine_packet  # noqa: F401
from test_scientific_chain_propagation import _FIXTURES, _SUPPORTS, _band, _bind_source, _digest, _q, _replay


def _rechart_proxy(original):
    measured = json.loads(original)
    old_scale = Fraction(measured["unit"]["scale"])
    old_offset = Fraction(measured["unit"]["offset"])
    canonical_value = old_scale * Fraction(measured["value"]) + old_offset
    canonical_radius = old_scale * Fraction(measured["absolute_error"])
    scale, offset = Fraction(3), Fraction(10)
    measured["unit"].update(scale=_q(scale), offset=_q(offset))
    measured.update(value=_q((canonical_value - offset) / scale), absolute_error=_q(canonical_radius / scale))
    assert (measured["value"], measured["absolute_error"]) == ("2/1", "1/15")
    return (json.dumps(measured, sort_keys=True, indent=2) + "\n").encode()


def _rechart_target(source):
    identification = source["historical_identification"]
    target = identification["model"]["target"]
    assert (target["unit_scale"], target["unit_offset"]) == ("1/1", "0/1")
    scale, offset = Fraction(100), Fraction(7)
    target.update(display_unit="offset-centi-index", unit_scale=_q(scale), unit_offset=_q(offset))

    def position(value):
        return _q((Fraction(value) - offset) / scale)

    def radius(value):
        return _q(Fraction(value) / scale)

    for world in identification["worlds"]:
        world["target_value"] = position(world["target_value"])
        for prediction in world["predictions"].values():
            prediction["predicted_value"] = position(prediction["predicted_value"])
            prediction["prediction_error"] = radius(prediction["prediction_error"])
    for observed in identification["discriminating_observations"]:
        observed["observed_value"] = position(observed["observed_value"])
        observed["observation_error"] = radius(observed["observation_error"])
    identification["discriminating_observations"].reverse()

    # The fossil link is defined in the registered display chart. Its
    # physical count is unchanged, so only the output chart is re-expressed.
    fossil = source["scale_maps"]["fossil"]
    fossil.update(scale=radius(fossil["scale"]), offset=position(fossil["offset"]),
                  structural_error=radius(fossil["structural_error"]))


def _reverse_date_frame(dated):
    axis = dated["time_axis"]
    assert (axis["unit"], axis["direction"], axis["epoch_offset"]) == ("year", "forward", "0/1")
    axis.update(convention_id="BP1950-kyr/v1", unit="kiloyear", direction="reverse", epoch_offset="1950/1")

    def before_present(value):
        return (Fraction(1950) - Fraction(value)) / 1000

    def radius(value):
        return _q(Fraction(value) / 1000)

    calibration = dated["calibration"]
    calibration["shared_error"] = radius(calibration["shared_error"])
    for segment in dated["segments"]:
        for field in ("time_at_lower", "time_at_upper"):
            segment[field] = _q(before_present(segment[field]))
        segment["interpolation_error"] = radius(segment["interpolation_error"])
    for hiatus in dated["hiatuses"]:
        for field in ("time_before", "time_after"):
            hiatus[field] = _q(before_present(hiatus[field]))
    for control in dated["dated_controls"]:
        original = control["age_interval"]
        control["age_interval"] = _band(before_present(original["upper"]), before_present(original["lower"]))
    # Segment and hiatus claims and withheld predictions are in canonical CE years.


def _bind_converted_documents(source):
    identification = source["historical_identification"]
    chronological, fossil = (source["scale_maps"][role] for role in ("chronology", "fossil"))
    selected_control = next(row for row in source["chronology_observations"]["dated_controls"]
                            if row["control_id"] == chronological["dated_control_id"])
    selected_fossil = next(row for row in source["fossil_observations"]["observations"]
                           if row["observation_id"] == fossil["fossil_observation_id"])
    chronological["source_digest"] = _digest({
        "format": "scicert-chronology-remap-source/0.1", "dated_control": selected_control,
        "remap": {key: value for key, value in chronological.items() if key != "source_digest"},
    })
    fossil["source_digest"] = _digest({
        "format": "scicert-fossil-remap-source/0.1", "fossil_observation": selected_fossil,
        "remap": {key: value for key, value in fossil.items() if key != "source_digest"},
    })
    fossil_observation = next(row for row in identification["discriminating_observations"]
                              if row["observation_id"] == fossil["identification_observation_id"])
    fossil_observation["source_digest"] = _digest({
        "format": "scicert-fossil-identification-source/0.1", "fossil_observation": selected_fossil, "remap": fossil,
    })
    support = {role: _digest(source[field]) for role, field in _SUPPORTS.items()}
    for edge in source["dependency_edges"]:
        edge["document_digest"] = support[edge["role"]]
    uncertainties = source["uncertainties"]
    uncertainties["chronology"]["source_digest"] = chronological["source_digest"]
    uncertainties["sampling"]["source_digest"] = _digest({
        "format": "scicert-study-sampling-source/0.1", "request": source["request"],
        "supporting_document_digests": support,
    })
    uncertainties["structural"]["source_digest"] = _digest({
        "format": "scicert-structural-uncertainty-source/0.1", "worlds": identification["worlds"],
        "claim": identification["claim"], "fossil_remap": fossil,
    })
    return support


def _replay_with_dependency_audit(destination, compiler, source, observation, edge_count, monkeypatch):
    render = native.render_source

    def diagnostic_driver(*args, **kwargs):
        proof, pins = render(*args, **kwargs)
        # Read the actual admitted edges and channels from the original-byte
        # verifier. The two calibration readings intersect the common offset
        # to [-1, 1] CE years and all three withheld controls leave it there.
        proof += f"""
def auditCommonBand (band : Option (ℚ × ℚ)) : Bool :=
  match band with
  | some (lower, upper) => lower.num == -1 && lower.den == 1 && upper.num == 1 && upper.den == 1
  | none => false
def auditedDependencies := {native._NAMESPACE}.replayed.any fun replay =>
  let checked := replay.assessment
  checked.dependencies.originalEdges.length == {edge_count} && checked.dependencies.edges.length == 4 &&
  checked.dependencies.sharedGroups == ["shared-calibration/v1"] &&
  checked.uncertainties.rows.channels.length == 6 &&
  checked.uncertainties.rows.chronology.sharedGroup == "shared-calibration/v1" &&
  checked.uncertainties.rows.measurement.sharedGroup == "shared-calibration/v1" &&
  auditCommonBand checked.calibration.projection.calibrationSupport &&
  auditCommonBand checked.calibration.projection.allControlSupport
#guard auditedDependencies
"""
        return proof, pins

    with monkeypatch.context() as selected:
        selected.setattr(native, "render_source", diagnostic_driver)
        return _replay(destination, compiler, source, observation)


def test_original_v2_equivalent_charts_dates_and_dependency_deduplication(tmp_path, tight_affine_packet, monkeypatch):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")
    original = (_FIXTURES / "climate-point-observation.json").read_bytes()
    baseline, baseline_support = _bind_source(tight_affine_packet, original)
    baseline["dependency_edges"] += deepcopy(baseline["dependency_edges"])

    replacement = _rechart_proxy(original)
    converted, _ = _bind_source(tight_affine_packet, replacement)
    converted["dependency_edges"].reverse()
    _rechart_target(converted)
    _reverse_date_frame(converted["chronology_observations"])
    support = _bind_converted_documents(converted)
    assert baseline["chronology_observations"]["claim"] == converted["chronology_observations"]["claim"]
    assert [edge["role"] for edge in converted["dependency_edges"]] == [
        edge["role"] for edge in reversed(baseline["dependency_edges"][:4])
    ]
    assert all(baseline_support[role] == support[role] for role in ("coupled-physics", "fossil-observations"))
    assert all(baseline_support[role] != support[role] for role in ("dated-chronology", "historical-identification"))
    assert baseline["uncertainties"]["chronology"]["source_digest"] != converted["uncertainties"]["chronology"]["source_digest"]

    raw_root, changed_root = tmp_path / "duplicate-edges", tmp_path / "reversed-equivalent"
    before = _replay_with_dependency_audit(raw_root, compiler, baseline, original, 8, monkeypatch)
    after = _replay_with_dependency_audit(changed_root, compiler, converted, replacement, 4, monkeypatch)
    assert before is not None and after is not None
    for path in ("source.json", "request.json", "observation.json"):
        assert _sha256((raw_root / path).read_bytes()) != _sha256((changed_root / path).read_bytes())
    assert _json_bytes(baseline["coupled_physics"]) == (changed_root / "physics.json").read_bytes()
    assert before["branch_digests"] == baseline_support and after["branch_digests"] == support
    for report, observation in ((before, original), (after, replacement)):
        climate = report["climate_proxy"]
        assert climate["content_digests"] == [_sha256(observation), _digest(json.loads(observation))]
        assert climate["observed_model_interval"] == _band("37/5", "38/5")
        assert climate["age"] == ["1/4", "1/4"]
        assert report["status"] == "OPEN" and report["study_sampling"] == "synthetic"
        assert report["retained_worlds"] == ["preservation-shift"]
        assert report["shared_error_groups"] == ["numerical/v1", "closure/v1", "shared-calibration/v1",
                                                 "sampling/v1", "structural/v1"]
        assert "discriminator_bounds_over_propagated_forcing_domain" in report["unmet_obligations"]
        assert report["requested_eligible"] is False and not any(report["eligible_scopes"].values())

    # The data and support identities differ. Only those identities can be
    # projected out. Compare every scientific field, including forcing,
    # uncertainty groups, world support, and the propagated target bounds.
    def meanings(report):
        result = deepcopy(report)
        del result["branch_digests"]
        del result["climate_proxy"]["content_digests"]
        for row in result["acquisitions"]:
            if row["role"] == "climate-proxy":
                del row["content_digests"]
        return result

    assert meanings(before) == meanings(after)
