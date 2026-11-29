import json
import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.budget import Budget
from geolean.core.codec import canonical, raw_digest
from geolean.core.lean_audit import audit
from geolean.core import scientific_chain_native as native


FIXTURES = Path(__file__).parent / "fixtures" / "w48_scientific_chain"
INPUT_THEOREMS = (
    "ScientificChainInput.originalsAndReplaySoundness",
    "ScientificChainInput.coupledPhysicsFromOriginals",
    "ScientificChainInput.datedChronologyFromOriginals",
    "ScientificChainInput.fossilObservationsFromOriginals",
    "ScientificChainInput.historicalIdentificationFromOriginals",
)


def descriptor(original):
    return {
        "format": "scicert-bounded-acquisition-content/0.1",
        "sha256": raw_digest(original),
        "bytes": len(original),
        "representation": "measurement-record-json/v1",
    }


@pytest.fixture
def point_inputs():
    original = (FIXTURES / "climate-point-observation.json").read_bytes()
    measurement = json.loads(original)
    source = json.loads((FIXTURES / "source.json").read_bytes())
    source["climate_proxy"] = {
        "support": measurement["support"],
        "time_unit": "s",
        "reading_unit": measurement["unit"],
        "model_unit": {**measurement["unit"], "scale": "2/1", "offset": "1/1"},
        "acquisition_attachment": descriptor(original),
    }
    return source, measurement, original


def test_preimage_roster_retains_original_and_canonical_proxy_bytes(point_inputs):
    source, measurement, original = point_inputs
    selected = {raw_digest(original): original}
    manifest = canonical(source)
    request = canonical({**json.loads((FIXTURES / "request.json").read_bytes()), "source": raw_digest(manifest)})
    physics = (FIXTURES / "physics.json").read_bytes()
    selected_pins = {"source": raw_digest(manifest), "request": raw_digest(request), "physics": raw_digest(physics)}
    rendered, _ = native.render_source(manifest, request, physics, selected, selected_pins, budget=Budget())
    assert raw_digest(original) != raw_digest(canonical(measurement))
    assert f'"{raw_digest(original)}"' in rendered
    assert f'"{raw_digest(canonical(measurement))}"' in rendered


@pytest.fixture
def kernel_report(tmp_path):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    def run(source, attachments, *, refusal=False, measurement_binding=None, acquisitions_only=False):
        request = json.loads((FIXTURES / "request.json").read_bytes())
        request["source"] = raw_digest(source)
        if measurement_binding is not None:
            request["measurement_binding"] = measurement_binding
        request = canonical(request)
        physics = (FIXTURES / "physics.json").read_bytes()
        pins = {"source": raw_digest(source), "request": raw_digest(request), "physics": raw_digest(physics)}
        rendered, _ = native.render_source(source, request, physics, attachments, pins,
                                           budget=Budget(), refusal=refusal)
        if acquisitions_only:
            rendered += """
open ScientificChainInput GeoLean.Proof.ScientificChainMeasurements in
#eval IO.println ("GEOLEAN_ACQUISITIONS=" ++ toString
  ((replay? hashBytes wireLimits 4096 attachments
    ⟨false, "withheld-physical-proxy", "physical-proxy/v1", "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
     1/4, 15/2, 1/10, 0, 1/2, false⟩ sourceValue).isSome))
"""
        generated = tmp_path / "Point.lean"
        generated.write_text(rendered)
        completed = subprocess.run([compiler, generated], capture_output=True, text=True, timeout=90)
        assert completed.returncode == 0, completed.stdout + completed.stderr
        audits = audit(completed.stdout, INPUT_THEOREMS)
        assert all(check["passed"] for check in audits.values()), audits
        if acquisitions_only:
            receipt = next(line for line in completed.stdout.splitlines() if line.startswith("GEOLEAN_ACQUISITIONS="))
            return receipt == "GEOLEAN_ACQUISITIONS=true"
        matches = native._REPORT_LINE.findall(completed.stdout)
        assert len(matches) == 1, completed.stdout
        return json.loads(matches[0])

    return run


def test_checked_point_retains_legacy_projection_and_exact_interval(kernel_report, point_inputs):
    source, measurement, original = point_inputs
    legacy = kernel_report((FIXTURES / "source.json").read_bytes(), {})
    pin = raw_digest(original)
    report = kernel_report(canonical(source), {pin: original})
    identity = {
        "record_id": "withheld-physical-proxy",
        "partition": "withheld",
        "content_digests": [pin, raw_digest(canonical(measurement))],
    }
    assert report.pop("climate_proxy") == {
        **identity,
        "support": "controlled-observation-site",
        "time_unit": "s",
        "time_datum": "sha256:" + "b" * 64,
        "age": ["1/4", "1/4"],
        "observed_model_interval": {"lower": "37/5", "upper": "38/5"},
    }
    assert report["acquisitions"].pop() == {"role": "climate-proxy", **identity, "measurement_replayed": True}
    assert report == legacy


@pytest.mark.parametrize(("field", "replacement"), [
    ("channel", "different-withheld-proxy"), ("quantity", "different-proxy/v1"), ("support", "another-site"),
    ("time_datum", "sha256:" + "e" * 64), ("age", ["0/1", "0/1"]), ("absolute_error", "6/5"), ("value", "16/1"),
])
def test_original_measurement_cannot_change_under_rebound_raw_pin(kernel_report, point_inputs, field, replacement):
    source, measurement, _ = point_inputs
    measurement[field] = replacement
    changed = canonical(measurement)
    source["climate_proxy"]["acquisition_attachment"] = descriptor(changed)
    assert kernel_report(canonical(source), {raw_digest(changed): changed}, refusal=True) is None


def test_point_route_refuses_windows_and_extra_originals(kernel_report, point_inputs):
    source, _, original = point_inputs
    attached = {raw_digest(original): original}
    extra = b"unselected original"
    assert kernel_report(canonical(source), {**attached, raw_digest(extra): extra}, refusal=True) is None
    source["climate_proxy"]["age_window"] = ["1/4", "1/4"]
    assert kernel_report(canonical(source), attached, refusal=True) is None


def test_explicit_proxy_requirement_refuses_a_legacy_source(kernel_report):
    legacy = (FIXTURES / "source.json").read_bytes()
    selected = "all-dated-fossil-and-climate-proxy-records/v1"
    assert kernel_report(legacy, {}, refusal=True, measurement_binding=selected) is None


def test_point_acquisition_rejects_raw_and_canonical_aliases(kernel_report, point_inputs):
    source, measurement, original = point_inputs
    attached = {raw_digest(original): original}
    assert kernel_report(canonical(source), attached, acquisitions_only=True)
    controls = source["chronology_observations"]["dated_controls"]
    calibration = next(row for row in controls if row["partition"] == "calibration")
    calibration["acquisition_attachment"] = {**descriptor(original), "representation": "raw-bytes/v1"}
    assert not kernel_report(canonical(source), attached, acquisitions_only=True)
    del calibration["acquisition_attachment"]

    withheld = next(row for row in controls if row["partition"] == "withheld")
    reencoded = canonical(measurement)
    withheld["acquisition_attachment"] = {**descriptor(reencoded), "representation": "canonical-json/v1"}
    assert not kernel_report(canonical(source), {**attached, raw_digest(reencoded): reencoded}, acquisitions_only=True)
