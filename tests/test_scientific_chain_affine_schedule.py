"""Exercise the original-byte scientific-chain affine schedule checker."""

from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial
import os
from pathlib import Path
import subprocess

import pytest

from geolean.core.budget import Limits
from geolean.core import scientific_chain_native as native


_PHYSICS = Path(__file__).parent / "fixtures/w48_scientific_chain/physics.json"
_DOMAIN = b"scicert-core/0.2\x00"
_MODULE = "GeoLean.Dynamics.ScientificChainAffineSchedule"
_REPORT_PREFIX = "GEOLEAN_AFFINE_SCHEDULE="


def _json_bytes(document):
    return json.dumps(document, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def _sha256(raw):
    return "sha256:" + sha256(raw).hexdigest()


def _identity(document):
    return _sha256(_DOMAIN + _json_bytes(document))


def _bind_stage(stage, model_digest):
    state = {key: stage[key] for key in ("start", "end", "micro_steps", "slow_state", "fast_states")}
    stage["state_digest"] = _identity({"format": "scicert-multirate-state/0.1", **state})
    stage["stage_digest"] = _identity({
        "format": "scicert-multirate-stage/0.1", "model_digest": model_digest,
        "stage": {**state, "defect_bound": stage["defect_bound"], "roundoff_bound": stage["roundoff_bound"]},
    })


@pytest.fixture
def tight_affine_packet():
    physics = json.loads(_PHYSICS.read_bytes())
    physics["models"] = {
        "slow": {"self_rate": "0/1", "other_rate": "0/1", "offset": "0/1"},
        "fast": {"self_rate": "-1/16", "other_rate": "0/1", "offset": "1/4"},
    }
    physics["model_digest"] = _identity({
        "format": "scicert-multirate-model/0.1", "scheme": physics["scheme"], "models": physics["models"],
    })
    stage, = physics["stages"]
    stage.update(slow_state="0/1", fast_states=["0/1", "1/16", "127/1024"],
                 defect_bound="1/256", roundoff_bound="0/1")
    _bind_stage(stage, physics["model_digest"])
    return physics


def test_tight_schedule_preimages_match_independent_physics_digests(tight_affine_packet):
    stage, = tight_affine_packet["stages"]
    originals = native._physics_preimages(tight_affine_packet, Limits())
    assert len(originals) == 3 and all(raw.startswith(_DOMAIN) for raw in originals)
    assert list(map(_sha256, originals)) == [
        tight_affine_packet["model_digest"], stage["state_digest"], stage["stage_digest"],
    ]


def _render_schedule_cases(packets):
    preimages = dict.fromkeys(
        raw for packet in packets.values() for raw in native._physics_preimages(packet, Limits())
    )
    rendered = [
        f"import {_MODULE}\n",
        "open Lean GeoLean.Wire GeoLean.Wire.Fields GeoLean.Dynamics.ScientificChainAffineSchedule\n",
        *(native._byte_definition(f"physics{index}", _json_bytes(packet))
          for index, packet in enumerate(packets.values())),
        *(native._byte_definition(f"digestInput{index}", raw) for index, raw in enumerate(preimages)),
        "def digestTable : List (List UInt8 × String) := [\n",
        ",\n".join(f'  (digestInput{index}, "{_sha256(raw)}")' for index, raw in enumerate(preimages)),
        "]\n",
        """
def hashBytes (raw : List UInt8) : String :=
  ((digestTable.find? fun row => row.1 == raw).map Prod.snd).getD ""

def limits : Limits := ⟨1048576, 128, 2000000, 8192⟩

def rationalJson (value : ℚ) : Json := .str (toString value.num ++ "/" ++ toString value.den)

def checkedReadout (raw : List UInt8) : Json :=
  let decoded := (decodeBytes (decodeOriginal hashBytes limits 4096) raw limits).isSome
  let readout := match check hashBytes limits 4096 raw with
    | none => Json.null
    | some result => Json.mkObj [
        ("stage_count", toJson result.trace.length),
        ("fast_values", toJson (result.last.stage.fastPoints.map rationalJson)),
        ("final_time", rationalJson result.last.next.time),
        ("growth", rationalJson result.last.next.growth),
        ("error", rationalJson result.last.next.totalError),
        ("accuracy_met", toJson result.accuracyMet)]
  Json.mkObj [("decoded", toJson decoded), ("checked", readout)]
""",
        f'#eval IO.println ("{_REPORT_PREFIX}" ++ (Json.mkObj [',
        ",\n".join(f'  ("{name}", checkedReadout physics{index})' for index, name in enumerate(packets)),
        "]).compress)\n",
    ]
    return "".join(rendered)


def test_native_tight_schedule_checks_original_bytes_and_rejects_rebound_controls(tmp_path, tight_affine_packet):
    compiler = os.environ.get("GEOLEAN_SCIENTIFIC_CHAIN_TEST_LEAN")
    if compiler is None:
        pytest.skip("Point the scientific-chain test at Lean with prebuilt proof modules on LEAN_PATH")

    packets = {"tight": tight_affine_packet}
    for mutation in ("foreign-model", "foreign-stage", "foreign-state", "wrong-recurrence"):
        value = deepcopy(tight_affine_packet)
        stage, = value["stages"]
        if mutation == "foreign-model":
            value["model_digest"] = _sha256(b"foreign affine model")
            _bind_stage(stage, value["model_digest"])
        elif mutation == "foreign-stage":
            stage["stage_digest"] = _sha256(b"foreign affine stage")
        elif mutation == "foreign-state":
            stage["state_digest"] = _sha256(b"foreign affine state")
        else:
            stage["fast_states"][-1] = "1/8"
            _bind_stage(stage, value["model_digest"])
        packets[mutation] = value

    generated = tmp_path / "AffineSchedule.lean"
    generated.write_text(_render_schedule_cases(packets), encoding="utf-8")
    completed = subprocess.run([compiler, generated], capture_output=True, text=True, timeout=90)
    assert completed.returncode == 0, completed.stdout + completed.stderr
    lines = [line.removeprefix(_REPORT_PREFIX) for line in completed.stdout.splitlines()
             if line.startswith(_REPORT_PREFIX)]
    assert len(lines) == 1, completed.stdout
    reports = json.loads(lines[0])
    assert set(reports) == packets.keys()

    # The 1/16 Lipschitz rate acts over a half-second stage. The sole
    # error contribution is the declared defect times the integrated growth.
    argument = Fraction(1, 32)
    degree = tight_affine_packet["gronwall"]["series_degree"]
    growth = sum(argument ** k / factorial(k) for k in range(degree + 1))
    growth += argument ** (degree + 1) / factorial(degree + 1) / (1 - argument / (degree + 2))
    error = (growth - 1) / 16
    assert reports["tight"] == {"decoded": True, "checked": {
        "stage_count": 1, "fast_values": ["0/1", "1/16", "127/1024"], "final_time": "1/2",
        "growth": f"{growth.numerator}/{growth.denominator}",
        "error": f"{error.numerator}/{error.denominator}",
        "accuracy_met": True,
    }}
    for mutation in ("foreign-model", "foreign-stage", "foreign-state"):
        assert reports[mutation] == {"decoded": False, "checked": None}
    assert reports["wrong-recurrence"] == {"decoded": True, "checked": None}
