#!/usr/bin/env python3
"""Stage the selected SciCert River R01 originals and an original-byte Lean replay."""

import argparse
import os
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools.prepare_scicert_oil_r02_publication import _read_file


_ROLE_FORMATS = {
    "request": "scicert-river-r01-initiation-request/1",
    "chart": "scicert-river-r01-antecedent-drainage/1",
    "model": "scicert-river-r01-stream-power-criterion/1",
    "forcing": "scicert-river-r01-runoff-enclosure/1",
    "report": "scicert-river-r01-initiation-comparison/1",
}
_ROLES = (*_ROLE_FORMATS, "formal_request", "producer")
_INTERFACE = "PILOT-RIVER_FORMATION-R01"
_PREFIX = "GeoLean.RiverFormation.R01.InitiationOriginals"
_NAMESPACE = "GeoLean.RiverFormation.R01.SelectedInitiation"
_METHOD = "GeoLean.RiverFormation.R01.InitiationHorizon"
_AUDITS = (
    f"{_PREFIX}.Checked.inputByteMeaning",
    f"{_PREFIX}.Checked.reportByteMeaning",
    f"{_PREFIX}.Checked.reportedTargetSound",
    f"{_NAMESPACE}.originalAccepted",
    f"{_NAMESPACE}.originalComparison",
)
_PRODUCER = "examples/pilots/river_formation/delivery/initiation_r01.py"
_PATHS = {**{role: role + ".json" for role in _ROLE_FORMATS},
          "formal_request": "formal-request.json", "producer": "producer.py"}
_DRIVER = "RiverR01SelectedInitiation.lean"
_LIMITS = Limits(bytes=4 * 1024 * 1024)
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_CODE = "RIVER_R01_REPLAY_PREPARATION"


def _render(pins):
    documents = "\n  ".join(f'{role} := original "{pins[role]}" (include_str "{_PATHS[role]}")'
                            for role in _ROLE_FORMATS)
    selected = ", ".join(f'"{pins[role]}"' for role in _ROLE_FORMATS)
    audits = "\n".join(f"#print axioms {name}" for name in _AUDITS)
    return f'''import {_METHOD}

namespace {_NAMESPACE}
open {_PREFIX}

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def original (digest text : String) : Original := ⟨digest, text.toUTF8.data.toList⟩

def selected : List String := [{selected}]

def documents : Documents := {{
  {documents}
}}

private def accepted {{α : Type}} (result : Except Failure α) : Bool := match result with
  | .ok _ => true
  | .error _ => false

private def valueOfCheck {{α : Type}} (result : Except Failure α) (valid : accepted result = true) : α :=
  match result with
  | .ok value => value
  | .error _ => by cases valid

theorem originalAccepted : accepted (check selected documents {{}}) = true := by decide +kernel

def checked : Checked selected documents {{}} :=
  valueOfCheck (check selected documents {{}}) originalAccepted

theorem originalComparison : reopen documents {{}} >>= recompute = some checked.report :=
  checked.recomputedOriginal

end {_NAMESPACE}

{audits}
'''.encode("utf-8")


def prepare(originals, pins):
    """Bind exact transport bytes and generate a driver for the conditional comparison."""
    require(set(originals) == set(pins) == set(_ROLES), _CODE + "_ROLES")
    require(all(type(pin) is str and _PIN.fullmatch(pin) for pin in pins.values())
            and len(set(pins.values())) == len(_ROLES), _CODE + "_PINS")
    for role, raw in originals.items():
        require(type(raw) is bytes and 0 < len(raw) <= _LIMITS.bytes and raw_digest(raw) == pins[role],
                _CODE + "_ORIGINAL", role)

    proof = decode(originals["formal_request"], _LIMITS)
    expected = {"format": "scicert-formal-proof-request/1", "task_id": "PROOF-REQUEST-" + _INTERFACE,
                "case": "RIVER_FORMATION", "regime_cell": "channel_initiation_and_no_change_controls",
                "interface": _INTERFACE, "requested_handoff": "GL-" + _INTERFACE + "-HANDOFF",
                "wire_formats": {"request": _ROLE_FORMATS["request"], "chart": _ROLE_FORMATS["chart"],
                                 "criterion": _ROLE_FORMATS["model"], "forcing": _ROLE_FORMATS["forcing"],
                                 "result": _ROLE_FORMATS["report"]}}
    require(type(proof) is dict and all(proof.get(key) == value for key, value in expected.items()),
            _CODE + "_FORMAL_REQUEST")
    builder = proof.get("source_builder")
    require(type(builder) is dict and builder.get("declaration") == _PRODUCER[:-3].replace("/", ".") + ".prepare_initiation"
            and type(builder.get("source")) is dict, _CODE + "_PRODUCER")
    producer = builder["source"]
    require((producer.get("path"), producer.get("sha256"), producer.get("bytes")) ==
            (_PRODUCER, pins["producer"], len(originals["producer"])), _CODE + "_PRODUCER")

    driver = _render(pins)
    receipt = {
        "format": "geolean-river-r01-replay-preparation/1",
        "binding_task": "GL-" + _INTERFACE + "-BIND-REQUEST",
        "scope": "conditional-finite-initiation-criterion",
        "originals": {role: {"path": _PATHS[role], "sha256": pins[role], "bytes": len(originals[role])}
                      for role in _ROLES},
        "driver": {"path": _DRIVER, "sha256": raw_digest(driver), "bytes": len(driver)},
        "named_audits": list(_AUDITS),
        "kernel_replayed": False,
        "candidate_binding_established": False,
    }
    return {**{_PATHS[role]: originals[role] for role in _ROLES}, _DRIVER: driver,
            "preparation.json": canonical(receipt, _LIMITS) + b"\n"}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    for role in _ROLES:
        parser.add_argument("--" + role.replace("_", "-") + "-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        directory = os.open(args.inputs, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
        try:
            materials = prepare({role: _read_file(directory, _PATHS[role], _LIMITS.bytes) for role in _ROLES},
                                {role: getattr(args, role + "_sha256") for role in _ROLES})
        finally:
            os.close(directory)
        require(not args.output.resolve().is_relative_to(args.inputs.resolve()), _CODE + "_OUTPUT")
        args.output.mkdir()
        with TemporaryDirectory(dir=args.output, prefix=".staging-") as temporary:
            for name, raw in materials.items():
                (Path(temporary) / name).write_bytes(raw)
            for name in materials:
                (Path(temporary) / name).replace(args.output / name)
    except (OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print((args.output / "preparation.json").read_text().strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
