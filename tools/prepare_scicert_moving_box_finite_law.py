#!/usr/bin/env python3
"""Stage a GeoLean finite-law obligation from the exact adopted DF04 publication."""

import argparse
from fractions import Fraction
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


MANIFEST = "moving-box-ensemble-proof-inputs.json"
FORMAT = "geolean-df04-moving-box-finite-law-preparation/1"
METHOD = "GeoLean.Statistics.MovingBoxFiniteLaw"
DECLARATIONS = (
    "GeoLean.DF04MovingBoxSelected.selected_originals",
    "GeoLean.DF04MovingBoxSelected.nominal_enclosure",
    METHOD + ".Accepted.event_mass_enclosed",
)
LIMITS = Limits(bytes=16 * 1024 * 1024, nodes=400_000)
_CODE = "DF04_MOVING_BOX_ORIGINAL"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_RATIONAL = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), _CODE + code)
    return value


def _read(path, limit):
    require(path.is_file() and path.resolve(strict=True) == path, _CODE + "_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    require(0 < len(raw) <= limit, _CODE + "_LENGTH", str(path))
    return raw


def _rational(text):
    bits = LIMITS.input_integer_bits
    require(type(text) is str and len(text) <= 2 * (bits * 30103 // 100000 + 2)
            and _RATIONAL.fullmatch(text) is not None, _CODE + "_ENCLOSURE")
    result = Fraction(text)
    require(f"{result.numerator}/{result.denominator}" == text
            and max(result.numerator.bit_length(), result.denominator.bit_length()) <= bits, _CODE + "_ENCLOSURE")
    return result


def _source(publication, request, originals, enclosure):
    lower, upper = (_rational(enclosure[key]) for key in ("lower", "upper"))
    require(0 <= lower <= upper <= 1, _CODE + "_ENCLOSURE")
    entries = ",\n".join(
        f'  ("{pin}", GeoLean.Language.V1.Parser.utf8Bytes (include_str "originals/{pin[7:]}"))'
        for pin in sorted(originals)
    )
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace GeoLean.DF04MovingBoxSelected
open {METHOD}

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def originals : List (String × Bytes) := [
{entries}
]

private def retainedDigest (bytes : Bytes) : String :=
  ((originals.find? fun entry => entry.2 == bytes).map Prod.fst).getD ""

private def resolve (pin : String) : Option Bytes := originals.lookup pin

def checked := check ({{bytes := {LIMITS.bytes}, nodes := {LIMITS.nodes}}} : GeoLean.Wire.Limits)
  {LIMITS.input_integer_bits} retainedDigest resolve "{publication}" "{request}"

theorem selected_originals : checked.isSome = true := by decide +kernel

theorem nominal_enclosure : checked.map (fun accepted => accepted.study.enclosure) =
    some (({lower.numerator} : ℚ) / {lower.denominator}, ({upper.numerator} : ℚ) / {upper.denominator}) := by
  decide +kernel

#print axioms selected_originals
#print axioms nominal_enclosure
#print axioms {METHOD}.Accepted.event_mass_enclosed
end GeoLean.DF04MovingBoxSelected
'''.encode("utf-8")


def prepare(publication_raw, *, expected_publication, expected_request, expected_checker, expected_registry, original):
    """Verify every selected byte and render a source whose claims require kernel replay."""
    require(all(map(_pin, (expected_publication, expected_request, expected_checker, expected_registry)))
            and raw_digest(publication_raw) == expected_publication, _CODE + "_PUBLICATION_PIN")
    manifest = _fields(decode(publication_raw, LIMITS),
                       ("format", "ensemble_manifest_sha256", "proof_request_sha256", "files", "kernel_checked"),
                       "_PUBLICATION")
    require(manifest["format"] == "scicert-moving-box-ensemble-proof-inputs/1"
            and manifest["proof_request_sha256"] == expected_request and manifest["kernel_checked"] is False
            and canonical(manifest, LIMITS) == publication_raw, _CODE + "_PUBLICATION")
    files = manifest["files"]
    ensemble = manifest["ensemble_manifest_sha256"]
    require(type(files) is dict and 0 < len(files) <= LIMITS.objects
            and expected_publication not in files and _pin(ensemble) and ensemble != expected_request
            and {ensemble, expected_request} <= files.keys(), _CODE + "_INVENTORY")
    original_bytes = {}
    remaining = LIMITS.bytes - len(publication_raw)
    for pin, ref in files.items():
        _fields(ref, ("path", "sha256", "bytes"), "_REFERENCE")
        size = ref["bytes"]
        require(_pin(pin) and (ref["sha256"], ref["path"]) == (pin, "objects/" + pin[7:])
                and type(size) is int and 0 < size <= remaining, _CODE + "_REFERENCE")
        raw = original(pin, size)
        require(type(raw) is bytes and len(raw) == size and raw_digest(raw) == pin, _CODE + "_FILE_DIGEST", pin)
        raw.decode("utf-8", errors="strict")
        original_bytes[pin] = raw
        remaining -= size
    candidate = {"checker_build": expected_checker, "registry_digest": expected_registry}
    request = decode(original_bytes[expected_request], LIMITS)
    require(type(request) is dict and request.get("format") == "scicert-moving-box-ensemble-proof-request/1"
            and request.get("candidate") == candidate and request.get("ensemble_manifest_sha256") == ensemble,
            _CODE + "_REQUEST")
    enclosure = _fields(request.get("nominal_event_probability_enclosure"), ("lower", "upper"), "_ENCLOSURE")
    original_bytes[expected_publication] = publication_raw
    source = _source(expected_publication, expected_request, original_bytes, enclosure)
    report = {
        "format": FORMAT, "status": "CONDITIONAL_FINITE_LAW_SOURCE_PREPARED", "method": METHOD,
        "producer_task": "GL-W43-LANG01-HANDOFF", "statistical_scope": "GL-W44-LANG01",
        "native_claims": list(DECLARATIONS), "publication_sha256": expected_publication,
        "proof_request_sha256": expected_request, "ensemble_manifest_sha256": ensemble, "candidate": candidate,
        "proof_source_sha256": raw_digest(source), "event_target": request.get("event_target"),
        "nominal_event_probability_enclosure": enclosure,
        "originals": {pin: len(raw) for pin, raw in original_bytes.items()},
        "kernel_checked": False, "same_case_solver_qoi_validated": False,
        "statistical_independence_established": False, "empirical_qualification_established": False,
    }
    return report, source, original_bytes


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    for name in ("publication", "proof-request", "checker", "registry"):
        parser.add_argument(f"--{name}-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        publication = args.publication.absolute()
        originals = publication.parent / "objects"
        require(publication.name == MANIFEST and originals.is_dir()
                and originals.resolve(strict=True) == originals, _CODE + "_PATH")
        report, source, raw_by_pin = prepare(
            _read(publication, LIMITS.bytes), expected_publication=args.publication_sha256,
            expected_request=args.proof_request_sha256, expected_checker=args.checker_sha256,
            expected_registry=args.registry_sha256, original=lambda pin, size: _read(originals / pin[7:], size),
        )
        require({path.name for path in originals.iterdir()}
                == {pin[7:] for pin in raw_by_pin if pin != args.publication_sha256}, _CODE + "_INVENTORY")
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-df04-", dir=output.parent) as temp:
            stage = Path(temp) / "proof"
            (stage / "originals").mkdir(parents=True)
            for pin, raw in raw_by_pin.items():
                (stage / "originals" / pin[7:]).write_bytes(raw)
            (stage / "DF04MovingBoxSelected.lean").write_bytes(source)
            report_raw = canonical(report, LIMITS)
            (stage / "preparation.json").write_bytes(report_raw)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(report_raw))
    except (ArithmeticError, KeyError, OSError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
