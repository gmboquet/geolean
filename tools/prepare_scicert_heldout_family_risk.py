#!/usr/bin/env python3
"""Stage an owned proof of the frozen SciCert family-risk projection."""

import argparse
from fractions import Fraction
import json
from math import comb
import os
from pathlib import Path
import re
import stat
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


MANIFEST = "w52-heldout-family-risk-proof-inputs.json"
PUBLICATION = "scicert-w52-heldout-family-risk-proof-inputs/1"
REQUEST = "geolean-w52-heldout-family-risk-request/1"
PREPARATION = "geolean-w52-heldout-family-risk-preparation/1"
PROOF_SOURCE = "HeldoutFamilyRisk.lean"
METHOD = "GeoLean.Validation.HeldoutFamilyRisk"
NAMESPACE = "GeoLean.SciCertHeldoutFamilyRisk"
DECLARATIONS = (
    METHOD + ".replay_original_projection",
    METHOD + ".replay_original_conditional_tail_bound",
    NAMESPACE + ".exact_original_projection",
)
WIRE_LIMITS = {"bytes": 32768, "depth": 8, "nodes": 2048, "stringChars": 128}
_LIMITS = Limits(bytes=WIRE_LIMITS["bytes"], depth=WIRE_LIMITS["depth"],
                 nodes=WIRE_LIMITS["nodes"], string_chars=WIRE_LIMITS["stringChars"])
_MANIFEST_LIMIT = 8192
_MAX_FAMILIES = 256
_FAILURE_EVENT = "any-registered-candidate-observation-not-enclosed"
_CANDIDATE = {"source_digest", "build_digest", "registry_digest"}
_CASES = {"GC008", "GC033", "GC035", "GC051", "GC064"}
_CHAIN = ("study_sha256", "adoption_sha256", "confirmation_sha256", "comparison_result_sha256")
_IDENTITY = ("comparison_sha256", "candidate_model_sha256", "law_sha256")
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_PROBABILITY = re.compile(r"[1-9][0-9]{0,9}/[1-9][0-9]{0,9}")
_CODE = "W52_HELDOUT_FAMILY_RISK_ORIGINAL"
_FILE_IDENTITY = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, fields, suffix):
    require(type(value) is dict and value.keys() == set(fields), _CODE + suffix)
    return value


def _probability(text):
    require(type(text) is str and _PROBABILITY.fullmatch(text) is not None, _CODE + "_PROBABILITY")
    value = Fraction(text)
    require(0 < value < 1 and _format_rational(value) == text
            and max(value.numerator.bit_length(), value.denominator.bit_length()) <= 32,
            _CODE + "_PROBABILITY")
    return value


def _format_rational(value):
    return f"{value.numerator}/{value.denominator}"


def _read(directory, name, limit):
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK
    with os.fdopen(os.open(name, flags, dir_fd=directory), "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1
                and 0 < before.st_size <= limit, _CODE + "_FILE", name)
        raw = stream.read(limit + 1)
        after = os.stat(name, follow_symlinks=False, dir_fd=directory)
        require(len(raw) == before.st_size
                and all(getattr(before, field) == getattr(after, field) for field in _FILE_IDENTITY),
                _CODE + "_FILE", name)
    return raw


def _projection(request, failure_bound, alpha):
    families = request["families"]
    n = request["fixed_family_count"]
    enclosed = [family["family_sha256"] for family in families if family["candidate_enclosed"]]
    conservative = [family["family_sha256"] for family in families if not family["candidate_enclosed"]]
    successes = len(enclosed)
    boundary = 1 - failure_bound
    success, total = boundary.numerator, boundary.denominator
    failure = total - success
    tail = Fraction(sum(comb(n, k) * success**k * failure**(n - k)
                        for k in range(successes, n + 1)), total**n)
    return {
        "fixed_family_count": n, "candidate_success_count": successes,
        "enclosed_families": enclosed, "conservative_failure_families": conservative,
        "boundary_upper_tail": _format_rational(tail), "threshold_supported": tail <= alpha,
    }


def _source(pin, request, projection):
    def string(value):
        return json.dumps(value, ensure_ascii=True)

    def roster(identities):
        return "[" + ",\n    ".join(map(string, identities)) + "]"

    fields = ", ".join(f"{name} := {value}" for name, value in WIRE_LIMITS.items())
    comparison, candidate, law = (string(request[key]) for key in _IDENTITY)
    families = ",\n  ".join(
        f'⟨{string(row["family_sha256"])}, {str(row["candidate_enclosed"]).lower()}⟩'
        for row in request["families"]
    )
    failure, alpha = (request[name].replace("/", " / ") for name in
                      ("maximum_failure_probability", "type_i_error"))
    tail = projection["boundary_upper_tail"].replace("/", " / ")
    supported = str(projection["threshold_supported"]).lower()
    audits = "\n".join(f"#print axioms {declaration}" for declaration in DECLARATIONS)
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace {NAMESPACE}
open {METHOD}
open GeoLean.Validation.AssemblageObservation

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

private def original := (include_str "objects/{pin[7:]}").toUTF8.data.toList
private def limits : Wire.Limits := {{ {fields} }}
private def request : Request :=
  ⟨{string(request["case"])}, {comparison}, {candidate}, {law},
    ⟨{request["fixed_family_count"]}, {failure}, {alpha}⟩, [
  {families}
  ]⟩

private theorem decoded : Wire.Fields.decodeBytes decodeRequest original limits = some request := by
  decide +kernel

private theorem valid : request.Valid :=
  request.valid_of_orderedDigests (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def checked : Checked original limits := ⟨request, decoded, valid⟩

def admitted := replay original limits

private theorem admitted_exact : admitted = some checked := replay_eq_some checked

private def expected : Projection :=
  ⟨{projection["fixed_family_count"]}, {projection["candidate_success_count"]},
    {roster(projection["enclosed_families"])},
    {roster(projection["conservative_failure_families"])},
    ({tail}), {supported}⟩

theorem exact_original_projection : admitted.map (fun selected => selected.request.project) = some expected := by
  rw [admitted_exact]
  change some request.project = some expected
  apply congrArg some
  simp only [Request.project, upperTail, upperTailAtMost, ← upperTailNumeratorFactorial_eq]
  decide +kernel

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def prepare(publication_raw, *, expected_publication, expected_request, expected_case, expected_candidate, original):
    """Check selected byte identities and generate a bounded, verifier-owned Lean source."""
    candidate = _fields(expected_candidate, _CANDIDATE, "_CANDIDATE")
    require(all(map(_pin, (expected_publication, expected_request, *candidate.values())))
            and type(expected_case) is str and expected_case in _CASES
            and type(publication_raw) is bytes and 0 < len(publication_raw) <= _MANIFEST_LIMIT
            and raw_digest(publication_raw) == expected_publication and expected_publication != expected_request,
            _CODE + "_PIN")
    manifest = _fields(decode(publication_raw, _LIMITS), (
        "format", "status", "case", "candidate", *_CHAIN, "proof_request_sha256", "files",
        "kernel_checked", "population_risk_established",
    ), "_MANIFEST")
    require(canonical(manifest, _LIMITS) == publication_raw
            and (manifest["format"], manifest["status"], manifest["case"], manifest["candidate"],
                 manifest["proof_request_sha256"])
            == (PUBLICATION, "CONDITIONAL_PROJECTION_PREPARED", expected_case, candidate, expected_request)
            and all(_pin(manifest[key]) for key in _CHAIN)
            and manifest["kernel_checked"] is False and manifest["population_risk_established"] is False,
            _CODE + "_MANIFEST")
    files = _fields(manifest["files"], (expected_request,), "_INVENTORY")
    ref = _fields(files[expected_request], ("bytes", "path", "sha256"), "_REFERENCE")
    size = ref["bytes"]
    require((ref["path"], ref["sha256"]) == ("objects/" + expected_request[7:], expected_request)
            and type(size) is int and 0 < size <= _LIMITS.bytes, _CODE + "_REFERENCE")
    raw = original(expected_request, size)
    require(type(raw) is bytes and len(raw) == size and raw_digest(raw) == expected_request, _CODE + "_REQUEST_PIN")
    request = _fields(decode(raw, _LIMITS), (
        "format", "case", *_IDENTITY, "fixed_family_count", "failure_event",
        "maximum_failure_probability", "type_i_error", "families",
    ), "_REQUEST")
    require(canonical(request, _LIMITS) == raw and request["format"] == REQUEST and request["case"] == expected_case
            and request["failure_event"] == _FAILURE_EVENT and all(_pin(request[key]) for key in _IDENTITY),
            _CODE + "_REQUEST")
    n, families = request["fixed_family_count"], request["families"]
    require(type(n) is int and 1 <= n <= _MAX_FAMILIES and type(families) is list and len(families) == n,
            _CODE + "_ROSTER")
    for family in families:
        _fields(family, ("family_sha256", "candidate_enclosed"), "_ROSTER")
        require(_pin(family["family_sha256"]) and type(family["candidate_enclosed"]) is bool, _CODE + "_ROSTER")
    identities = [family["family_sha256"] for family in families]
    require(identities == sorted(set(identities)), _CODE + "_ROSTER")
    failure, alpha = (_probability(request[name]) for name in ("maximum_failure_probability", "type_i_error"))
    projection = _projection(request, failure, alpha)
    source = _source(expected_request, request, projection)
    report = {
        "format": PREPARATION, "status": "OWNED_PROOF_SOURCE_PREPARED", "scope": "CONDITIONAL_FIXED_SIZE_BINOMIAL_LAW",
        "method": METHOD, "native_claims": list(DECLARATIONS), "publication_sha256": expected_publication,
        "proof_request_sha256": expected_request, "owned_proof_source_sha256": raw_digest(source),
        "wire_limits": dict(WIRE_LIMITS), "candidate": candidate, "case": expected_case,
        **{key: manifest[key] for key in _CHAIN}, **{key: request[key] for key in _IDENTITY},
        "projection": projection, "kernel_checked": False, "population_risk_established": False,
    }
    return report, source, raw


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--case", required=True, choices=sorted(_CASES))
    for name in ("publication", "request", "candidate-source", "checker", "registry"):
        parser.add_argument(f"--{name}-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    descriptors = []
    try:
        require(args.publication.name == MANIFEST, _CODE + "_PATH")
        require(_pin(args.request_sha256), _CODE + "_PIN")
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
        package = os.open(args.publication.parent, flags)
        descriptors.append(package)
        objects = os.open("objects", flags, dir_fd=package)
        descriptors.append(objects)
        name = args.request_sha256[7:]
        require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == {name},
                _CODE + "_INVENTORY")
        manifest = _read(package, MANIFEST, _MANIFEST_LIMIT)
        report, source, original = prepare(
            manifest, expected_publication=args.publication_sha256, expected_request=args.request_sha256,
            expected_case=args.case, expected_candidate={
                "source_digest": args.candidate_source_sha256, "build_digest": args.checker_sha256,
                "registry_digest": args.registry_sha256,
            },
            original=lambda pin, size: _read(objects, pin[7:], size),
        )
        require(set(os.listdir(package)) == {MANIFEST, "objects"} and set(os.listdir(objects)) == {name},
                _CODE + "_INVENTORY")
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-w52-family-risk-", dir=output.parent) as scratch:
            stage = Path(scratch) / "prepared"
            (stage / "objects").mkdir(parents=True)
            (stage / "objects" / name).write_bytes(original)
            (stage / MANIFEST).write_bytes(manifest)
            (stage / PROOF_SOURCE).write_bytes(source)
            prepared = canonical(report)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (ArithmeticError, OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    finally:
        for descriptor in reversed(descriptors):
            os.close(descriptor)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
