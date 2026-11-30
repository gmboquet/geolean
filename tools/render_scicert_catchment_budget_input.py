#!/usr/bin/env python3
"""Stage a pinned GC038 development reference for the original-byte proof."""

import argparse
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document
from tools.approved_publication_replay import read_original


MODULE = "GeoLean.Language.V1.CatchmentBudgetOriginals"
NAMESPACE = "GC038CatchmentBudgetInput"
DECLARATION = NAMESPACE + ".originalWaterAssessment"
_LIMITS = Limits(bytes=128 * 1024, depth=16, nodes=16_384, string_chars=1024)
_CODE = "GC038_CATCHMENT_BUDGET"
_OUTLET = "(.compared 20 18 22 (-2) 2 true)"
_STORAGE_112 = "(.compared 112 111 114 (-2) 1 true)"
_STORAGE_115 = "(.compared 115 111 114 1 4 false)"
_UNADJUSTED = "(.unadjusted 112 (-3) true)"
_EXPECTED = {
    "zero-residual-and-held-volume": f'.assessed (.unadjusted 112 0 true) (.compared {_STORAGE_112} {_OUTLET})',
    "signed-unadjusted-residual": f'.assessed {_UNADJUSTED} (.compared {_STORAGE_115} {_OUTLET})',
    "one-sensor-gap-not-a-zero": f'.assessed {_UNADJUSTED} (.compared .sensorGap {_OUTLET})',
    "missing-original-withdrawals": f'.assessed (.missingFluxes ["withdrawals"]) (.compared {_STORAGE_115} {_OUTLET})',
    "changed-operating-condition": f'.assessed {_UNADJUSTED} .changedCondition',
}


def render(raw, pin, case):
    require(raw_digest(raw) == pin and case in _EXPECTED, _CODE + "_SELECTION")
    original = render_document("original", raw, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    return f'''import {WIRE_MODULE}
import {MODULE}
namespace {NAMESPACE}
open {MODULE}
{original}
def expected : Outcome := {_EXPECTED[case]}

theorem originalWaterAssessment :
    GeoLean.Wire.Grammar.ByteDocument originalBytes originalValue ∧
    assess originalValue = some expected := by
  exact ⟨originalValid, by decide +kernel⟩

#print axioms originalWaterAssessment
end {NAMESPACE}
'''.encode("utf-8")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--original", type=Path, required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--case", choices=sorted(_EXPECTED), required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        raw = read_original(args.original.absolute(), _LIMITS.bytes, _CODE)
        proof = render(raw, args.sha256, args.case)
        with args.output.open("xb") as output:
            output.write(proof)
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
