#!/usr/bin/env python3
"""Stage the original GC038/EC031 input and registered typed result for Lean."""

import argparse
from pathlib import Path
import re
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document
from tools.approved_publication_replay import read_original


MODULE = "GeoLean.Language.V1.CatchmentUncertaintyOriginals"
NAMESPACE = "GC038CatchmentUncertaintyInput"
DECLARATION = NAMESPACE + ".originalSharedCalibrationAssessment"
_CODE = "GC038_CATCHMENT_UNCERTAINTY"
_LIMITS = Limits(bytes=128 * 1024, depth=30, nodes=32_768, string_chars=4096)
_SOURCE = Path("examples/scientific-language/earth/GC038")
_HANDOFF = Path("release/parallel-runs/PP10/earth-language/GC038")
_SELECTOR = "/value/fields/uncertainty"


def _selected_original(root, row, expected_path, selector):
    require(type(row) is dict and row.keys() == {"path", "bytes", "sha256", "selector"}
            and row["path"] == expected_path.as_posix() and row["selector"] == selector
            and type(row["bytes"]) is int and 0 < row["bytes"] <= _LIMITS.bytes, _CODE + "_ROLE")
    raw = read_original(root / expected_path, row["bytes"], _CODE + "_ORIGINAL")
    require(len(raw) == row["bytes"] and raw_digest(raw) == row["sha256"], _CODE + "_IDENTITY")
    return raw


def select(root, binding_pin, case):
    require(re.fullmatch(r"[a-z0-9-]+", case) is not None, _CODE + "_CASE")
    binding_raw = read_original(root / _HANDOFF / "EARTH-GC038-EC031-BIND.json", _LIMITS.bytes, _CODE + "_BINDING")
    require(raw_digest(binding_raw) == binding_pin, _CODE + "_BINDING")
    binding = decode(binding_raw, _LIMITS)
    require(binding["task_id"] == "EARTH-GC038-EC031-BIND" and binding["component"]["id"] == "GC038/EC031"
            and binding["binding"]["installed_binding"] == "ec031_water_uncertainty", _CODE + "_BINDING")
    _selected_original(root, binding["source"], _SOURCE / "budget_uncertainty.sci", "ec031_water_uncertainty")
    _selected_original(root, binding["dependency"], _SOURCE / "study.sci", "gc038_unadjusted_water_budget")
    path = _HANDOFF / "reference" / f"GC038-ec031-{case}.inputs.json"
    cases = [item for item in binding["reference_fixtures"] if item["input"]["path"] == path.as_posix()]
    require(len(cases) == 1 and cases[0]["expected_selector"] == _SELECTOR, _CODE + "_CASE")
    selected = cases[0]
    original = _selected_original(root, selected["input"], path, "/")
    return original, canonical(selected["expected_value"], _LIMITS)


def render(original, expected, *, reject=False):
    original_document = render_document("original", original, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    expected_document = render_document("expectedReport", expected, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    accepted = "false" if reject else "true"
    return f'''import {WIRE_MODULE}
import {MODULE}
set_option maxRecDepth 60000
set_option maxHeartbeats 25000000
namespace {NAMESPACE}
open {MODULE}
{original_document}
{expected_document}
theorem originalSharedCalibrationAssessment :
    GeoLean.Wire.Grammar.ByteDocument originalBytes originalValue ∧
    GeoLean.Wire.Grammar.ByteDocument expectedReportBytes expectedReportValue ∧
    agrees originalValue expectedReportValue = {accepted} := by
  exact ⟨originalValid, expectedReportValid, by decide +kernel⟩

#print axioms originalSharedCalibrationAssessment
end {NAMESPACE}
'''.encode("utf-8")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scicert-root", type=Path, required=True)
    parser.add_argument("--binding-sha256", required=True)
    parser.add_argument("--case", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        source = render(*select(args.scicert_root.resolve(strict=True), args.binding_sha256, args.case))
        with args.output.open("xb") as output:
            output.write(source)
    except (KeyError, OSError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
