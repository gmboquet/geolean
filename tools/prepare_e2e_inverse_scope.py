#!/usr/bin/env python3
"""Materialize the isolated development controls for the shared-age inverse replay."""

import argparse
from pathlib import Path

from replay_e2e_inverse_inputs import ROOT, inputs_and_proof


def prepare(destination: Path) -> None:
    documents, source = inputs_and_proof()
    observation, end, resolver = source.partition("end ControlledObservationInput\n")
    if not end:
        raise RuntimeError("The archived observation proof boundary changed")
    changed_name = '  let changedRequest ← read "changed-request.json"\n'
    resolver = resolver.replace(changed_name, '', 1)
    before, marker, _ = resolver.partition("  let some accepted := resolve {} 4096 16384 pins original witness")
    if not marker:
        raise RuntimeError("The archived inverse resolver proof boundary changed")

    support = ROOT / "tests/lean/support/OriginalInverseScope.lean.in"
    fixture = ROOT / "tests/lean/accept/RegisteredSharedAge.lean"
    destination.mkdir(parents=True)
    (destination / "ArchivedSharedAgeObservation.lean").write_text(observation + end)
    (destination / "ScopedInverseInputs.lean").write_text(
        "import ArchivedSharedAgeObservation\n" + before + support.read_text()
    )

    report = fixture.read_text()
    marker = "end PosteriorPublication\n"
    if report.count(marker) != 1:
        raise RuntimeError("The typed inverse publication boundary changed")
    export = (
        "def exportInverseBytes (destination : System.FilePath) : IO Unit :=\n"
        "  IO.FS.writeBinFile destination ⟨inverseBytes.toArray⟩\n\n"
    )
    report = report.replace(marker, export + marker)
    report += '''
def main (args : List String) : IO Unit := do
  let [destination] := args | throw (IO.userError "Expected one destination")
  RegisteredSharedAgeFixture.exportInverseBytes ⟨destination⟩
'''
    (destination / "TypedInverseReport.lean").write_text(report)

    original = destination / "original"
    original.mkdir()
    for name, raw in documents.items():
        if name != "changed-request.json":
            (original / name).write_bytes(raw)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    prepare(parser.parse_args().destination)
