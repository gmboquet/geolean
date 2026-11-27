#!/usr/bin/env python3
"""Check the controlled-study affine posterior with the registered FEM fixture."""

import argparse
from fractions import Fraction
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from time import monotonic

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.replay_e2e_affine_modes import AUDITS as OBSERVATION_AUDITS
from tools.replay_e2e_affine_modes import NAMESPACE as OBSERVATION_NAMESPACE
from tools.replay_e2e_affine_modes import ROOT, source_and_inputs
from geolean.core.budget import Budget
from geolean.core.codec import raw_digest
from geolean.core.lean_audit import audit
from geolean.core.registered_fem_native import _INPUT_AUDITS as TRAJECTORY_AUDITS
from geolean.core.registered_fem_native import render_source

TARGET = "GeoLean.Statistics.E2ERegisteredPosterior"
FIXTURE = ROOT / "tests/fixtures/e2e_registered_fem"
TEMPLATE = ROOT / "tests/lean/support/RegisteredFittedPosterior.lean.in"
EXISTENCE = ROOT / "tests/lean/support/RegisteredPosteriorExistence.lean"
DOCUMENTS = ("numerical", "request", "registration", "affine", "history", "publication")
FLAGS = ("-j", "1", "--tstack=65536", "-M", "24576")


def trajectory_documents():
    with tarfile.open(FIXTURE / "development-inputs.tar.gz") as archive:
        documents = {
            Path(member.name).name: archive.extractfile(member).read()
            for member in archive.getmembers() if member.isfile()
        }
    identities = {name: raw_digest(data) for name, data in documents.items()}
    if identities != json.loads((FIXTURE / "identities.json").read_bytes()):
        raise ValueError("Registered FEM development inputs changed")
    return documents, identities


def trajectory_source():
    documents, identities = trajectory_documents()
    source, useful = render_source(
        *(documents[name + ".json"] for name in DOCUMENTS),
        coordinate_radius=Fraction(1, 6), discrete_output=Fraction(1, 12),
        lower=Fraction(-47, 24), upper=Fraction(49, 24), budget=Budget(),
    )
    if not useful:
        raise ValueError("Expected the registered fixture's useful trajectory publication")
    return source, identities


def compile_proof(lake, search_path, output, name, source, roots, deadline):
    path = output / f"{name}.lean"
    obj = path.with_suffix(".olean")
    path.write_bytes(source.encode("utf-8"))
    result = subprocess.run(
        [lake, "env", "env", f"LEAN_PATH={search_path}", "lean", *FLAGS, f"--root={output}", "-o", str(obj), str(path)],
        cwd=ROOT, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, text=True, timeout=max(0, deadline - monotonic()),
    )
    declarations = audit(result.stdout, roots)
    if result.returncode or not obj.is_file() or not all(item["passed"] for item in declarations.values()):
        raise RuntimeError(result.stdout)
    return {
        "source_sha256": raw_digest(path.read_bytes()),
        "object_sha256": raw_digest(obj.read_bytes()),
        "audit": declarations,
    }


def replay(lake, destination, seconds):
    if destination.exists() or destination.is_symlink():
        raise ValueError("Replay destination already exists")
    deadline = monotonic() + seconds
    trajectory, trajectory_ids = trajectory_source()
    observation, observation_ids = source_and_inputs()
    posterior = TEMPLATE.read_text().replace("@READOUT_SHA256@", observation_ids["affine_observations"])
    subprocess.run([lake, "build", "+" + TARGET, "+GeoLean.Dynamics.AffineForcedFlow"], cwd=ROOT, check=True,
                   timeout=max(0, deadline - monotonic()))
    compiler = subprocess.check_output([lake, "env", "lean", "--githash"], cwd=ROOT, text=True,
                                       timeout=max(0, deadline - monotonic())).strip()
    dependencies = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True,
                                           timeout=max(0, deadline - monotonic())).strip()
    items = [
        ("RegisteredFixturePositive", trajectory, TRAJECTORY_AUDITS),
        ("ControlledAffineModes", observation, tuple(f"{OBSERVATION_NAMESPACE}.{name}" for name in OBSERVATION_AUDITS)),
        ("RegisteredFittedPosterior", posterior, tuple(f"RegisteredFittedPosterior.{name}" for name in
            ("registeredAttachments", "changedReadoutsRefused", "modeArithmetic", "fittedPosterior"))),
        ("RegisteredPosteriorExistence", EXISTENCE.read_text(),
         ("RegisteredPosteriorExistence.fittedPosteriorExists",)),
    ]
    destination.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix=".geolean-registered-posterior-", dir=destination.parent) as scratch:
        output = Path(scratch) / "replay"
        output.mkdir()
        search_path = os.pathsep.join((str(output), dependencies))
        proofs = {name: compile_proof(lake, search_path, output, name, source, roots, deadline)
                  for name, source, roots in items}
        report = {
            "format": "geolean-local-registered-fitted-posterior/1",
            "scope": "Affine controlled-study fixture with a solution to the registered ODE and initial state",
            "independent_host_approval": False,
            "lean_commit": compiler,
            "compiler_flags": FLAGS,
            "input_identities": {"trajectory": trajectory_ids, "observations": observation_ids},
            "proofs": proofs,
        }
        (output / "report.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
        if destination.exists() or destination.is_symlink():
            raise RuntimeError("Replay destination appeared concurrently")
        output.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=1200, help="Total replay budget in seconds")
    args = parser.parse_args()
    lake = str(Path(args.lake).resolve()) if "/" in args.lake else args.lake
    report = replay(lake, args.destination.absolute(), args.seconds)
    print(json.dumps({"accepted": list(report["proofs"]["RegisteredPosteriorExistence"]["audit"])}))


if __name__ == "__main__":
    main()
