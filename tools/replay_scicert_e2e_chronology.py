#!/usr/bin/env python3
"""Replay the candidate-bound chronology statement and its adverse controls."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core import observation_native, wire_document_native  # noqa: E402
from geolean.core.budget import Budget, Limits  # noqa: E402
from geolean.core.codec import canonical, decode, raw_digest  # noqa: E402
from geolean.core.errors import require  # noqa: E402
from geolean.core.lean_bridge import LeanInstallation  # noqa: E402
from geolean.core.owned_kernel import check_owned_source  # noqa: E402
from tools.approved_publication_replay import _pin, read_original  # noqa: E402

METHOD = "GeoLean.Historical.E2EChronologySource"
THEOREM = METHOD + ".original_dated_controls"
NAMESPACE = "ControlledObservationInput"
CODE = "REGISTERED_CHRONOLOGY"
INPUTS = ("execution_protocol", "scientific_context", "chronology", "fossil_counts", "formal_publication")
SOURCE_ROLES = ("source_protocol", "execution_protocol", "chronology", "fossil_counts")
AUDITS = (
    "protocolValid", "contextValid", "fossilSourceCertified", "certified", "chronologyCertified",
    "wrongEpochRefused", "wrongTemporalTargetRefused",
)
SOURCE_LIMIT = 262_144
DARWIN_ENVIRONMENT = "sha256:9a520114389f3d63f7307dc48d94e952cfe1008b64e58f6764cdbc52ceb16817"
DARWIN_SUPPLEMENTS = {
    "Mathlib/Probability/Density.olean": {
        "sha256": "sha256:8f1bf8a7dcfbf05a3820ded8474c691f6c1296b0f7938ee4057b06652753410f", "bytes": 438552,
    },
    "Mathlib/Probability/Distributions/Uniform.olean": {
        "sha256": "sha256:f2bfdbe2e492212a192355c856b17a234d4671c77901887f9d71e617dfdfa060", "bytes": 438272,
    },
}


def stage_audited_supplements(approved_base, source, staged, environment_sha256):
    """Stage only the two exact objects retained in the standalone Darwin audit."""
    require(environment_sha256 == DARWIN_ENVIRONMENT, CODE + "_SUPPLEMENT_ENVIRONMENT")
    branches = {parent for name in DARWIN_SUPPLEMENTS for parent in Path(name).parents}

    def link_approved(relative):
        (staged / relative).mkdir(exist_ok=True)
        for original in (approved_base / relative).iterdir():
            member = relative / original.name
            if member in branches:
                link_approved(member)
            else:
                (staged / member).symlink_to(original, target_is_directory=original.is_dir())

    link_approved(Path("."))
    for name, pin in DARWIN_SUPPLEMENTS.items():
        raw = read_original(source / name, pin["bytes"], CODE + "_SUPPLEMENT")
        require(len(raw) == pin["bytes"] and raw_digest(raw) == pin["sha256"], CODE + "_SUPPLEMENT_PIN", name)
        output = staged / name
        output.parent.mkdir(parents=True, exist_ok=True)
        with output.open("xb") as stream:
            stream.write(raw)


class ChronologyInstallation(LeanInstallation):
    def __init__(self, *args, supplemental=None, **kwargs):
        self.supplemental = supplemental
        super().__init__(*args, **kwargs)

    def environment(self, *, local_imports=None):
        env = super().environment(local_imports=local_imports)
        if self.supplemental is not None:
            original, combined = map(str, self.supplemental)
            paths = env["LEAN_PATH"].split(os.pathsep)
            require(paths.count(original) == 1, CODE + "_SUPPLEMENT_PATH")
            # Lean resolves all nested Mathlib imports in a single package root.
            env["LEAN_PATH"] = os.pathsep.join(combined if path == original else path for path in paths)
        return env

_CERTIFICATE = """
namespace ControlledObservationInput
open GeoLean.Wire GeoLean.Statistics.E2EObservationReplay
open GeoLean.Statistics.E2EChronologyObservations
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

theorem chronologyCertified :
    ∃ protocol context roster dates,
      Grammar.ByteDocument protocolBytes protocol ∧ Grammar.ByteDocument contextBytes context ∧
      checkSources pins protocol context chronology fossils = some () ∧ checkUncertainty protocol = some () ∧
      reconstruct protocol chronology = some roster ∧ EpochFrame.replayCoordinates context roster = some dates ∧
      GeoLean.Historical.E2EChronologySource.DatedControls roster dates requested :=
  GeoLean.Historical.E2EChronologySource.original_dated_controls certified

def replaceField (value : Value) (name : String) (f : Value → Value) : Value :=
  match value with
  | .object fields => .object (fields.map fun pair =>
      if pair.1 == name then (pair.1, f pair.2) else pair)
  | other => other

def context1900 := replaceField contextValue "epoch_map" fun frame =>
  replaceField frame "reference_epoch_ce" fun _ => .string "1900/1"

theorem wrongEpochRefused : EpochFrame.replay context1900 roster = none := by decide +kernel

def changedTarget (targets : List (String × String)) : List (String × String) :=
  match targets with
  | (name, _) :: rest =>
      (name, "sha256:0000000000000000000000000000000000000000000000000000000000000000") :: rest
  | [] => []

def wrongTarget : Publication :=
  { requested with temporalTargets := changedTarget requested.temporalTargets }

theorem wrongTemporalTargetRefused :
    (replay pins protocolValue contextValue chronology fossils wrongTarget).isNone = true := by
  decide +kernel

#print axioms chronologyCertified
#print axioms wrongEpochRefused
#print axioms wrongTemporalTargetRefused
#check chronologyCertified
#check wrongEpochRefused
#check wrongTemporalTargetRefused
end ControlledObservationInput
"""


def original_inputs(publication, expected):
    limits = Limits(bytes=2 * 1024 * 1024)
    raw = read_original(publication, limits.bytes, CODE)
    require(_pin(expected) and raw_digest(raw) == expected, CODE + "_PUBLICATION_PIN")
    manifest = decode(raw, limits)
    require(raw == canonical(manifest, limits) and manifest["format"] == "scicert-e2e-chronology-original-publication/1"
            and manifest["status"] == "ORIGINALS_PUBLISHED"
            and manifest["task_id"] == "E2E-CHRONOLOGY-PUBLISH-INPUTS"
            and manifest["required_theorem"] == THEOREM, CODE + "_PUBLICATION")

    originals = {}
    for role in (*INPUTS, "source_protocol", "proof_request", "source_request", "candidate_approval"):
        pin = manifest["roles"][role]
        require(_pin(pin["sha256"]) and type(pin["bytes"]) is int and 0 < pin["bytes"] <= limits.bytes,
                CODE + "_ROLE", role)
        digest = pin["sha256"][7:]
        member = read_original(publication.parent / "store" / "attachment" / digest[:2] / digest[2:],
                               pin["bytes"], CODE + "_FILE")
        require(len(member) == pin["bytes"] and raw_digest(member) == pin["sha256"],
                CODE + "_ROLE_PIN", role)
        originals[role] = member

    request = decode(originals["proof_request"], limits)
    identity = manifest["execution_protocol_identity"]
    execution = decode(originals["execution_protocol"], limits)
    require(_pin(manifest["candidate_sha256"])
            and manifest["candidate_sha256"] == raw_digest(originals["candidate_approval"])
            and _pin(identity) and execution["identity"]["digest"] == identity
            and request["format"] == "scicert-formal-proof-request/1"
            and request["task_id"] == "PROOF-REQUEST-E2E-CHRONOLOGY"
            and request["original_publication_task"] == manifest["task_id"]
            and request["candidate_binding_task"] == "GL-E2E-CHRONOLOGY-BIND-REQUEST"
            and request["requested_handoff"] == "GL-E2E-CHRONOLOGY-HANDOFF"
            and request["case"]["registered_execution_identity"] == identity
            and request["proposition"]["theorem"] == THEOREM
            and request["proposition"]["companion_roots"] == manifest["companion_roots"]
            and request["selected_source_request"] == manifest["roles"]["source_request"], CODE + "_REQUEST")
    harnesses = [row for row in execution["inputs"] if row["id"] == "harness-source"]
    require(len(harnesses) == 1, CODE + "_HARNESS")
    expected_roles = {role: manifest["roles"][role] for role in SOURCE_ROLES} | {"harness": harnesses[0]}
    for role, member in expected_roles.items():
        expected_member = request["source_roles"][role]
        require(all(expected_member[field] == member[field] for field in ("bytes", "sha256")),
                CODE + "_REQUEST_ROLE", role)
    return manifest, request, originals


def replay(publication, expected, bundle, environment_sha256, output, seconds, supplemental=None):
    manifest, request, originals = original_inputs(publication, expected)
    require(not output.exists() and not output.is_symlink(), CODE + "_OUTPUT")
    budget = Budget(Limits(seconds=seconds))
    program = observation_native.render_source(*(originals[role] for role in INPUTS), budget=budget)
    program = f"import {METHOD}\n" + program + _CERTIFICATE
    dependencies = bundle / "data/project/.lake/packages"
    with TemporaryDirectory(prefix="chronology-approved-imports-") as workspace:
        staged = None
        supplement_selection = None
        if supplemental is not None:
            staged = Path(workspace).resolve()
            original = dependencies / "mathlib/.lake/build/lib/lean"
            stage_audited_supplements(original, supplemental, staged, environment_sha256)
            supplement_selection = (original, staged)
        installation = ChronologyInstallation(
            bundle / "data/toolchain/bin/lean", dependencies,
            environment_root=bundle / "data", environment_manifest=bundle / "manifest.json",
            expected_environment=environment_sha256, timeout=seconds, measure_compiler=True,
            supplemental=supplement_selection,
            artifact_directory=output / "store",
        )
        result = check_owned_source(
            installation, (METHOD, wire_document_native.MODULE),
            (THEOREM, observation_native.MODULE + ".FromOriginal.fossil_count_correspondence",
             wire_document_native.MODULE + ".Doc.bytes_sound"),
            tuple(f"{NAMESPACE}.{name}" for name in AUDITS), program, output / "ChronologyInput.lean", budget,
            helpers=(Path(observation_native.__file__), Path(wire_document_native.__file__)), source_limit=SOURCE_LIMIT,
        )
        if staged is not None:
            for name, pin in DARWIN_SUPPLEMENTS.items():
                require(raw_digest(read_original(staged / name, pin["bytes"], CODE + "_SUPPLEMENT")) == pin["sha256"],
                        CODE + "_SUPPLEMENT_CHANGED", name)
    report = {
        "format": "geolean-registered-chronology-publication-replay/1",
        "candidate_sha256": manifest["candidate_sha256"],
        "publication_sha256": expected,
        "execution_protocol_identity": manifest["execution_protocol_identity"],
        "proof_request_sha256": manifest["roles"]["proof_request"]["sha256"],
        "proof_inputs": {role: manifest["roles"][role] for role in INPUTS},
        "candidate_theorem": NAMESPACE + ".chronologyCertified",
        "general_theorem": THEOREM,
        "companion_roots": manifest["companion_roots"],
        "remaining_premises": request["open_premises"],
        "approved_supplemental_objects": DARWIN_SUPPLEMENTS if supplemental is not None else {},
        "runner_sha256": raw_digest(Path(__file__).read_bytes()),
        "compiler_executions": installation.compiler_measurements,
        "result": result,
    }
    (output / "chronology-replay.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--bundle", required=True, type=Path)
    parser.add_argument("--environment-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=900)
    parser.add_argument("--supplemental", type=Path, help="Two audited Darwin dependency objects under this root")
    args = parser.parse_args()
    report = replay(args.publication.absolute(), args.publication_sha256, args.bundle.resolve(),
                    args.environment_sha256, args.output.absolute(), args.seconds,
                    args.supplemental.resolve() if args.supplemental else None)
    print(f"{report['candidate_theorem']} checked for {report['publication_sha256']}")


if __name__ == "__main__":
    main()
