#!/usr/bin/env python3
"""Render the narrow Linux observer for a prepared refined W48 root."""

import argparse
import json
from pathlib import Path

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from tools import prepare_scicert_controlled_root_publication as preparation


FORMAT = "geolean-scicert-refined-root-observer-preparation/1"
_CODE = "SCICERT_REFINED_ROOT_OBSERVER"
_CONSTRUCTORS = ("solver", "dynamics", "chronology", "fossil", "forward", "inverse", "identification", "coverage")
_SCIENCE = ("statistics.witnessedCampaign", "statistics.wordRequest", "statistics.wordTranscript",
            "statistics.outcomes", "statistics.publication")


def _quote(value):
    return json.dumps(value, ensure_ascii=False)


def _ref(row):
    return "⟨" + ", ".join(_quote(row[role]) for role in ("digest", "kind", "schema_version")) + "⟩"


def _seed(row, constructor, constructors):
    goal = row["goal"]
    pin = lambda field: _quote(row[field]["sha256"])
    selected = f"⟨.{constructor}, ⟨{pin('request')}, {_ref(goal['root'])}, {_quote(goal['profile'])}, {_quote(goal['theorem_name'])}⟩"
    edges = ", ".join(f"(Branch.{constructors[edge['branch']]}, {_quote(edge['receipt_sha256'])})"
                      for edge in row["upstream"])
    return f"{selected}, {pin('request')}, {pin('proof_source')}, {pin('proof_object')}, {pin('receipt')}, [{edges}]⟩"


def _render(selection, object_digests, watch):
    constructors = dict(zip(preparation._BRANCHES, _CONSTRUCTORS, strict=True))
    seeds = "\n".join(
        f"  | .{constructor} => {_seed(row, constructor, constructors)}"
        for row, constructor in zip(selection["branches"], _CONSTRUCTORS, strict=True)
    )
    scope = ", ".join(_quote(selection["scope"][name]) for name in preparation._SCOPE)
    graph, request = (_quote(selection[name]["sha256"]) for name in ("graph", "request"))
    root = selection["root"]
    measurements = ",\n  ".join(_quote(pin) for pin in dict.fromkeys(row["sha256"] for row in selection["inputs"]))
    measured_objects = ",\n  ".join(_quote(pin) for pin in object_digests)
    scientific_files = dict((row["role"], row["sha256"]) for row in selection["inputs"])
    witnessed, word_request, transcript, outcomes, statistics = map(
        lambda role: _quote(scientific_files[role]), _SCIENCE,
    )
    origin = ", ".join(_quote(watch["word_origin_plan"][name]) for name in ("issuer", "source_sha256", "key_sha256"))
    witness = ", ".join([word_request, _quote(watch["procedure_sha256"]), _quote(watch["registration_head"]), f"⟨{origin}⟩"])
    return f'''import GeoLean.Proof.ControlledStudyRefinedRoot
import GeoLean.Proof.ControlledStudyRootIntake
import RegisteredRefinedCoverageOutcome
import Lean.Data.Json

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudy (Branch Scope Goal Handoff)
open GeoLean.Proof.ControlledStudyOriginals (BranchFiles Hasher Originals Selection)
open GeoLean.Proof.ControlledStudyRootIntake (deriveInventory)
open GeoLean.Proof.ControlledStudyRootWire (interpret)

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

structure Seed where
  branch : Branch
  goal : Goal
  request : String
  source : String
  object : String
  receipt : String
  upstream : List (Branch × String)

def seedFor : Branch → Seed
{seeds}

def seeds : List Seed := Branch.roster.map seedFor

def scope : Scope := ⟨{scope}⟩

def branchIndex : Branch → Nat
  | .solver => 0 | .dynamics => 1 | .chronology => 2 | .fossil => 3
  | .forward => 4 | .inverse => 5 | .identification => 6 | .coverage => 7

def selected : Selection where
  study := ⟨scope, ⟨{root["index"]}, {_ref(root["expected"])}⟩, fun branch => (seedFor branch).goal⟩
  graph := {graph}
  rootRequest := {request}
  proofs := fun branch =>
    let row := seedFor branch
    ⟨row.source, row.object⟩

def handoffs : List Handoff :=
  seeds.map fun row => ⟨row.branch, scope, row.goal, row.receipt, row.upstream⟩

def storePath (directory : System.FilePath) (pin : String) : System.FilePath :=
  let hex := pin.drop 7
  directory / (hex.take 2) / (hex.drop 2)

def readBytes (path : System.FilePath) : IO (List UInt8) := do
  return (← IO.FS.readBinFile path).data.toList

def bytesFor (directory : System.FilePath) (pin : String) : IO (List UInt8) :=
  readBytes (storePath directory pin)

def originalBranch (directory : System.FilePath) (row : Seed) : IO BranchFiles := do
  return ⟨← bytesFor directory row.request, ← bytesFor directory row.source,
    ← bytesFor directory row.object, ← bytesFor directory row.receipt⟩

def measuredPins : List String := [
  {measurements}]

def objectPins : List String := [
  {measured_objects}]

def rawFor (original : Originals) (row : Seed) : List (List UInt8 × String) :=
  let binary := original.branches row.branch
  [(binary.request, row.request), (binary.source, row.source), (binary.object, row.object), (binary.receipt, row.receipt)]

def measuredHash (entries : List (List UInt8 × String)) : Hasher :=
  fun input =>
    let size := input.length
    ((entries.find? fun row => row.1.length == size && row.1 == input).map Prod.snd).getD ""

def refusal : GeoLean.Proof.ControlledStudyRefinedRoot.Refusal → String
  | .root => "original root"
  | .preflight _ => "refined preflight"
  | .law => "prospective law"
  | .statistics error => "statistics: " ++ RegisteredRefinedCoverageOutcome.refusal error
  | .coverageMinimum => "coverage minimum"

def main (args : List String) : IO Unit := do
  let [directory, preimages] := args | throw (IO.userError "Expected the measured originals and graph preimages")
  let root := System.FilePath.mk directory
  let objectRoot := System.FilePath.mk preimages
  let graph ← bytesFor root selected.graph
  let request ← bytesFor root selected.rootRequest
  let branches ← seeds.mapM (originalBranch root)
  let defaultBranch : BranchFiles := ⟨[], [], [], []⟩
  let original : Originals := ⟨graph, request, fun branch => branches[branchIndex branch]?.getD defaultBranch⟩
  let packet ← match decodePacketBytes graph RegisteredRefinedCoveragePreflight.limits with
    | .ok packet => pure packet
    | .error _ => throw (IO.userError "Original graph decode failed")
  let measured ← measuredPins.mapM fun pin => do return (← bytesFor root pin, pin)
  let measuredGraph ← objectPins.mapM fun pin => do return (← bytesFor objectRoot pin, pin)
  let hash := measuredHash ([(graph, selected.graph), (request, selected.rootRequest)] ++
    seeds.flatMap (rawFor original) ++ measured ++ measuredGraph)
  let wordOriginals : GeoLean.RecordedRun.ConfirmationWords.Originals := ⟨
    ← bytesFor root {witnessed}, ← bytesFor root {word_request},
    ← bytesFor root {transcript}, ← bytesFor root {outcomes}⟩
  let inputs : GeoLean.Proof.ControlledStudyCoupledRoot.Inputs := ⟨
    RegisteredRefinedCoveragePreflight.forwardRaw, RegisteredRefinedCoveragePreflight.raw,
    RegisteredRefinedCoverageOutcome.statistical wordOriginals (← bytesFor root {statistics}),
    RegisteredRefinedCoveragePreflight.identificationBytes⟩
  let pins : GeoLean.RecordedRun.ConfirmationWords.Pins := ⟨{witness}⟩
  let limits := RegisteredRefinedCoveragePreflight.limits
  let inventory := deriveInventory packet
  let some requested := decodeBytes interpret request limits
    | throw (IO.userError "Original root request projection failed")
  unless hash graph == selected.graph && hash request == selected.rootRequest do
    throw (IO.userError "Original graph or request does not match the measured bytes")
  let view ← match checkGeneratedPacketRoot graph limits selected.study.composedRoot inventory with
    | .ok view => pure view
    | .error reason => throw (IO.userError ("Original graph root inventory failed: " ++ reprStr reason))
  let some table := GeoLean.Proof.ControlledStudy.bind selected.study view handoffs
    | throw (IO.userError "Original branch goals and direct graph edges differ")
  for seed in seeds do
    let files := original.branches seed.branch
    unless hash files.request == seed.request && hash files.source == seed.source &&
        hash files.object == seed.object && hash files.receipt == seed.receipt do
      throw (IO.userError ("Original files differ for " ++ seed.branch.name))
  for object in hashRequests packet.objects do
    unless hash object.preimage == object.declaredDigest do
      throw (IO.userError ("Canonical graph object differs: " ++ object.declaredDigest))
  let rebuilt : GeoLean.Proof.ControlledStudy.Replayed := ⟨view, table⟩
  unless decide (GeoLean.Proof.ControlledStudyCoupledRoot.RequestMatches requested selected rebuilt
      (hash inputs.statistical.execution)) do
    throw (IO.userError "Original request scope, selector, branch declaration or probability minimum differs")
  let actualInputs := inputs.measure hash
  unless requested.inputs == actualInputs do
    for (expected, actual) in requested.inputs.zip actualInputs do
      unless expected == actual do
        IO.eprintln ("Original science bytes differ: " ++ expected.role ++ " / " ++ actual.role
          ++ " expected " ++ expected.sha256 ++ " observed approved key " ++ actual.sha256)
    throw (IO.userError "Original science role list differs")
  let some checkpoint := RegisteredRefinedCoveragePreflight.checkpoint
    | throw (IO.userError "Prior approved preflight did not reconstruct the selected refinement")
  let checked ← match GeoLean.Proof.ControlledStudyRefinedRoot.replay
      (limits := RegisteredRefinedCoveragePreflight.limits) (bits := 4096) (resultBits := 16384)
      (pins := RegisteredRefinedCoveragePreflight.inputs) (witnesses := RegisteredRefinedCoveragePreflight.witnesses)
      (anchors := RegisteredRefinedCoveragePreflight.anchors) (inputs := inputs) (study := checkpoint.study)
      interpret hash selected original inventory handoffs pins checkpoint.refinement
      RegisteredRefinedCoveragePreflight.selected RegisteredRefinedCoveragePreflight.forwardPins with
    | .ok value => pure value
    | .error reason => throw (IO.userError ("Refined original study refused: " ++ refusal reason))
  let summary := checked.science.result
  let rational (q : Rat) : String := s!"{{q.num}}/{{q.den}}"
  let output := Lean.Json.mkObj [
    ("status", Lean.toJson "REFINED_CONTROLLED_STUDY_ORIGINAL_REPLAYED"),
    ("graph_sha256", Lean.toJson selected.graph), ("request_sha256", Lean.toJson selected.rootRequest),
    ("root_sha256", Lean.toJson selected.study.composedRoot.expected.digest),
    ("branch_count", Lean.toJson handoffs.length),
    ("law_sha256", Lean.toJson checked.root.request.scope.law),
    ("input_count", Lean.toJson checked.root.request.inputs.length),
    ("confirmation_slots", Lean.toJson summary.witness.words.length),
    ("failures", Lean.toJson summary.counts.failed),
    ("minimum_coverage", Lean.toJson (rational checked.root.request.minimumCoverage)),
    ("observed_conditional_coverage", Lean.toJson (rational summary.published.coverage))]
  IO.println output.compress
'''.encode()


def prepare(directory, expected, output):
    directory = directory.resolve(strict=True)
    marker = preparation._read(directory / preparation.MARKER, preparation._MANIFEST_LIMITS.bytes)
    require(raw_digest(marker) == expected, _CODE + "_PREPARATION")
    selection = decode(marker, preparation._MANIFEST_LIMITS)
    require(selection.get("format") == "geolean-scicert-controlled-root-preparation/1"
            and selection.get("status") == "PREPARED_ORIGINAL_REQUEST_AND_FILES", _CODE + "_PREPARATION")
    store = directory / "store/attachment"
    graph_raw = preparation._read(directory / "root-graph.json", selection["graph"]["bytes"])
    require(preparation._index(graph_raw) == selection["graph"], _CODE + "_GRAPH")
    packet = decode(graph_raw)
    object_preimages = {}
    for row in packet["objects"]:
        original = b"scicert-core/0.2\0" + canonical(row["object"])
        digest = raw_digest(original)
        require(digest == row["digest"], _CODE + "_GRAPH")
        require(digest not in object_preimages, _CODE + "_GRAPH")
        object_preimages[digest] = original
    indexed = {row["role"]: row for row in selection["inputs"]}
    selected_originals = [selection["graph"], selection["request"], *indexed.values(),
                          *(row[role] for row in selection["branches"] for role in preparation._BRANCH_FILES)]
    for ref in selected_originals:
        pin = ref["sha256"]
        raw = preparation._read(store / pin[7:9] / pin[9:], ref["bytes"])
        require(preparation._index(raw) == {key: ref[key] for key in ("bytes", "sha256")}, _CODE + "_MATERIAL")
    request = indexed["statistics.wordRequest"]
    pin = request["sha256"]
    watch_raw = (store / pin[7:9] / pin[9:]).read_bytes()
    require(preparation._index(watch_raw) == {key: request[key] for key in ("bytes", "sha256")}, _CODE + "_WITNESS")
    watch = decode(watch_raw)
    require(watch["procedure_sha256"] == indexed["statistics.procedure"]["sha256"], _CODE + "_WITNESS")
    output.mkdir(mode=0o700)
    extra = output / "preimages"
    for pin, original in object_preimages.items():
        path = extra / pin[7:9] / pin[9:]
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(original)
    source = _render(selection, object_preimages, watch)
    (output / "ObserveRefinedControlledRoot.lean").write_bytes(source)
    receipt = {
        "format": FORMAT, "preparation": expected, "source": preparation._index(source),
        "graph_objects": sorted(object_preimages), "branch_count": len(selection["branches"]),
        "scientific_original_count": len(selection["inputs"]), "kernel_checked": False,
    }
    (output / "refined-root-observer-preparation.json").write_bytes(canonical(receipt))
    return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepared", type=Path, required=True)
    parser.add_argument("--prepared-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        receipt = prepare(args.prepared, args.prepared_sha256, args.output)
    except (VerificationError, OSError, ValueError, KeyError) as error:
        parser.exit(2, str(error) + "\n")
    print(receipt["source"]["sha256"])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
