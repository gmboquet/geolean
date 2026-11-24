#!/usr/bin/env python3
"""Replay the pinned W06 Taylor packet and its separate statement request."""

import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.codec import canonical, decode, raw_digest  # noqa: E402
from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.wire_document_native import render_document  # noqa: E402
from tools.replay_assumption_receipt_sources import graph_input  # noqa: E402

FIXTURES = ROOT / "tests/fixtures/exact_method_request"
TEMPLATE = ROOT / "tests/lean/support/ExactMethodRequestKernel.lean"
PINS = {
    "bundle.json": "sha256:0c7b1e8407a3476a0736c166902347ca644a15c7a8ec02131627b912b3386fdc",
    "request.json": "sha256:52c96a5222979e9cabcfc87d88cbf320668eb44f6d85dc4f90f753af19a46177",
}
MUTATIONS = {
    "changed-lower": (("proposition", "args", 1, "value", "value"), "201/1"),
    "changed-unit": (("proposition", "args", 1, "value", "unit", 0), 1),
    "changed-symbol": (("proposition", "symbol"), "other/v1"),
    "changed-context": (("context",), [True]),
    "changed-argument": (("proposition", "args", 0, "value", "value"), "2/1"),
}


def syntax_source(packet):
    return (
        "import GeoLean.Wire.DocumentAssembly\nimport GeoLean.Wire.DocumentLimits\n\n"
        "namespace GeoLean.ExactPacket\nopen GeoLean.Wire\n"
        "set_option maxRecDepth 50000\nset_option maxHeartbeats 40000000\n"
        + render_document("packet", packet)
        + """
def originalPacket : List UInt8 := (include_str "bundle.json").toUTF8.data.toList
def packetLimits : Limits := {bytes := 4096, depth := 24, nodes := 1024, stringChars := 128}

private theorem packetBounded : Grammar.Admissible packetLimits packetBytes packetValue :=
  Grammar.checkDocumentLimits_sound (by decide +kernel)

private theorem originalBytesEqual : packetBytes = originalPacket :=
  beq_iff_eq.mp (by decide +kernel : (packetBytes == originalPacket) = true)

theorem packetDecoded : parseBytes originalPacket packetLimits = .ok packetValue := by
  rw [← originalBytesEqual]
  exact Grammar.decoder_complete _ _ _ packetValid packetBounded

#print axioms packetDecoded
end GeoLean.ExactPacket
"""
    )


def graph_inputs(packet):
    rows = []
    for entry in packet["objects"]:
        encoded = canonical(entry["object"])
        digest = raw_digest(b"scicert-core/0.2\0" + encoded)
        if digest != entry["digest"]:
            raise ValueError("A retained object does not match its original digest")
        rows.append(f"({json.dumps(encoded.decode('ascii'))}, {json.dumps(digest)})")
    measured = "private def measuredObjects : List (String × String) := [\n  "
    return (TEMPLATE.read_text()
            .replace("-- GRAPH INPUT", graph_input(packet))
            .replace("-- MEASURED OBJECTS", measured + ",\n  ".join(rows) + "]"))


def checked_observations(diagnostics, packet, request):
    marker = "W06-OBSERVATIONS "
    lines = [line[len(marker):] for line in diagnostics.splitlines() if line.startswith(marker)]
    if len(lines) != 1:
        raise ValueError("Expected one Lean observation record")
    observed = json.loads(lines[0])
    if observed["canonical_packet"].encode("ascii") != canonical(packet):
        raise ValueError("Lean and Python disagree on the original packet")
    if observed["host_preimages_confirmed"] is not True or observed["wrong_hash_refused"] is not True:
        raise ValueError("Original object confirmation or wrong-hash refusal failed")
    if observed["combined_method_confirmed"] is not True or observed["combined_wrong_hash_refused"] is not True:
        raise ValueError("The method request must confirm the same packet and refuse a wrong object hash")
    original = decode(request)
    results = {}
    for row in observed["requests"]:
        label = row["label"]
        raw = row["original"].encode("ascii")
        normalized = canonical(decode(raw))
        target = deepcopy(original)
        if label in MUTATIONS:
            path, value = MUTATIONS[label]
            target_parent = target
            for step in path[:-1]:
                target_parent = target_parent[step]
            target_parent[path[-1]] = value
        if (label in results or normalized != canonical(target)
                or normalized != row["canonical"].encode("ascii")
                or row["accepted"] is not (label in {"original", "reordered"})
                or (label in {"original", "foreign-selector"} and raw != request)
                or (label == "reordered" and raw == request)):
            raise ValueError(f"Lean and Python differ on request {label}")
        results[label] = {
            "original_sha256": raw_digest(raw),
            "canonical_sha256": raw_digest(normalized),
            "accepted": row["accepted"],
        }
    if set(results) != {"original", "reordered", "foreign-selector", *MUTATIONS}:
        raise ValueError("The request controls are incomplete")
    return results


def compile_fixture(source, name, lean, environment, destination, timeout):
    proof = destination / f"{name}.lean"
    compiled = proof.with_suffix(".olean")
    diagnostics = proof.with_suffix(".log")
    proof.write_text(source, encoding="utf-8")
    with diagnostics.open("wb") as log:
        run = subprocess.run(
            [lean, "-j", "1", "--tstack=65536", "-o", compiled.name, f"./{proof.name}"],
            cwd=destination, env=environment, stdout=log, stderr=subprocess.STDOUT, timeout=timeout,
        )
    output = diagnostics.read_text()
    names = [f"GeoLean.ExactPacket.{name}" for name in re.findall(r"^#print axioms (\S+)", source, re.M)]
    audits = audit(output, names)
    if run.returncode or not compiled.is_file() or not audits or not all(row["passed"] for row in audits.values()):
        raise RuntimeError(f"W06 kernel replay failed. See {diagnostics}")
    return {
        "source_sha256": raw_digest(proof.read_bytes()),
        "object_sha256": raw_digest(compiled.read_bytes()),
        "audit": audits,
    }, output


def replay(lake, destination, timeout):
    originals = {name: (FIXTURES / name).read_bytes() for name in PINS}
    if {name: raw_digest(raw) for name, raw in originals.items()} != PINS:
        raise ValueError("A pinned W06 input changed")
    packet = decode(originals["bundle.json"])
    inventory = {entry["digest"]: entry["object"] for entry in packet["objects"]}
    root = packet["roots"][0]
    certificate = inventory[root["digest"]]["payload"]
    statement = certificate["conclusion"]
    environment_ref = certificate["environment"]
    approval = inventory[environment_ref["digest"]]["payload"]
    if canonical(inventory[statement["digest"]]["payload"]) != originals["request.json"]:
        raise ValueError("The pinned request does not equal the selected statement")
    kernel = graph_inputs(packet)
    lake = str(Path(lake).resolve()) if Path(lake).is_file() else lake
    subprocess.run([lake, "build", "+GeoLean.Wire.DocumentAssembly", "+GeoLean.Wire.DocumentLimits",
                    "+GeoLean.Wire.Graph.ConfirmedRoot", "+GeoLean.General.SourceCorrespondence"],
                   cwd=ROOT, check=True)
    lean = subprocess.check_output([lake, "env", "which", "lean"], cwd=ROOT, text=True).strip()
    imports = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    revision = subprocess.check_output([lean, "--githash"], text=True).strip()
    if revision != approval["lean_commit"]:
        raise ValueError("Unexpected compiler for the retained W06 graph")

    destination = destination.resolve()
    destination.mkdir(parents=True)
    for name, raw in originals.items():
        (destination / name).write_bytes(raw)
    environment = {**os.environ, "LEAN_PATH": imports + os.pathsep + str(destination)}
    syntax, _ = compile_fixture(syntax_source(originals["bundle.json"]), "ExactPacketSyntax", lean,
                                environment, destination, timeout)
    proof, diagnostics = compile_fixture(kernel, "ExactPacketKernel", lean, environment, destination, timeout)
    results = checked_observations(diagnostics, packet, originals["request.json"])
    report = {
        "format": "geolean-exact-method-request-replay/1",
        "compiler_commit": revision,
        "inputs": PINS,
        "artifacts": {"ExactPacketSyntax": syntax, "ExactPacketKernel": proof},
        "root": root,
        "environment": environment_ref,
        "statement": statement,
        "confirmed_original_object_digests": list(inventory),
        "wrong_hash_refused": True,
        "combined_method_confirmed": True,
        "combined_wrong_hash_refused": True,
        "cross_language_decode_matches": True,
        "request_cases": results,
    }
    (destination / "replay.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(f"Replayed the original W06 Taylor proof and {len(results)} request selections")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    replay(args.lake, args.destination, args.seconds)


if __name__ == "__main__":
    main()
