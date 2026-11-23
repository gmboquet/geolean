#!/usr/bin/env python3
"""Prove the retained W07 source binding and replay its receipts."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from geolean.core.codec import canonical, raw_digest  # noqa: E402
from geolean.core.lean_audit import audit  # noqa: E402
from geolean.core.wire_document_native import render_document  # noqa: E402

FIXTURES = ROOT / "tests/fixtures/assumption_receipt"
TEMPLATE = ROOT / "tests/lean/support/AssumptionSourceKernel.lean"
INPUT_PINS = {
    "bundle.json": "sha256:31d4c019fad40ddadac4de7104740c871d7fd1705ce49e7ed529cac8224919ed",
    "cases.json": "sha256:9385a5f4bdd361b4973dbafbb90cc2d6ee318f9e4bdac5512ea561ee50d499f8",
    "dependency-lock.json": "sha256:d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8",
}


def syntax_source(packet):
    return (
        "import GeoLean.Wire.DocumentAssembly\nimport GeoLean.Wire.DocumentLimits\n\n"
        "namespace GeoLean.AssumptionKernel\n"
        + render_document("packet", packet)
        + """
open GeoLean.Wire
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

def packetLimits : Limits := {bytes := 131072, depth := 32, nodes := 16000}
def originalBytes : List UInt8 := (include_str "bundle.json").toUTF8.data.toList

theorem packetBounded : Grammar.Admissible packetLimits packetBytes packetValue :=
  Grammar.checkDocumentLimits_sound (by decide +kernel)

theorem decodedValue : parseBytes packetBytes packetLimits = .ok packetValue :=
  Grammar.decoder_complete _ _ _ packetValid packetBounded

theorem exactOriginalBytes : packetBytes = originalBytes :=
  beq_iff_eq.mp (by decide +kernel : (packetBytes == originalBytes) = true)

#print axioms decodedValue
#print axioms exactOriginalBytes
end GeoLean.AssumptionKernel
"""
    )


def lean_strings(values):
    return "[" + ", ".join(map(json.dumps, values)) + "]"


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def lean_fields(*values):
    return "⟨" + ", ".join(values) + "⟩"


def lean_value(value):
    if value is None:
        return ".null"
    if isinstance(value, bool):
        return ".bool " + str(value).lower()
    if isinstance(value, int):
        return f".integer ({value})"
    if isinstance(value, str):
        return ".string " + json.dumps(value)
    if isinstance(value, list):
        return ".array " + lean_list(map(lean_value, value))
    if isinstance(value, dict):
        return ".object " + lean_list(f"({json.dumps(key)}, {lean_value(item)})" for key, item in value.items())
    raise ValueError("Expected an exact wire value")


def graph_input(packet):
    entries = []
    for index, entry in enumerate(packet["objects"]):
        obj = entry["object"]
        envelope = lean_fields(json.dumps(obj["kind"]), json.dumps(obj["schema_version"]), lean_value(obj["payload"]))
        record = lean_fields(json.dumps(entry["digest"]), envelope)
        entries.append(f"private def entry{index} : Graph.Entry := {record}")
    roots = lean_list(lean_fields(*(json.dumps(root[key]) for key in ("digest", "kind", "schema_version")))
                      for root in packet["roots"])
    attachments = lean_list(lean_fields(json.dumps(item["sha256"]), str(item["bytes"]), json.dumps(item["media_type"]))
                            for item in packet["attachments"])
    fields = lean_fields(lean_list(f"entry{index}" for index in range(len(entries))), roots, attachments)
    return "\n".join([*entries, f"private def graph : Graph.Packet := {fields}"])


def graph_confirmation(packet, cases):
    measured = []
    for entry in packet["objects"]:
        raw = canonical(entry["object"])
        digest = raw_digest(b"scicert-core/0.2\0" + raw)
        if entry["digest"] != digest:
            raise ValueError(f"Original W07 graph object does not match its digest: {entry['digest']}")
        measured.append(f'({json.dumps(raw.decode("ascii"))}, {json.dumps(digest)})')

    checks = []
    for case in cases:
        reference = case["receipt"]["root"]
        fields = ", ".join(json.dumps(reference[key]) for key in ("digest", "kind", "schema_version"))
        checks.append(f"#guard confirmSource ⟨{case['index']}, ⟨{fields}⟩⟩")
    return (
        "private def measuredObjects : List (String × String) := "
        + lean_list(measured)
        + "\n\nprivate def measuredHash (input : List UInt8) : String :=\n"
        "  ((measuredObjects.find? fun (raw, _) =>\n"
        "    Canonical.hashPreimage raw.toUTF8.data.toList == input).map Prod.snd).getD \"\"\n\n"
        "private def confirmSource (selector : Graph.RootSelector) : Bool :=\n"
        "  (Graph.confirmPacketRoot measuredHash originalBytes packetLimits selector inventory 32).toOption.isSome\n\n"
        + "\n".join(checks)
        + "\n\n#guard (match Graph.confirmPacketRoot (fun _ => \"\") originalBytes packetLimits circularSelector inventory 32 with\n"
        "  | .error .hashMismatch => true\n"
        "  | _ => false)\n"
    )


def receipt_checks(packet, controls):
    approval = controls["approval"]
    lock = approval["dependency_lock"]
    environment = [
        json.dumps(approval["lean_commit"]), json.dumps(approval["mathlib_commit"]),
        f'⟨{json.dumps(lock["sha256"])}, {lock["bytes"]}, {json.dumps(lock["media_type"])}⟩',
        json.dumps(approval["registry_digest"]), json.dumps(approval["checker_build"]),
        lean_strings(approval["axiom_allowlist"]), json.dumps(approval["profile"]),
    ]
    paths = ",\n  ".join(f"({json.dumps(pin)}, {index}, {lean_strings(steps)})"
                         for pin, index, steps in controls["inventory"])
    declarations = (
        f"private def envData : EnvironmentData := ⟨{', '.join(environment)}⟩\n"
        "private def approval : EnvironmentApproval := ⟨envData, by decide +kernel, by decide +kernel⟩\n"
        f"private def inventory : Graph.InventoryWitness := ⟨[\n  {paths}]⟩"
    )

    cases = controls["cases"]
    circular, alternate, discharged = cases[2:5]
    hypothesis = circular["receipt"]["assumptions"]
    altered = [
        (circular, "omit_hypothesis", {"assumptions": []}),
        (alternate, "replace_hypothesis", {"assumptions": hypothesis}),
        (discharged, "restore_discharged_hypothesis", {"assumptions": hypothesis}),
        (circular, "duplicate_hypothesis", {"assumptions": hypothesis * 2}),
        (circular, "replace_root", {"root": discharged["receipt"]["root"]}),
        (circular, "replace_conclusion", {"conclusion": cases[1]["receipt"]["conclusion"]}),
    ]
    checks = [(case, case["name"].replace("-", "_"), case["receipt"], case["accepted"]) for case in cases]
    for case, name, changes in altered:
        changed = {**case["receipt"], **changes}
        checks.append((case, name, changed, False))

    statements = []
    for case, name, receipt, accepted in checks:
        expected = case["receipt"]["root"]
        root = ", ".join(json.dumps(expected[key]) for key in ("digest", "kind", "schema_version"))
        receipt_literal = json.dumps(canonical(receipt).decode("ascii"))
        outcome = "true" if accepted else "false"
        statements.append(f"-- {name}\n#guard replay {case['index']} ⟨{root}⟩ {receipt_literal} == {outcome}")
    circular_root = circular["receipt"]["root"]
    circular_ref = ", ".join(json.dumps(circular_root[key]) for key in ("digest", "kind", "schema_version"))
    statements.append(f"theorem circularSourceSelected : selection {circular['index']} ⟨{circular_ref}⟩ = true :=\n"
                      "  by decide +kernel\n#print axioms circularSourceSelected")
    receipt_bytes = canonical(circular["receipt"])
    receipt_source = (
        f"private def circularReceiptBytes := ({json.dumps(receipt_bytes.decode('ascii'))}).toUTF8.data.toList\n"
        f"private def circularReceiptValue : Value := {lean_value(json.loads(receipt_bytes))}"
    )
    return (TEMPLATE.read_text().replace("-- GRAPH_INPUT", graph_input(packet))
            .replace("-- RECEIPT_INPUTS", declarations).replace("-- RECEIPT_CHECKS", "\n\n".join(statements))
            .replace("-- CIRCULAR_RECEIPT", receipt_source)
            .replace("-- GRAPH_CONFIRMATION", graph_confirmation(packet, cases)))


def replay(lake, destination, seconds):
    originals = {name: (FIXTURES / name).read_bytes() for name in INPUT_PINS}
    if {name: raw_digest(raw) for name, raw in originals.items()} != INPUT_PINS:
        raise ValueError("A pinned W07 input changed")
    controls = json.loads(originals["cases.json"])
    lake = str(Path(lake).resolve()) if Path(lake).is_file() else lake
    subprocess.run([lake, "build", "+GeoLean.Wire.DocumentAssembly", "+GeoLean.Wire.DocumentLimits",
                    "+GeoLean.Wire.Graph.ConfirmedRoot", "+GeoLean.Wire.Scientific.Methods.AssumptionReceipt"],
                   cwd=ROOT, check=True)
    lean = subprocess.check_output([lake, "env", "which", "lean"], cwd=ROOT, text=True).strip()
    imports = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True).strip()
    revision = subprocess.check_output([lean, "--githash"], text=True).strip()
    if revision != controls["approval"]["lean_commit"]:
        raise ValueError(f"The compiler revision differs from the retained approval: {revision}")

    destination = destination.resolve()
    destination.mkdir(parents=True)
    (destination / "bundle.json").write_bytes(originals["bundle.json"])
    environment = {**os.environ, "LEAN_PATH": imports + os.pathsep + str(destination)}
    artifacts = {}
    for name, source in (
        ("AssumptionBundleSyntax", syntax_source(originals["bundle.json"])),
        ("AssumptionSourceKernel", receipt_checks(json.loads(originals["bundle.json"]), controls)),
    ):
        proof = destination / f"{name}.lean"
        compiled = proof.with_suffix(".olean")
        proof.write_text(source, encoding="utf-8")
        log = proof.with_suffix(".log")
        with log.open("wb") as diagnostics:
            result = subprocess.run([lean, "-j", "1", "--tstack=65536", "-o", compiled.name, f"./{proof.name}"],
                                    cwd=destination, env=environment, stdout=diagnostics,
                                    stderr=subprocess.STDOUT, timeout=seconds)
        names = [f"GeoLean.AssumptionKernel.{item}" for item in re.findall(r"^#print axioms (\S+)", source, re.M)]
        audits = audit(log.read_text(), names)
        if result.returncode or not compiled.is_file() or not names or not all(row["passed"] for row in audits.values()):
            raise RuntimeError(f"W07 kernel replay failed. See {log}")
        artifacts[name] = {"source_sha256": raw_digest(proof.read_bytes()),
                           "object_sha256": raw_digest(compiled.read_bytes()), "audit": audits}
    report = {
        "format": "geolean-assumption-receipt-source-replay/1", "compiler_commit": revision,
        "inputs": INPUT_PINS, "artifacts": artifacts, "executable_receipt_cases": len(controls["cases"]) + 6,
        "confirmed_graph_selections": len(controls["cases"]), "wrong_graph_hash_refused": True,
    }
    (destination / "replay.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", type=Path, required=True)
    parser.add_argument("--seconds", type=int, default=180)
    args = parser.parse_args()
    replay(args.lake, args.destination, args.seconds)


if __name__ == "__main__":
    main()
