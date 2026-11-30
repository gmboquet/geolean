#!/usr/bin/env python3
"""Stage the original Time-Geology material laws and their receiver proof."""

import argparse
import os
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import decode, raw_digest
from geolean.core.wire_document_native import render_document
from tools.render_time_geology_receiver_input import (
    LIMITS, MANIFEST, MAX_GENERATED, MAX_STAGED, _open_directory, _pin, _read, _selection,
)


MODULE = "GeoLean.Coupling.TimeGeologyMaterialLaw"
NAMESPACE = "TimeGeologyMaterialLawInput"
DECLARATION = NAMESPACE + ".receiverMaterialLaw"


def _extend_selection(manifest, objects, files, *, denied=frozenset(), audit_methods=True):
    plan = decode(files["transferPlan.json"], LIMITS)
    original_closure = manifest["w52"]["original_sha256s"]
    if type(original_closure) is not list:
        raise ValueError("Expected a W52 original closure list")
    closure_pins = {_pin(pin) for pin in original_closure}
    source = f"import {MODULE}\n" + files["Proof.lean"].decode("utf-8") + f"\nnamespace {NAMESPACE}\n"
    source += "open GeoLean.Coupling.TimeGeologyReceiverInput (Original)\n"
    staged = [raw for name, raw in files.items() if name != "Proof.lean"]
    seen = {raw_digest(raw) for raw in staged}
    total = sum(map(len, staged))

    def original(pin, filename):
        nonlocal total
        pin = _pin(pin)
        key = pin.removeprefix("sha256:")
        if pin in denied:
            raise ValueError(f"Withheld or tuned identity aliases a selected material original: {filename}")
        ref = manifest["files"][pin]
        if (pin in seen or pin not in closure_pins or ref["sha256"] != pin
                or ref["path"] != "objects/" + key or type(ref["bytes"]) is not int):
            raise ValueError(f"Material original outside the selected closure: {filename}")
        if not 0 < ref["bytes"] <= LIMITS.bytes or total + ref["bytes"] > MAX_STAGED:
            raise ValueError(f"Material original exceeds staging limit: {filename}")
        total += ref["bytes"]
        seen.add(pin)
        raw = _read(objects, key, pin, ref["bytes"])
        files[filename] = raw
        return raw

    def document(name, pin):
        nonlocal source
        raw = original(pin, name + ".json")
        source += render_document(name + "Document", raw, limits=LIMITS, source_limit=MAX_GENERATED - len(source))
        source += f'def {name} : Original := ⟨"{pin}", {name}DocumentBytes, {name}DocumentValue, {name}DocumentValid⟩\n'
        return decode(raw, LIMITS)

    if denied & {plan["materials_sha256"], plan["present_transport_sha256"]}:
        raise ValueError("Withheld or tuned identity aliases a selected material law")
    modern = "none"
    if plan["present_transport_sha256"] is not None:
        policy = document("presentTransport", plan["present_transport_sha256"])
        pin = policy["assumptions_sha256"]
        original(pin, "presentAssumptions.original")
        modern = f'(some ⟨presentTransport, "{pin}"⟩)'
    document("historicalMaterial", plan["materials_sha256"])
    method_audits = (
        f"#print axioms {MODULE}.inherited_exact\n#print axioms {MODULE}.continuation_exact\n"
        if audit_methods else ""
    )
    source += f"""
def checked : Option Unit := do
  let (plan, slots) ← TimeGeologyReceiverInput.registered
  let rows ← TimeGeologyReceiverInput.projected
  {MODULE}.replay plan slots rows historicalMaterial {modern}

theorem receiverMaterialLaw : checked = some () := by decide +kernel
{method_audits}#print axioms receiverMaterialLaw
end {NAMESPACE}
"""
    files["Proof.lean"] = source.encode("utf-8")
    return files


def select_replay_files(directory, publication_pin):
    root = _open_directory(directory)
    try:
        manifest = decode(_read(root, MANIFEST, publication_pin), LIMITS)
        objects = _open_directory("objects", root)
        try:
            files = _selection(manifest, publication_pin, objects)
            return _extend_selection(manifest, objects, files)
        finally:
            os.close(objects)
    finally:
        os.close(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    files = select_replay_files(args.publication, args.publication_sha256)
    args.output.mkdir()
    for name, raw in files.items():
        with (args.output / name).open("xb") as stream:
            stream.write(raw)


if __name__ == "__main__":
    main()
