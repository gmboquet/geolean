#!/usr/bin/env python3
"""Replay the pinned W11 graph and its exact fixed-law coverage controls."""

import argparse
from copy import deepcopy
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys

from replay_scientific_methods import HARNESS, ROOT, frame, sha

sys.path.insert(0, str(ROOT))
from geolean.core.codec import canonical, decode  # noqa: E402


REFERENCE = ROOT / "tests/fixtures/bounded_mean/reference.json"
REFERENCE_PIN = "sha256:9bce15d1e358c5fbc1d5b2880cbb2491c247faab8aa8f6cb938b402057bd65ef"
LOCK = ROOT / "tests/fixtures/assumption_receipt/dependency-lock.json"
REF_KEYS = {"digest", "kind", "schema_version"}
LIMITS = {"bytes": 131072, "depth": 32, "nodes": 24000, "string_chars": 4096}


def object_hash(obj):
    return sha(b"scicert-core/0.2\0" + canonical(obj))


def references(value):
    if isinstance(value, dict):
        if value.keys() == REF_KEYS:
            yield value
        else:
            for child in value.values():
                yield from references(child)
    elif isinstance(value, list):
        for child in value:
            yield from references(child)


def inventory(packet):
    objects = {entry["digest"]: entry["object"] for entry in packet["objects"]}
    if len(objects) != len(packet["objects"]):
        raise ValueError("Duplicate object in the W11 fixture")
    paths = {}
    pending = [(root, index, []) for index, root in enumerate(packet["roots"])]
    while pending:
        ref, index, path = pending.pop()
        digest = ref["digest"]
        obj = objects[digest]
        if ref["kind"] != obj["kind"] or ref["schema_version"] != obj["schema_version"]:
            raise ValueError("W11 fixture reference has a different type")
        if digest not in paths:
            paths[digest] = [index, path]
            pending.extend((child, index, [*path, child["digest"]])
                           for child in references(obj["payload"]))
    if paths.keys() != objects.keys():
        raise ValueError("Unreachable object in the W11 fixture")
    return [[digest, *path] for digest, path in sorted(paths.items())]


def packet_for(objects, root, attachments, updates=None):
    """Rebuild the one selected closure, changing only the supplied values."""
    updates = updates or {}
    rebuilt = {}

    def visit(ref):
        old = ref["digest"]
        if old not in rebuilt:
            obj = rewrite(updates.get(old, objects[old]))
            rebuilt[old] = {"digest": object_hash(obj), "object": obj}
        return {**ref, "digest": rebuilt[old]["digest"]}

    def rewrite(value):
        if isinstance(value, dict):
            if value.keys() == REF_KEYS:
                return visit(value)
            return {key: rewrite(child) for key, child in value.items()}
        if isinstance(value, list):
            return [rewrite(child) for child in value]
        return value

    selected = visit(root)
    return {"format": "scicert-bundle/0.2", "attachments": attachments, "roots": [selected],
            "objects": sorted(rebuilt.values(), key=lambda entry: entry["digest"])}


def scenarios(original, root):
    objects = {row["digest"]: row["object"] for row in original["objects"]}
    witness = objects[root["digest"]]["payload"]["witness"]
    experiment_id = witness["experiment"]["digest"]
    procedure_id = witness["procedure"]["digest"]
    model_id = objects[experiment_id]["payload"]["model"]["digest"]
    tail_id = witness["tail"]["digest"]
    tail_statement_id = objects[tail_id]["payload"]["conclusion"]["digest"]

    # Every adverse case changes one semantic value from the 16-draw case.
    settings = (
        ("small-count", 16, "1/8", "1/3", "1/2", "2/1", "6/1", None),
        ("foreign-sample-count", 15, "1/8", "1/3", "1/2", "2/1", "6/1", "argument"),
        ("foreign-radius", 16, "1/16", "1/3", "1/2", "2/1", "6/1", "argument"),
        ("foreign-support-width", 16, "1/8", "1/3", "1/1", "2/1", "6/1", "argument"),
        ("tighter-risk", 16, "1/8", "1/4", "1/2", "2/1", "6/1", "lower"),
        ("foreign-tail-argument", 16, "1/8", "1/3", "1/2", "3/1", "6/1", "argument"),
        ("insufficient-exponential-floor", 16, "1/8", "1/3", "1/2", "2/1", "5/1", "lower"),
    )
    selected_ids = (experiment_id, procedure_id, model_id, tail_id, tail_statement_id)
    for name, count, radius, risk, upper, argument, lower, refused in settings:
        updates = {entry: deepcopy(objects[entry]) for entry in selected_ids}
        updates[experiment_id]["payload"]["sample_count"] = count
        updates[procedure_id]["payload"].update(radius=radius, failure_upper=risk)
        updates[model_id]["payload"]["output_range"]["upper"] = upper
        updates[tail_id]["payload"]["witness"].update(argument=argument, degree=3, lower=lower)
        args = updates[tail_statement_id]["payload"]["proposition"]["args"]
        args[0]["value"]["value"], args[1]["value"]["value"] = argument, lower
        packet = packet_for(objects, root, original["attachments"], updates)
        yield name, packet, canonical(packet), 0, refused


def arithmetic(packet, index):
    objects = {entry["digest"]: entry["object"]["payload"] for entry in packet["objects"]}
    root = objects[packet["roots"][index]["digest"]]["witness"]
    experiment = objects[root["experiment"]["digest"]]
    procedure = objects[root["procedure"]["digest"]]
    model = objects[experiment["model"]["digest"]]
    tail = objects[root["tail"]["digest"]]["witness"]
    support = model["output_range"]
    width = Fraction(support["upper"]) - Fraction(support["lower"])
    exponent = 2 * experiment["sample_count"] * Fraction(procedure["radius"])**2 / width**2
    risk_floor = 2 / Fraction(procedure["failure_upper"])
    failed = [name for name, valid in (("argument", Fraction(tail["argument"]) == exponent),
                                       ("lower", risk_floor <= Fraction(tail["lower"]))) if not valid]
    return {
        "count": experiment["sample_count"], "support": support, "radius": procedure["radius"],
        "risk": procedure["failure_upper"], "argument_required": str(exponent),
        "lower_required": str(risk_floor), "tail": tail, "failed_tail_checks": failed,
    }


def harness_case(packet, raw, index, mode, approval):
    return {
        "limits": LIMITS, "graph_depth": 32, "fuel": 32, "raw_hex": raw.hex(), "mode": mode,
        "approval": approval, "control": [index, packet["roots"][index], None, None, None, inventory(packet)],
    }


def positive_reply(reply, packet, raw, index, rule, mode):
    root = packet["roots"][index]
    objects = {entry["digest"]: entry["object"] for entry in packet["objects"]}
    statement = objects[objects[root["digest"]]["payload"]["conclusion"]["digest"]]["payload"]
    if (not reply.get("accepted") or reply["selected"] != root or reply["index"] != index
            or reply["rule"] != rule or json.loads(reply["statement"]) != statement):
        raise ValueError(f"Unexpected {mode} result for {rule}: {reply.get('accepted')}")
    requests = reply["requests"]
    closure = packet_for(objects, root, packet["attachments"])
    expected = {entry["digest"]: "scicert-core/0.2\0" + canonical(entry["object"]).decode("ascii")
                for entry in closure["objects"]}
    observed = {row["declared"]: row["preimage"] for row in requests}
    if (len(observed) != len(requests) or observed != expected
            or any(sha(preimage.encode("ascii")) != digest for digest, preimage in observed.items())):
        raise ValueError(f"Hash requests do not match the selected closure for {rule}")
    if mode == "proof" and reply["assumptions"]:
        raise ValueError(f"Unexpected active assumption in {rule}")
    outcome = {"packet_sha256": sha(raw), "root": root, "rule": rule, "accepted": True,
               "statement": statement, "hash_requests_confirmed": len(requests)}
    if mode == "proof":
        outcome.update(assumptions=[], validated_certificates=reply["validated_certificates"])
    return outcome


def replay(lake, destination):
    original_raw = REFERENCE.read_bytes()
    if sha(original_raw) != REFERENCE_PIN:
        raise ValueError("The retained W11 exemplar changed")
    original = decode(original_raw)
    objects = {entry["digest"]: entry["object"] for entry in original["objects"]}
    if any(digest != object_hash(obj) for digest, obj in objects.items()):
        raise ValueError("The retained W11 exemplar has an object hash mismatch")
    index, root = next((i, ref) for i, ref in enumerate(original["roots"])
                       if objects[ref["digest"]]["payload"].get("rule") == "bounded-mean/v1")
    approval = objects[objects[root["digest"]]["payload"]["environment"]["digest"]]["payload"]
    lock = LOCK.read_bytes()
    if approval["dependency_lock"]["sha256"] != sha(lock) or approval["dependency_lock"]["bytes"] != len(lock):
        raise ValueError("The retained W11 dependency lock changed")
    lean = [lake, "env", "lean"]
    revision = subprocess.check_output([*lean, "--githash"], cwd=ROOT, text=True).strip()
    if revision != approval["lean_commit"]:
        raise ValueError(f"W11 requires the retained Lean revision, got {revision}")
    records = [("reference", original, original_raw, index, None), *scenarios(original, root)]
    queries = []
    for name, packet, raw, selected, refused in records:
        queries.append((name, "mean_view", packet, raw, selected, "bounded-mean/v1", "view"))
        queries.append((name, "mean_proof", packet, raw, selected, "bounded-mean/v1", "proof"))
        if refused:
            objects = {entry["digest"]: entry["object"] for entry in packet["objects"]}
            witness = objects[packet["roots"][selected]["digest"]]["payload"]["witness"]
            for premise, rule in (("pointwise_enclosure", "bernoulli-enclosure/v1"), ("tail", "exp-lower/v1")):
                subpacket = packet_for(objects, witness[premise], packet["attachments"])
                queries.append((name, premise, subpacket, canonical(subpacket), 0, rule, "proof"))
    execution = subprocess.run(
        [*lean, "-j", "1", "--tstack=65536", "--run", str(HARNESS.relative_to(ROOT))],
        input="".join(frame(harness_case(packet, raw, i, mode, approval))
                      for _, _, packet, raw, i, _, mode in queries),
        cwd=ROOT, capture_output=True, text=True, timeout=180,
    )
    if execution.returncode:
        raise RuntimeError(f"Typed W11 replay failed: {execution.stderr or execution.stdout[-2000:]}")
    replies = [json.loads(line) for line in execution.stdout.splitlines()]
    cases = {}
    expected_refusals = {}
    for name, packet, _, i, refused in records:
        proposal = arithmetic(packet, i)
        if proposal["failed_tail_checks"] != ([refused] if refused else []):
            raise ValueError(f"The independent rational check disagrees for {name}")
        cases[name] = {"arithmetic": proposal}
        expected_refusals[name] = refused
    for (name, part, packet, raw, i, rule, mode), reply in zip(queries, replies, strict=True):
        if part == "mean_proof" and expected_refusals[name]:
            if reply != {"accepted": False}:
                raise ValueError(f"Foreign tail inputs were not refused for {name}")
            outcome = {"packet_sha256": sha(raw), "root": packet["roots"][i], "rule": rule, "accepted": False}
        else:
            outcome = positive_reply(reply, packet, raw, i, rule, mode)
        cases[name][part] = outcome

    destination.mkdir(parents=True)
    for name, _, raw, _, _ in records:
        (destination / (name + ".json")).write_bytes(raw)
    report = {
        "format": "geolean-fixed-bounded-mean-replay/1", "reference_sha256": sha(original_raw),
        "dependency_lock_sha256": sha(lock), "runtime_harness_sha256": sha(HARNESS.read_bytes()),
        "compiler": subprocess.check_output([*lean, "--version"], cwd=ROOT, text=True).strip(),
        "compiler_commit": revision,
        "cases": cases,
    }
    (destination / "replay.json").write_bytes(canonical(report) + b"\n")
    print(f"Replayed {len(cases)} coverage cases and {len(queries)} typed views and proofs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    replay(args.lake, args.destination)


if __name__ == "__main__":
    main()
