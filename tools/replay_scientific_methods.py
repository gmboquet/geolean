#!/usr/bin/env python3
"""Compare GeoLean's typed method dispatcher with the retained fixed corpus."""

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
PREFIX = "research/semantic-bridge/scientific-methods/"
HARNESS = ROOT / "tests/lean/support/MethodRuntimeHarness.lean"
PROVENANCE = ROOT / "provenance/source.json"


def sha(raw):
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def encoded(value):
    return json.dumps(value, separators=(",", ":")).encode()


def retained_corpus(archive_path):
    with tarfile.open(archive_path, "r:gz") as archive:
        corpus = gzip.decompress(archive.extractfile(PREFIX + "corpus.json.gz").read())
        reference = json.load(archive.extractfile(PREFIX + "method-report-macos.json"))
    if sha(corpus) != reference["corpus_sha256"]:
        raise ValueError("Retained method corpus does not match its reference report")
    subjects = json.loads(corpus)
    rows = reference["results"]
    if len(subjects) != len(rows) or len({case["label"] for case in subjects}) != len(subjects):
        raise ValueError("Retained method cases and reference results disagree")
    return subjects, rows, sha(corpus)


def frame(case):
    fields = [str(case["limits"][key]) for key in ("bytes", "depth", "nodes", "string_chars")]
    control = case["control"]
    fields.extend((
        str(case["graph_depth"]), str(case["fuel"]), case["raw_hex"],
        encoded([control[0], control[1], control[5]]).hex(),
        encoded(case["approval"]).hex(), case["mode"],
    ))
    return "\t".join(fields) + "\n"


def replay(lake):
    provenance_raw = PROVENANCE.read_bytes()
    provenance = json.loads(provenance_raw)
    archive = ROOT / provenance["archive"]["path"]
    archive_hash = sha(archive.read_bytes())
    harness_hash = sha(HARNESS.read_bytes())
    if archive_hash != "sha256:" + provenance["archive"]["sha256"]:
        raise ValueError("Retained proof sources archive does not match its pinned digest")
    subjects, recorded, corpus_hash = retained_corpus(archive)
    for case, reference in zip(subjects, recorded):
        if (case["label"], case["mode"], sha(bytes.fromhex(case["raw_hex"]))) != (
            reference["label"], reference["mode"], reference["packet_sha256"],
        ):
            raise ValueError(f"Retained input identity differs for {case['label']}")

    subprocess.run([lake, "build", "GeoLean"], cwd=ROOT, check=True)
    compiler = subprocess.check_output([lake, "env", "lean", "--version"], cwd=ROOT, text=True).strip()
    if provenance["lean_commit"][:12] not in compiler:
        raise ValueError(f"Unexpected Lean compiler {compiler}")
    run = subprocess.run(
        [lake, "env", "lean", "-j", "1", "--tstack=65536", "--run", str(HARNESS.relative_to(ROOT))],
        input="".join(map(frame, subjects)), cwd=ROOT, text=True, capture_output=True, timeout=180,
    )
    if run.returncode or run.stderr:
        raise RuntimeError(f"Method fixture harness failed: {run.stderr or run.stdout[-2000:]}")
    replies = [json.loads(line) for line in run.stdout.splitlines()]
    if len(replies) != len(subjects):
        raise ValueError(f"Expected {len(subjects)} method fixture replies, got {len(replies)}")

    results = []
    counts = Counter()
    proved = set()
    for case, reference, observed in zip(subjects, recorded, replies):
        if observed != reference["expected"]:
            raise ValueError(f"Typed method outcome differs for {case['label']}")
        accepted = observed["accepted"]
        hashes_confirmed = None
        if accepted:
            hashes_confirmed = all(sha(row["preimage"].encode("ascii")) == row["declared"]
                                   for row in observed["requests"])
            if case["mode"] == "proof":
                proved.add(observed["rule"])
        if hashes_confirmed != reference["hashes_confirmed"]:
            raise ValueError(f"Host hash comparison differs for {case['label']}")
        counts[f"{case['mode']}_{'accepted' if accepted else 'rejected'}"] += 1
        results.append({
            "label": case["label"], "mode": case["mode"], "accepted": accepted,
            "packet_sha256": reference["packet_sha256"],
            "reply_sha256": sha(encoded(observed)), "hashes_confirmed": hashes_confirmed,
        })

    if (provenance_raw != PROVENANCE.read_bytes() or archive_hash != sha(archive.read_bytes())
            or harness_hash != sha(HARNESS.read_bytes())):
        raise ValueError("Corpus or harness changed during replay")
    return {
        "format": "geolean-fixed-method-replay/1",
        "scope": "Executable typed method replay against retained reference expectations",
        "per_packet_kernel_artifact": False,
        "production_admitted": False,
        "compiler": compiler,
        "archive_sha256": archive_hash,
        "corpus_sha256": corpus_hash,
        "source_manifest_sha256": sha(provenance_raw),
        "harness_sha256": harness_hash,
        "cases": len(subjects),
        "counts": dict(sorted(counts.items())),
        "accepted_proof_rules": sorted(proved),
        "results": results,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake", help="Pinned Lake executable")
    parser.add_argument("--output", type=Path, required=True, help="New JSON report path")
    args = parser.parse_args()
    report = replay(args.lake)
    with args.output.open("x", encoding="utf-8") as output:
        json.dump(report, output, indent=2, sort_keys=True)
        output.write("\n")
    print(f"Matched {report['cases']} fixtures and {len(report['accepted_proof_rules'])} rules")


if __name__ == "__main__":
    main()
