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


def lean_source_digest():
    paths = sorted((ROOT / "lean").rglob("*.lean"))
    return sha(encoded({path.relative_to(ROOT).as_posix(): sha(path.read_bytes()) for path in paths}))


def replay(lake, lean=None):
    provenance_raw = PROVENANCE.read_bytes()
    provenance = json.loads(provenance_raw)
    archive = ROOT / provenance["replay_archive"]["path"]
    archive_hash = sha(archive.read_bytes())
    harness_hash = sha(HARNESS.read_bytes())
    source_hash = lean_source_digest()
    if archive_hash != "sha256:" + provenance["replay_archive"]["sha256"]:
        raise ValueError("Retained replay archive does not match its pinned digest")
    subjects, recorded, corpus_hash = retained_corpus(archive)
    for case, reference in zip(subjects, recorded):
        if (case["label"], case["mode"], sha(bytes.fromhex(case["raw_hex"]))) != (
            reference["label"], reference["mode"], reference["packet_sha256"],
        ):
            raise ValueError(f"Retained input identity differs for {case['label']}")

    if lean is None:
        subprocess.run([lake, "build", "GeoLean"], cwd=ROOT, check=True)
        command = [lake, "env", "lean"]
    else:
        command = [lean]
    compiler = subprocess.check_output([*command, "--version"], cwd=ROOT, text=True).strip()
    compiler_commit = subprocess.check_output([*command, "--githash"], cwd=ROOT, text=True).strip()
    if provenance["lean_commit"] != compiler_commit:
        raise ValueError(f"Unexpected Lean compiler {compiler}")
    run = subprocess.run(
        [*command, "-j", "1", "--tstack=65536", "--run", str(HARNESS.relative_to(ROOT))],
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
            or harness_hash != sha(HARNESS.read_bytes()) or source_hash != lean_source_digest()):
        raise ValueError("Corpus, harness, or Lean sources changed during replay")
    return {
        "format": "geolean-fixed-method-replay/1",
        "scope": "Executable typed method replay against retained reference expectations",
        "per_packet_kernel_artifact": False,
        "production_admitted": False,
        "compiler": compiler,
        "compiler_commit": compiler_commit,
        "lean_sources_sha256": source_hash,
        "archive_sha256": archive_hash,
        "upstream_archive_sha256": "sha256:" + provenance["archive"]["sha256"],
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
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--lake", default="lake", help="Pinned Lake executable")
    runner.add_argument("--lean", help="Replay directly with this compiler and the current LEAN_PATH")
    parser.add_argument("--output", type=Path, required=True, help="New JSON report path")
    args = parser.parse_args()
    report = replay(args.lake, args.lean)
    with args.output.open("x", encoding="utf-8") as output:
        json.dump(report, output, indent=2, sort_keys=True)
        output.write("\n")
    print(f"Matched {report['cases']} fixtures and {len(report['accepted_proof_rules'])} rules")


if __name__ == "__main__":
    main()
