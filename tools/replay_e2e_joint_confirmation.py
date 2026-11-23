#!/usr/bin/env python3
"""Replay the retained four-target confirmation tape and its frozen design."""

import argparse
import base64
from datetime import datetime
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import tarfile
from tempfile import TemporaryDirectory
from time import monotonic

from geolean.core.budget import Limits
from geolean.core.codec import decode, raw_digest
from geolean.core.lean_audit import audit

ROOT = Path(__file__).resolve().parents[1]
INPUTS = ROOT / "tests/fixtures/e2e_joint_confirmation"
MODULE = "GeoLean.Statistics.RegisteredJointConfirmation"
FIXTURE = "tests/lean/accept/RegisteredJointConfirmation.lean"
HARNESS = "tests/lean/support/RegisteredJointConfirmationReplay.lean"
ORIGINAL_COMMIT = "70bedd863f9854d7c922280b2efc7a35a4ca5fca"
ORIGINAL_DIGESTS = {
    "registration.json": "sha256:4463ba7b11b1112b034233b75f06615e73d0fbe12534dc87bc6e5c116c4216c2",
    "attempt.json": "sha256:06febbb467ac3bb722d56d7c2da76b330b3d998bedc6f724d8e87eed83f835d3",
    "collection.json": "sha256:7b4f76ee6c509afc151284fc1a12ecdd3777eb7f75493b9e51cbf939be640474",
    "report.json": "sha256:9910dda947ce0fa87726c9367ae1ead58d79d1cbe6f9f432fc60bc06ecf9003d",
    "protocol.json": "sha256:43a471fef5d10b04bacbb1bd4b4f92008f435af66db4b3c06f15d291d0c329fe",
    "fit-request.json": "sha256:e299c9bdca865a8a24e047582e85b538138e51124cac009d28fcc8b3ce7954c5",
}
AUDITS = tuple(f"GeoLean.RegisteredJointFixture.{name}" for name in (
    "original_accepted", "four_target_coverage", "reported_four_target_containment", "original_study_joint_warrant",
    "changed_count_refused", "changed_stopping_refused",
))
LIMITS = Limits(bytes=131072, string_chars=131072)
CAMPAIGNS, ROWS, ROW_BYTES = 20, 256, 17


def require(condition, message):
    if not condition:
        raise ValueError(message)


def originals():
    registration = INPUTS / "registration.json"
    with registration.open("rb") as stream:
        documents = {registration.name: stream.read(LIMITS.bytes + 1)}
    with tarfile.open(INPUTS / "retained-record.tar.gz", "r|gz") as archive:
        for member in archive:
            require(member.name in ORIGINAL_DIGESTS and member.name not in documents
                    and member.isfile() and member.size <= LIMITS.bytes, "Invalid retained-record member")
            documents[member.name] = archive.extractfile(member).read()
    require({name: raw_digest(raw) for name, raw in documents.items()} == ORIGINAL_DIGESTS,
            "Retained originals do not match the archived source identities")
    return documents


def check_capture(registration, attempt, capture):
    pin = ORIGINAL_DIGESTS["registration.json"]
    require(attempt["registration"] == capture["registration"] == pin, "Wrong capture registration")
    encoded = capture["tape_base64"]
    tape = base64.b64decode(encoded, validate=True)
    require(base64.b64encode(tape).decode("ascii") == encoded, "Noncanonical tape encoding")
    require(len(tape) == attempt["bytes"] == capture["bytes"] == CAMPAIGNS * ROWS * ROW_BYTES,
            "Wrong capture or attempt size")
    require(raw_digest(tape) == capture["tape_sha256"], "Wrong tape digest")
    frozen, started, captured = map(datetime.fromisoformat, (
        registration["frozen_utc"], attempt["started_utc"], capture["captured_utc"],
    ))
    require(frozen < started <= captured and capture["source"] == "os.urandom",
            "Inconsistent retained chronology or source metadata")
    return tape


def diagnostic_interval(wins):
    def bound(k, threshold, lower):
        low, high = Fraction(0), Fraction(1)
        for _ in range(32):
            p = (low + high) / 2
            cdf = sum(comb(CAMPAIGNS, j) * p**j * (1 - p)**(CAMPAIGNS - j) for j in range(k + 1))
            if cdf > threshold:
                low = p
            else:
                high = p
        return low if lower else high

    return (bound(wins - 1, Fraction(39, 40), True) if wins else Fraction(0),
            bound(wins, Fraction(1, 40), False) if wins < CAMPAIGNS else Fraction(1))


def check_design(design):
    bad = Fraction(sum(comb(ROWS, count) * 99**count * 29**(ROWS - count)
                       for count in range(ROWS + 1) if count < 175 or count > 221), 128**ROWS)
    a, b = Fraction(2), Fraction(8, 5)
    bound = ((99 * a + 29) / 128)**ROWS / a**222 + ((99 + 29 * b) / 128)**ROWS / b**82
    require(Fraction(design["exact_bad_count_probability"]) == bad
            and Fraction(design["proved_shared_tail_upper"]) == bound
            and bad <= bound <= Fraction(1, 80), "Frozen tail probabilities disagree")


def check_campaign_digests(registration, tape, report):
    science = registration["science"]
    outputs = {}
    for history in ("history_gradual", "history_pulsed"):
        values = map(Fraction, science["branches"][history]["numerical"])
        outputs[history] = ("|".join(f"{value.numerator}/{value.denominator}" for value in values) + "\n").encode()

    counts = []
    campaign_bytes = ROWS * ROW_BYTES
    for index, name in enumerate(registration["design"]["all_campaign_ids"]):
        campaign = report["all_campaigns"][name]
        chunk = tape[index * campaign_bytes:(index + 1) * campaign_bytes]
        require(raw_digest(chunk) == campaign["tape_sha256"], f"Wrong tape slice for {name}")
        count, row_hash = 0, hashlib.sha256()
        for offset in range(0, len(chunk), ROW_BYTES):
            row = chunk[offset:offset + ROW_BYTES]
            gradual = row[16] % 128 < 99
            count += gradual
            row_hash.update(row + outputs["history_gradual" if gradual else "history_pulsed"])
        if "rows_and_outputs_sha256" in campaign:
            require("sha256:" + row_hash.hexdigest() == campaign["rows_and_outputs_sha256"],
                    f"Wrong retained row-output digest for {name}")
        counts.append(count)
    require(tuple(map(Fraction, report["binomial_95pct_diagnostic_interval"]))
            == diagnostic_interval(report["successful_campaigns"]), "Wrong realized binomial interval")
    return counts


def replay(lake, seconds):
    deadline = monotonic() + seconds

    def run(*args, reject=None):
        result = subprocess.run([lake, *args], cwd=ROOT, text=True, capture_output=True,
                                timeout=max(0, deadline - monotonic()))
        diagnostic = result.stdout + result.stderr
        if reject:
            require(result.returncode == 1 and reject in diagnostic, diagnostic)
        elif result.returncode:
            raise RuntimeError(diagnostic)
        return result.stdout

    documents = originals()
    registration, attempt, capture, report = (decode(documents[name + ".json"], LIMITS)
                                               for name in ("registration", "attempt", "collection", "report"))
    tape = check_capture(registration, attempt, capture)
    check_design(registration["design"])
    counts = check_campaign_digests(registration, tape, report)

    run("build", "+" + MODULE)
    compiler = run("env", "lean", "--githash").strip()
    lean = ("env", "lean", "-j", "1", "--tstack=65536")
    with TemporaryDirectory(prefix="geolean-joint-confirmation-") as directory:
        output = Path(directory)
        for name, raw in documents.items():
            (output / name).write_bytes(raw)
        (output / "tape.bin").write_bytes(tape)
        proof = output / "RegisteredJointFixture.olean"
        result = run(*lean, "-o", str(proof), FIXTURE)
        declarations = audit(result, AUDITS)
        require(all(item["passed"] for item in declarations.values()), result)
        object_digest = raw_digest(proof.read_bytes())
        command = (*lean, "--run", HARNESS, directory, ORIGINAL_DIGESTS["registration.json"],
                   capture["tape_sha256"], ORIGINAL_DIGESTS["protocol.json"], ORIGINAL_DIGESTS["fit-request.json"])
        result = run(*command)
        require(result.splitlines() == [",".join(map(str, counts)), str(report["successful_campaigns"])],
                "Lean and host campaign counts disagree")
        fit_path = output / "fit-request.json"
        wrong_prior = decode(documents[fit_path.name], LIMITS)
        wrong_prior["history_prior"]["history_gradual"] = "1/1"
        fit_path.write_text(json.dumps(wrong_prior), encoding="ascii")
        run(*command, reject="Fitting or partition binding rejected")
        fit_path.write_bytes(documents[fit_path.name])

        altered = report["all_campaigns"]["campaign-01"]["intervals"]["diffusion_qoi"]
        altered[1] = "1/11"
        (output / "report.json").write_text(json.dumps(report), encoding="ascii")
        run(*command, reject="Campaign report rejected")

        failed = decode(documents["report.json"], LIMITS)
        campaign = failed["all_campaigns"]["campaign-01"]
        del campaign["rows_and_outputs_sha256"]
        campaign["error"] = "retained execution error control"
        (output / "report.json").write_text(json.dumps(failed), encoding="ascii")
        run(*command, reject="Campaign report rejected")

        campaign["joint_success"] = False
        failed["successful_campaigns"] -= 1
        failed["all_row_references_verified"] = False
        failed["diagnostic_passed"] = False
        failed["binomial_95pct_diagnostic_interval"] = [
            f"{endpoint.numerator}/{endpoint.denominator}" for endpoint in diagnostic_interval(failed["successful_campaigns"])
        ]
        (output / "report.json").write_text(json.dumps(failed), encoding="ascii")
        result = run(*command)
        require(result.splitlines() == [",".join(map(str, counts)), str(failed["successful_campaigns"])],
                "A failed campaign changed the tape counts or remained credited")

    return {
        "format": "geolean-local-joint-confirmation/1",
        "original_commit": ORIGINAL_COMMIT,
        "original_bytes": ORIGINAL_DIGESTS,
        "lean_commit": compiler,
        "lake_manifest_sha256": raw_digest((ROOT / "lake-manifest.json").read_bytes()),
        "proof_source_sha256": raw_digest((ROOT / FIXTURE).read_bytes()),
        "proof_object_sha256": object_digest,
        "replay_source_sha256": raw_digest((ROOT / HARNESS).read_bytes()),
        "checker_source_sha256": raw_digest((ROOT / "lean/GeoLean/Statistics/RegisteredJointConfirmation.lean").read_bytes()),
        "finite_law_source_sha256": raw_digest((ROOT / "lean/GeoLean/Statistics/CoupledJointCoverage.lean").read_bytes()),
        "audit": declarations,
        "changed_campaign_interval_refused": True,
        "false_success_for_failed_campaign_refused": True,
        "failed_campaign_retained_without_success": True,
        "changed_fit_prior_refused": True,
        "nominal_minimum_rows": 254,
        "rows_per_campaign": ROWS,
        "tape_sha256": capture["tape_sha256"],
        "gradual_counts": counts,
        "successful_campaigns": report["successful_campaigns"],
        "attempted_campaigns": report["attempted_campaigns"],
        "binomial_95pct_diagnostic_interval": report["binomial_95pct_diagnostic_interval"],
        "modeled_simultaneous_lower": "19/20",
        "remaining_premises": ["uniform product law for rows", "frozen scientific reference enclosures",
                               "independent tape custody and acquisition", "shared-FEM candidate binding"],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", default="lake")
    parser.add_argument("--seconds", default=180, type=int)
    args = parser.parse_args()
    print(json.dumps(replay(args.lake, args.seconds), indent=2, sort_keys=True))
