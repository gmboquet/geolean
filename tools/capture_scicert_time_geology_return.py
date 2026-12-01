"""Capture exact v2 Time–Geology replay and prepare the unsigned origin payload."""

import argparse
from collections import Counter
from contextlib import suppress
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import time_ns

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from tools import replay_scicert_time_geology_publication as replay
from tools.approved_publication_replay import _MAX_LOG, _MAX_PROOF
from tools.prepare_scicert_time_geology_request import _pinned


CAPTURE = "geolean-time-geology-return-capture/2"
_CODE = "TIME_GEOLOGY_RETURN_CAPTURE"
_AXIOMS = re.compile(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", re.M)
_PROOFS = {"proof_source_sha256": ("proof.lean", _MAX_PROOF),
           "proof_object_sha256": ("proof.olean", _MAX_PROOF),
           "axiom_log_sha256": ("axioms.log", _MAX_LOG)}
_COMMAND_ROLES = ("proof_environment_sha256", "compiler_sha256", "fixture_sha256",
                  "proof_source_sha256", "proof_object_sha256")


def _document(stage, name, body):
    raw = canonical(body, replay._META)
    with (stage / name).open("xb") as stream:
        stream.write(raw)
    return raw_digest(raw)


def _checked_report(directory, selected, request_sha256):
    code = _CODE + "_REPORT"
    report_raw = replay._load(directory / "report.json", code=code)
    report = replay._fields(replay._json(report_raw, code), (
        "format", "task_id", "status", "exit_code", "request_sha256", "context", *replay._SIGNED,
        *_PROOFS, "named_axiom_audits",
    ), code)
    require((report["format"], report["task_id"], report["status"], report["request_sha256"]) ==
            (replay.REPORT_V2, replay.TASK, "COMPLETED", request_sha256)
            and type(report["exit_code"]) is int and report["exit_code"] == 0
            and all(report[role] == selected[role] for role in ("context", *replay._SIGNED)), code)
    proof_pins = {role: report[role] for role in _PROOFS}
    require(all(map(replay._pin, proof_pins.values())) and len(set(proof_pins.values())) == len(proof_pins), code)
    log = None
    for role, (name, limit) in _PROOFS.items():
        original = _pinned(directory / name, proof_pins[role], limit)
        if role == "axiom_log_sha256":
            log = original.decode("utf-8", errors="strict")
    names = replay.DECLARATIONS_V2
    audits = audit(log, names.values())
    require(Counter(_AXIOMS.findall(log)) == Counter(names.values()) and all(row["passed"] for row in audits.values()),
            _CODE + "_AXIOMS")
    require(report["named_axiom_audits"] == {role: {"declaration": name, **audits[name]}
                                             for role, name in names.items()}, _CODE + "_AXIOMS")
    return proof_pins, {role: audits[name] for role, name in names.items()}, raw_digest(report_raw)


def capture(*, request, request_sha256, proof_environment, origin_issuer, review_issuer, output):
    """Run the independently selected kernel replay and write unsigned signing inputs."""
    request = Path(request)
    root = request.parent.resolve(strict=True)
    request = root / request.name
    raw_request = _pinned(request, request_sha256)
    selected = replay._request(raw_request)
    context = selected["context"]
    require(selected["format"] == replay.REQUEST_V2
            and all(type(name) is str and 0 < len(name) <= 128 and name.isprintable()
                    and name.strip() == name for name in (origin_issuer, review_issuer))
            and origin_issuer != review_issuer, _CODE + "_SELECTION")
    environment = Path(proof_environment).resolve(strict=True)
    output = Path(output)
    output = output.parent.resolve(strict=True) / output.name
    code = _CODE + "_OUTPUT"
    require(not output.exists() and not output.is_symlink() and not output.is_relative_to(environment)
            and not output.is_relative_to(root), code)
    with TemporaryDirectory(prefix=".time-geology-return-", dir=output.parent) as scratch:
        stage = Path(scratch) / "capture"
        stage.mkdir(mode=0o700)
        proof = stage / "replay"
        proof.mkdir(mode=0o700)
        command = [
            sys.executable, "-E", "-s", "-m", "tools.replay_scicert_time_geology_publication",
            "--request", str(request), "--output-directory", str(proof), "--proof-environment", str(environment),
        ]
        start = time_ns() // 1_000_000_000
        require(context["evidence_available_at"] <= start, _CODE + "_CLOCK")
        process = subprocess.run(command, cwd=Path(__file__).resolve().parents[1],
                                 stdin=subprocess.DEVNULL, capture_output=True, timeout=300, check=False)
        finish = time_ns() // 1_000_000_000
        require(process.returncode == 0, _CODE + "_REPLAY",
                process.stderr[-2048:].decode("utf-8", errors="replace"))
        require(start <= finish and _pinned(request, request_sha256) == raw_request, _CODE + "_CHANGED")
        proof_pins, audits, report_pin = _checked_report(proof, selected, request_sha256)
        shared = {**context, **{role: selected[role] for role in replay._SIGNED if role != "remaining_premises"},
                  **proof_pins, "fixture_sha256": selected["inputs"]["fixture"]["sha256"]}
        shared["command_sha256"] = _document(stage, "command.json", {
            "format": replay.PREFIX + "-command/2", **{role: shared[role] for role in _COMMAND_ROLES}, "argv": command,
        })
        replay_pin = _document(stage, "checked-replay.json", {
            "format": replay.PREFIX + "-checked-replay/2", "status": "COMPLETED", **shared,
            "exit_code": 0, "started_at": start, "finished_at": finish, "named_axiom_audits": audits,
        })
        handoff_pin = _document(stage, "handoff.json", {
            "format": replay.PREFIX + "-handoff/2", "task_id": replay.TASK, "status": "COMPLETED", **shared,
            "replay_sha256": replay_pin, "origin_issuer": origin_issuer, "review_issuer": review_issuer,
            "remaining_premises": selected["remaining_premises"],
        })
        origin_pin = _document(stage, "origin-payload.json", {
            "format": replay.PREFIX + "-handoff-origin/2", "handoff_sha256": handoff_pin,
            "publication_sha256": context["publication_sha256"], "replay_sha256": replay_pin,
        })
        receipt = {"format": CAPTURE, "task_id": replay.TASK, "status": "OBSERVED_REPLAY_AWAITING_ORIGIN_SIGNATURE",
                   "request_sha256": request_sha256, "runner_report_sha256": report_pin, "handoff_sha256": handoff_pin,
                   "replay_sha256": replay_pin, "origin_payload_sha256": origin_pin,
                   "formal_handoff_authenticated": False, "field_qualification_established": False}
        _document(stage, "capture.json", receipt)
        output.mkdir(mode=0o700)
        try:
            stage.rename(output)
        except OSError:
            with suppress(OSError):
                output.rmdir()
            raise
    return receipt


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("request", "proof-environment", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("request-sha256", "origin-issuer", "review-issuer"):
        parser.add_argument("--" + name, required=True)
    try:
        result = capture(**vars(parser.parse_args(argv)))
    except (OSError, VerificationError, KeyError, TypeError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    print(canonical(result, replay._META).decode("ascii"))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
