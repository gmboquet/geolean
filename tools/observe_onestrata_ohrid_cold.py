#!/usr/bin/env python3
"""Observe one cold Lake Ohrid checkpoint replay with held-source access denied."""
import argparse
from datetime import datetime, timezone
from errno import EACCES, EPERM
from hashlib import file_digest
import json
from pathlib import Path
import platform
import shutil
import subprocess
import time

from check_onestrata_ohrid_source_selection import require

INPUT = "sha256:3e98e1e09a75b1972c65f69ef396e69223666bad6d24ef8cdd3b3a066d3cc7d6"
MARGINALS = "sha256:9c46216175071a29f0aeb80a32ff74dd3eff03b0ff5eb6f3717cddff9b3e5ebb"
WORDS = "sha256:20947714a70766eab88b3688505c6678c66e1702fa4b247b4eff47b798e710f5"
LAUNCHER = "sha256:a4e6ffc3126e05a37248a0e4b9152319e2a065f99f2694a05f48a8e39b4e419e"
PROVENANCE = Path("provenance/onestrata-r01/lake-ohrid")
CAPTURE = Path("tools/capture_onestrata_ohrid_forecast.py")
INSTALL = Path("/usr/bin/sandbox-exec")
PROBE = f"""
import json
from pathlib import Path
import socket
import sys

refusals = {{}}
for original in sys.argv[1:]:
    try:
        with Path(original).open("rb"):
            raise RuntimeError("outcome source opened under the worker policy")
    except PermissionError as error:
        assert error.errno in ({EACCES}, {EPERM})
        refusals[Path(original).name] = error.errno
try:
    with socket.socket() as connection:
        connection.connect(("127.0.0.1", 9))
except PermissionError as error:
    assert error.errno in ({EACCES}, {EPERM})
    refusals["localhost_network"] = error.errno
else:
    raise RuntimeError("network connected under the worker policy")
print(json.dumps(refusals, sort_keys=True))
"""


def digest(path):
    with path.open("rb") as raw:
        return "sha256:" + file_digest(raw, "sha256").hexdigest()


def record(path):
    return {"file": path.name, "bytes": path.stat().st_size, "sha256": digest(path)}


def write_json(path, value):
    with path.open("x") as f:
        f.write(json.dumps(value, indent=2, sort_keys=True) + "\n")


def policy(stage, python, packages, source, checkpoint, metadata):
    allowed = "\n".join([*(f"(subpath {json.dumps(str(path))})"
                             for path in (stage, python.parent.parent, packages, source, checkpoint)),
                           f"(literal {json.dumps(str(metadata))})"])
    local_roots = f'(require-any (subpath "/private/tmp") (subpath {json.dumps(str(Path.home().resolve()))}))'
    return f"""(version 1)
(allow default)
(deny network*)
(deny file-read-data (require-all
  {local_roots}
  (require-not (require-any
{allowed}))))
(deny file-write* (require-all
  {local_roots}
  (require-not (subpath {json.dumps(str(stage))}))))
"""


def observe(args):
    stage = args.output
    stage.mkdir()
    coded = stage / "code"
    for path in (CAPTURE, CAPTURE.with_name("check_onestrata_ohrid_source_selection.py"),
                 PROVENANCE / "source-selection.json", PROVENANCE / "fit-control-observations.json",
                 PROVENANCE / "checkpoint-selection.json"):
        staged = coded / path
        staged.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(args.producer_worktree / path, staged)
    launcher = coded / CAPTURE
    require(digest(launcher) == LAUNCHER, "unexpected captured producer launcher")
    frozen = stage / "forecast-inputs.json"
    shutil.copyfile(args.forecast_inputs, frozen)
    require(digest(frozen) == INPUT, "unexpected frozen input")
    policy_path = stage / "worker.sb"
    policy_path.write_text(policy(stage, args.python, args.packages, args.source, args.checkpoint, args.metadata))
    env = {"PATH": "/usr/bin:/bin", "PYTHONPATH": str(args.packages), "TMPDIR": str(stage)}
    prefix = [str(INSTALL), "-f", str(policy_path), str(args.python), "-s", "-B"]
    probe = prefix + ["-c", PROBE, str(args.held_census), str(args.held_lab)]
    probe_completed = subprocess.run(probe, cwd=stage, env=env, capture_output=True, check=False)
    (stage / "access-probe.stdout").write_bytes(probe_completed.stdout)
    (stage / "access-probe.stderr").write_bytes(probe_completed.stderr)
    probe_completed.check_returncode()
    denied = json.loads(probe_completed.stdout)
    require(set(denied) == {args.held_census.name, args.held_lab.name, "localhost_network"}
            and all(value in {EACCES, EPERM} for value in denied.values()), "incomplete access probes")

    out = stage / "raw"
    command = prefix + [str(launcher), "capture", "--expected-input-digest", INPUT, "--retain-occurrence-words",
                        str(frozen), str(args.source), str(args.checkpoint), str(args.metadata), str(out)]
    start = datetime.now(timezone.utc).isoformat()
    elapsed = time.monotonic_ns()
    with (stage / "cold.stdout").open("xb") as stdout, (stage / "cold.stderr").open("xb") as stderr:
        capture = subprocess.run(command, cwd=stage, env=env, stdout=stdout, stderr=stderr, check=False)
    elapsed = time.monotonic_ns() - elapsed
    finish = datetime.now(timezone.utc).isoformat()
    capture.check_returncode()
    marginal = out / "unwindowed-checkpoint-marginals.json"
    raw_receipt = out / "forecast-observation.json"
    inner = json.loads(raw_receipt.read_bytes())
    require(digest(marginal) == inner["marginals_sha256"] == MARGINALS and inner["input_sha256"] == INPUT
            and inner["launcher_sha256"] == LAUNCHER, "changed observed forecast or producer")
    factors = inner["occurrence_factors"]
    require(set(factors) == {"date_target", "fossil_target"}, "wrong observed occurrence roster")
    for role, row in factors.items():
        payload = out / row["file"]
        require(digest(payload) == row["sha256"] == WORDS and row["rows"] == 22 and row["columns"] == 7000
                and payload.stat().st_size == row["bytes"] == 22 * 7000 * 4,
                f"changed raw occurrence output: {role}")
    write_json(stage / "cold-observation.json", {
        "format": "geolean-onestrata-ohrid-cold-observation/1",
        "argv": command, "cwd": str(stage), "environment": env,
        "observer_wall_start": start, "observer_wall_finish": finish, "elapsed_nanoseconds": elapsed,
        "exit_status": capture.returncode, "host_platform": platform.platform(),
        "executable": record(args.python.resolve()), "policy_implementation": record(INSTALL),
        "policy": record(policy_path), "access_probe": {"argv": probe, "exit_status": probe_completed.returncode,
                                                        "refusals": denied, "stdout": record(stage / "access-probe.stdout"),
                                                        "stderr": record(stage / "access-probe.stderr")},
        "observed": {"input": record(frozen), "launcher": record(launcher), "producer_receipt": record(raw_receipt),
                     "marginals": record(marginal), "occurrence_factors": factors},
        "stdout": record(stage / "cold.stdout"), "stderr": record(stage / "cold.stderr"),
    })


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("producer_worktree", "forecast_inputs", "python", "packages", "source", "checkpoint",
                 "metadata", "held_census", "held_lab", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    for key, value in vars(args).items():
        if key != "python":
            setattr(args, key, value.resolve())
    observe(args)


if __name__ == "__main__":
    main()
