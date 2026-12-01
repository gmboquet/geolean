#!/usr/bin/env python3
"""Publish development bindings from already committed GeoLean evidence."""

import argparse
import hashlib
import json
from pathlib import PurePosixPath
import re
import subprocess

from work_plan import MANIFEST, ROOT, build_register, task_commits


STATUS = "IMPLEMENTED_WITH_VALIDATION_PLACEHOLDER"
HANDOFFS = "release/formal-handoffs"
PROOF_STEPS = (
    "SCOPE", "FIXTURE-POSITIVE", "FIXTURE-NEGATIVE",
    "REPLAY-POSITIVE", "REPLAY-NEGATIVE", "AUDIT",
)


def git(*arguments):
    return subprocess.check_output(["git", *arguments], cwd=ROOT)


def reference(filename, revision, original):
    return {
        "path": filename,
        "revision": revision,
        "sha256": f"sha256:{hashlib.sha256(original).hexdigest()}",
    }


def retained_result(identifier, artifact, completed):
    revision = completed[identifier]
    directory = f"{HANDOFFS}/{artifact}/"
    changed = git("diff-tree", "--no-commit-id", "--name-only", "-r", revision, "--", directory)
    files = changed or git("ls-tree", "-r", "--name-only", revision, "--", directory)
    matches = []
    for filename in files.decode().splitlines():
        if not filename.endswith(".json"):
            continue
        original = git("show", f"{revision}:{filename}")
        if json.loads(original).get("task") == identifier:
            matches.append(reference(filename, revision, original))
    if not matches:
        # Some historical task commits retained the publication's digest in the message only.
        message = git("show", "-s", "--format=%B", revision).decode()
        names = set(re.findall(rf"{re.escape(directory)}[^\s]+\.json", message))
        for filename in sorted(names):
            restored = git("log", "-1", "--format=%H", "--", filename).decode().strip()
            if restored:
                original = git("show", f"{restored}:{filename}")
                ref = reference(filename, restored, original)
                if ref["sha256"].removeprefix("sha256:") in message and json.loads(original).get("task") == identifier:
                    matches.append({**ref, "task_revision": revision})
    if len(matches) != 1:
        raise ValueError(f"{identifier} has {len(matches)} matching retained results at {revision}")
    return {"task": identifier, **matches[0]}


def proof_evidence(key, completed):
    evidence = {
        step.lower().replace("-", "_"): retained_result(f"{key}-{step}", key, completed)
        for step in PROOF_STEPS
    }
    for direction in ("positive", "negative"):
        replay = evidence[f"replay_{direction}"]
        fixture = evidence[f"fixture_{direction}"]
        selected = json.loads(git("show", f"{replay['revision']}:{replay['path']}")).get("fixture")
        if isinstance(selected, dict) and selected.get("path") == fixture["path"]:
            if selected.get("sha256", fixture["sha256"]) != fixture["sha256"]:
                original = git("show", f"{selected['revision']}:{selected['path']}")
                ref = reference(selected["path"], selected["revision"], original)
                if ref["sha256"] != selected["sha256"]:
                    raise ValueError(f"{replay['task']} selected a different fixture digest")
                evidence[f"fixture_{direction}_selected_by_replay"] = ref
    return evidence


def build_record(identifier, supplement=None):
    tasks = build_register()
    key = identifier.removesuffix("-BIND-REQUEST").removesuffix("-HANDOFF")
    binding = f"{key}-BIND-REQUEST"
    handoff = f"{key}-HANDOFF"
    if identifier not in (binding, handoff) or binding not in tasks:
        raise ValueError(f"{identifier} has no registered candidate binding and handoff")
    manifest = json.loads(MANIFEST.read_bytes())
    artifact = next(entry for entry in manifest["artifacts"] if entry["id"] == key)
    completed = task_commits()
    missing = set(tasks[identifier].depends) - completed.keys()
    if missing:
        raise ValueError(f"Unfinished prerequisites for {identifier}: {', '.join(sorted(missing))}")

    record = {"schema": "geolean-development-formal-task/1", "task": identifier, "status": STATUS}
    if identifier == binding:
        request, *publications = tasks[binding].external_depends
        record.update({
            "interface": {
                "manifest_sha256": f"sha256:{hashlib.sha256(MANIFEST.read_bytes()).hexdigest()}",
                "contract": manifest["format"],
                "requested_scope": artifact["proof_scope"],
            },
            "implementation_evidence": proof_evidence(key, completed),
            "upstream_handoffs": {
                upstream: retained_result(f"{upstream}-HANDOFF", upstream, completed)
                for upstream in artifact["proof_prerequisites"]
            },
            "original_roles_to_replace": {"request": request, "publications": publications},
            "application_boundary": (
                "The audited theorem, observed results and residual premises are scoped to the pinned "
                "evidence. The upstream artifacts establish the available formal interfaces on their own "
                "inputs. Compatibility of those interfaces on the original application remains to be checked."
            ),
        })
        if supplement:
            selected = PurePosixPath(supplement)
            if selected.is_absolute() or ".." in selected.parts or not supplement.startswith(f"{HANDOFFS}/{key}/"):
                raise ValueError("Select a supplemental record inside the task's handoff directory")
            revision = git("log", "-1", "--format=%H", "--", supplement).decode().strip()
            original = git("show", f"{revision}:{supplement}")
            record["supplemental_evidence"] = reference(supplement, revision, original)
    else:
        bound = retained_result(binding, key, completed)
        original = json.loads(git("show", f"{bound['revision']}:{bound['path']}"))
        if original.get("schema") != record["schema"] or original.get("status") != STATUS:
            raise ValueError(f"{binding} is not a development placeholder")
        record["request_binding"] = bound

    record["empirical_validation"] = {
        "status": "PENDING_ORIGINAL_REPLAY",
        "intake": f"GEOLEAN-IN-{key.removeprefix('GL-')}",
        "consumers": [*artifact["scicert_task_inputs"], *(f"{check}-RUN" for check in artifact["scicert_checks"])],
        "required_result": (
            "Reopen the exact registered request, original publication and matching upstream inputs. "
            "Select the approved compiler and imports, observe the scoped original and adverse replays, "
            "check the exact named declarations and compare the empirical result with the registered criteria. "
            "Retain any remaining premises or adverse finding."
        ),
    }
    return key, record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", help="Registered BIND-REQUEST or HANDOFF task")
    parser.add_argument("--supplement", help="Committed case-specific evidence for a request binding")
    parser.add_argument("--verify", action="store_true", help="Check the existing file against committed evidence")
    args = parser.parse_args()
    identifier = args.task.upper()
    binding = identifier.endswith("-BIND-REQUEST")
    if args.supplement and not binding:
        parser.error("Attach supplemental evidence at the request binding")
    try:
        key, record = build_record(identifier, args.supplement)
        filename = f"{HANDOFFS}/{key}/development-{'binding' if binding else 'handoff'}.json"
        output = ROOT / filename
        expected = json.dumps(record, indent=2, sort_keys=True) + "\n"
        if args.verify:
            if output.read_text() != expected:
                raise ValueError(f"{filename} differs from the registered development evidence")
        else:
            with output.open("x") as destination:
                destination.write(expected)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
    print(filename)


if __name__ == "__main__":
    main()
