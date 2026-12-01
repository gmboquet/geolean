#!/usr/bin/env python3
"""Reopen the original Lake Ohrid chart, local clock, releases and cold replay."""
import argparse
from copy import deepcopy
from fractions import Fraction
import gzip
from hashlib import sha256
import io
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import tarfile

from render_onestrata_ohrid_custody import render as render_clock
from render_onestrata_ohrid_fitted_proof import render as render_fitted
from render_onestrata_ohrid_release import render as render_release

ROOT = Path(__file__).resolve().parents[1]
BASE = "provenance/onestrata-r01/lake-ohrid"
R01 = "release/formal-handoffs/GL-PILOT-ONESTRATA-R01"
APPLICATION = R01 + "/lake-ohrid-application"
FITTED = R01 + "/lake-ohrid-fitted-marginal"
TASK = "GL-PILOT-ONESTRATA-R01-BIND-REQUEST"
REVISIONS = {
    "chart": "15049836489cbf633ee0eb4d5aded24ecf81fc4c",
    "clock": "f455f55643208bb5c0b7ad34fd507943b7648c86",
    "issued": "28be4e379ba61d50b20c971548585c5fe79ad793",
    "release": "03763ef283265691c44770b1a2b7875368510928",
    "release_proof": "dda59c78d6a1257c90ab7d30e1a5d4b6e9825643",
    "cold": "df914acabea52e38abfd0d92fcde4b4847635a57",
    "fitted_proof": "3a7d961e087655612b7031496cced253d4a6c9bd",
}
ENVIRONMENT = "sha256:920bb2d432956ea62bb7d2f8c0378b9d5409ce46dd00d2d3ab703ff65fc710c6"
COMPILER = "sha256:e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b"
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
RESERVE_FILES = {"date_target": "reserved-v5-lab.tab.gz", "fossil_target": "diatom-counts.tab.gz"}
RESERVE_ROLES = {"date_target": "v5_laboratory", "fossil_target": "diatom_counts"}
UPSTREAM = {
    "GL-W38-PIL01-HANDOFF": "W38.json",
    "GL-W48-PIL01-HANDOFF": "W48.json",
    "GL-W51-PIL01-HANDOFF": "W51.json",
}


class BindingError(ValueError):
    pass


def require(test, code, detail):
    if not test:
        raise BindingError(f"{code}: {detail}")


def digest(raw):
    return "sha256:" + sha256(raw).hexdigest()


def pin(raw):
    return {"bytes": len(raw), "sha256": digest(raw)}


def match(raw, ref, label):
    require(pin(raw) == {key: ref[key] for key in ("bytes", "sha256")}, "ORIGINAL_MISMATCH", label)
    return raw


def reference_digest(value):
    return value if value.startswith("sha256:") else "sha256:" + value


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def original(rev, name):
    return git("show", f"{rev}:{name}")


def archive_bytes(raw):
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        files = {}
        for member in archive:
            name = PurePosixPath(member.name)
            require(not name.is_absolute() and ".." not in name.parts and member.name not in files,
                    "ARCHIVE_PATH_MISMATCH", member.name)
            if not member.isdir():
                require(member.isfile(), "ARCHIVE_MEMBER_TYPE", member.name)
                files[member.name] = archive.extractfile(member).read()
        return files


def verify_anchored_files(artifacts, revision):
    entries = artifacts if isinstance(artifacts, list) else [
        {"path": name, **ref} for name, ref in artifacts.items()
    ]
    for ref in entries:
        raw = match(original(revision, ref["path"]), ref, ref["path"])
        require((ROOT / ref["path"]).read_bytes() == raw, "CHECKOUT_ORIGINAL_MISMATCH", ref["path"])


def audit_names(named, roster):
    require(set(roster) <= set(named) and all(set(row) <= AXIOMS for row in named.values()),
            "AXIOM_AUDIT_MISMATCH", ", ".join(roster))


def audit_transcript(log):
    pattern = r"'([^']+)' depends on axioms: \[([^]]+)\]"
    names = {name: sorted(item.strip() for item in row.split(",")) for name, row in re.findall(pattern, log)}
    require("error:" not in log and names and all(set(row) <= AXIOMS for row in names.values()),
            "KERNEL_TRANSCRIPT_MISMATCH", "successful checked declarations")
    return names


def verify_objects(raw, expected, scope):
    members = archive_bytes(raw)
    require({name: digest(value) for name, value in members.items()} == expected,
            "COMPILED_OBJECT_MISMATCH", scope)


def verify_application_kernel():
    directory = ROOT / APPLICATION
    source = (directory / "OhridApplication.lean").read_bytes()
    log = (directory / "approved-linux-replay.log").read_bytes()
    transcript = log.decode()
    names = audit_transcript(transcript)
    prefix = "GeoLean.OneStrata.R01.OhridApplication."
    audit_names(names, tuple(prefix + name for name in (
        "fit_and_producer_use_the_same_two_supports",
        "observation_operators_remain_separate",
        "focal_count_charts_use_one_law",
    )))
    records = {name: reference_digest(value) for value, name in re.findall(r"^([a-f0-9]{64})  (\S+)$", transcript, re.M)}
    require(records["OhridApplication.lean"] == digest(source), "JOIN_SOURCE_MISMATCH", "OhridApplication.lean")
    objects = (directory / "approved-linux-objects.tar.gz").read_bytes()
    decoder_key = "imports/GeoLean/Proof/OneStrataDecimal.olean"
    imported = {name: reference_digest(digest_text) for digest_text, name in
                (line.split(maxsplit=1) for line in (directory / "evaluated-imports.sha256").read_text().splitlines())}
    require(all(name + ": OK" in transcript for name in imported),
            "JOIN_IMPORTS_MISMATCH", "the evaluated import pins")
    verify_objects(objects, {"OhridApplication.olean": records["OhridApplication.olean"], decoder_key: imported[decoder_key]}, "combined kernel")
    return {"source": pin(source), "transcript": pin(log), "kernel_object_archive": pin(objects),
            "runner": pin((directory / "replay-approved-linux.sh").read_bytes()),
            "kernel_object_sha256": records["OhridApplication.olean"], "imports": imported,
            "named_axioms": names, "platform": "Linux aarch64", "environment_manifest_sha256": ENVIRONMENT}


def verify_fitted_proof(raw, occurrence, forecast_raw, forward_reference):
    proof = json.loads(raw)
    revision = REVISIONS["fitted_proof"]
    require(proof["task"] == TASK and proof["complete_occurrence_tensor_sha256"] == occurrence
            and proof["fit_forecast_sha256"] == digest(forecast_raw)
            and proof["checkpoint_observation_sha256"] == forward_reference,
            "FITTED_INPUT_MISMATCH", "conditioned forecast and original full occurrence tensor")
    report = json.loads(forecast_raw)
    require(proof["procedure_sha256"] == report["procedure_sha256"]
            == digest(original(REVISIONS["release"], BASE + "/fit-conditioned/procedure.json")),
            "FITTED_PROCEDURE_MISMATCH", "same nominal anchor method")
    verify_anchored_files(proof["artifacts"], revision)
    require(render_fitted(ROOT / BASE).encode() == original(revision, FITTED + "/OriginalFittedMarginal.lean"),
            "FITTED_PROJECTION_MISMATCH", "original indexed float32 and finite path projection")
    log = original(revision, FITTED + "/scoped-kernel-audit.log").decode()
    names = audit_transcript(log)
    require(len(names) == proof["named_kernel_audits"] == 14
            and all(set(row) <= set(proof["recorded_axioms"]) for row in names.values())
            and "tensor refused" in original(revision, FITTED + "/changed-original.log").decode(),
            "FITTED_AUDIT_MISMATCH", "named marginals and changed original control")
    objects = original(revision, FITTED + "/measured-darwin-objects.tar.gz")
    verify_objects(objects, {name: value["sha256"] for name, value in proof["object_members"].items()},
                   "observed Darwin fitted kernel")
    return {"environment": proof["compiler"], "receipt": pin(raw), "objects": pin(objects),
            "checked_declarations": len(names), "scope": proof["original_boundary"]}


def verify_clock(raw, issue, release):
    custody = json.loads(raw)
    require(custody["task_id"] == TASK and custody["upstream"] == "GL-W38-PIL01-HANDOFF"
            and custody["forecast_freeze_commit"] == issue and custody["original_release_commit"] == release,
            "CLOCK_ROLE_MISMATCH", "frozen issue and exact local release")
    require(custody["approved_environment_sha256"] == ENVIRONMENT and custody["compiler_sha256"] == COMPILER,
            "CLOCK_ENVIRONMENT_MISMATCH", custody["task_id"])
    verify_anchored_files(custody["artifacts"], REVISIONS["clock"])
    audit_names(custody["named_axioms"], (
        "GeoLean.OneStrata.R01.OhridStudyCustody.local_issue_precedes_both_releases",
        "GeoLean.OneStrata.R01.OhridStudyCustody.target_at_issue_refused",
    ))
    verify_objects(original(REVISIONS["clock"], BASE + "/approved-linux/custody-objects.tar.gz"), {
        "OhridStudyCustody.olean": custody["ohrid_custody_object_sha256"],
        "imports/GeoLean/Scientific/ForecastChronology.olean": custody["forecast_chronology_object_sha256"],
    }, "original study clock")
    custody_path = BASE + "/OhridStudyCustody.lean"
    require(render_clock().encode() == original(REVISIONS["clock"], custody_path),
            "CLOCK_RECONSTRUCTION_MISMATCH", custody_path)
    issued_at, released_at = (int(git("show", "-s", "--format=%ct", rev)) for rev in (issue, release))
    require(issued_at < released_at, "CLOCK_ORDER_MISMATCH", "local committed timestamps")
    return {"issue_commit": issue, "release_commit": release, "issue_seconds": issued_at,
            "release_seconds": released_at, "scope": custody["chronology_scope"]}


def verify_release_proof(raw):
    proof = json.loads(raw)
    require(proof["task_id"] == TASK and proof["compiler"]["manifest_sha256"] == ENVIRONMENT
            and proof["compiler"]["executable_sha256"] == COMPILER,
            "RELEASE_ENVIRONMENT_MISMATCH", "age and census witnesses")
    verify_anchored_files(proof["artifacts"], REVISIONS["release_proof"])
    audit_names(proof["named_kernel_axioms"], (
        "GeoLean.OneStrata.R01.OhridRelease.original_lab_reduction",
        "GeoLean.OneStrata.R01.OhridRelease.original_census_result",
        "GeoLean.OneStrata.R01.OhridRelease.original_date_band_score_order",
        "GeoLean.OneStrata.R01.OhridFitReference.target_original_decoded",
    ))
    compiler = proof["compiler"]
    verify_objects(original(REVISIONS["release_proof"], BASE + "/approved-linux/objects.tar.gz"), {
        "OhridRelease.olean": compiler["release_object_sha256"],
        "OhridFitReference.olean": compiler["fit_object_sha256"],
        "imports/GeoLean/OneStrata/R01/OhridReleaseOriginals.olean": compiler["release_originals_object_sha256"],
    }, "original release")
    release_projection = original(REVISIONS["release_proof"], BASE + "/released/OhridReleaseOriginals.lean")
    require(render_release().encode() == release_projection,
            "RELEASE_PROJECTION_MISMATCH", "original census and analytical release")
    return proof


def verify_upstream(chart, scope_bundle):
    scopes = {row["task"]: row for row in chart["upstream_exact_scopes"] if row["task"] in UPSTREAM}
    require(set(scopes) == set(UPSTREAM) and set(scope_bundle) == set(UPSTREAM.values()),
            "UPSTREAM_ROSTER_MISMATCH", "W38/W48/W51 publication roles")
    for task, name in UPSTREAM.items():
        publication = json.loads(match(scope_bundle[name], scopes[task]["publication"], task))
        require(publication["task"] == task, "UPSTREAM_ROLE_MISMATCH", task)
    return scopes


def verify_cold(raw, chart_raw):
    cold = json.loads(raw)
    require(cold["task"] == TASK and cold["upstream_application_role"] == "GL-W51-PIL01-HANDOFF",
            "COLD_ROLE_MISMATCH", "same OneStrata candidate")
    match(chart_raw, cold["chart"], "cold chart")
    ref = cold["cold_archive"]
    members = archive_bytes(match(original(REVISIONS["cold"], ref["path"]), ref, "cold archive"))
    require(set(members) == set(cold["cold_archive_members"]), "COLD_ARCHIVE_ROSTER", ref["path"])
    for name, value in members.items():
        match(value, cold["cold_archive_members"][name], name)
    worker = json.loads(members["raw/forecast-observation.json"])
    parent = json.loads(members["cold-observation.json"])
    refusals = json.loads(members["access-probe.stdout"])
    require(parent["exit_status"] == parent["access_probe"]["exit_status"] == 0
            and parent["access_probe"]["refusals"] == refusals
            and refusals == {"diatom-counts.tab": 1, "reserved-v5-lab.tab": 1, "localhost_network": 1},
            "COLD_ACCESS_EVIDENCE_MISMATCH", "named paths and network")
    require("-f" in parent["argv"] and "--retain-occurrence-words" in parent["argv"]
            and "--expected-input-digest" in parent["argv"]
            and parent["argv"][parent["argv"].index("--expected-input-digest") + 1] == worker["input_sha256"],
            "COLD_COMMAND_MISMATCH", "observed argv and expected original request")
    issue = cold["original_issue_evidence"]
    for name in ("first_runtime_receipt", "original_full_occurrence_receipt"):
        ref = issue[name]
        earlier = json.loads(match(original(ref["revision"], ref["path"]), ref, name))
        require(all(earlier[key] == worker[key] for key in
                    ("checkpoint_selection_sha256", "input_sha256", "marginals_sha256", "forward_arguments")),
                "COLD_PRIOR_RECEIPT_MISMATCH", name)
    require(earlier["occurrence_factors"] == worker["occurrence_factors"],
            "COLD_PRIOR_FACTOR_MISMATCH", "published observed occurrence roles")
    for original_role, member in (
        ("frozen_input", "forecast-inputs.json"),
        ("first_observed_marginals", "raw/unwindowed-checkpoint-marginals.json"),
    ):
        reference = issue[original_role]
        saved = match(original(reference["revision"], reference["path"]), reference, original_role)
        require(saved == members[member], "COLD_REPRODUCTION_MISMATCH", original_role)
    require(worker["input_sha256"] == digest(members["forecast-inputs.json"])
            and worker["marginals_sha256"] == digest(members["raw/unwindowed-checkpoint-marginals.json"])
            and worker["launcher_sha256"] == digest(members["code/tools/capture_onestrata_ohrid_forecast.py"]),
            "COLD_WORKER_MISMATCH", "exact raw command inputs and output")
    require(set(worker["occurrence_factors"]) == set(RESERVE_FILES), "COLD_FACTOR_ROSTER", "both target roles")
    for target, factor in worker["occurrence_factors"].items():
        output = members["raw/" + factor["file"]]
        reference = issue["original_full_occurrence_words"]
        require(output == match(original(reference["revision"], reference["path"]), reference, target)
                and pin(output) == {key: factor[key] for key in ("bytes", "sha256")}
                and (factor["rows"], factor["columns"], len(output)) == (22, 7000, 616000),
                "COLD_FACTOR_MISMATCH", target)
    return cold, worker


def validate_role_claims(expected, supplied):
    require(isinstance(supplied, dict) and set(supplied) == set(expected),
            "TARGET_ROLE_ROSTER", "date and fossil target")
    for role, claim in supplied.items():
        known = expected[role]
        require(isinstance(claim, dict) and set(claim) == set(known), "TARGET_ROLE_FIELDS", role)
        for field, code in (
            ("observation_kind", "OBSERVATION_OPERATOR"),
            ("depth_mcd", "CHART_SUPPORT"),
            ("released_source_sha256", "RELEASE_ROLE"),
            ("forecast_sha256", "FORECAST_ROLE"),
            ("occurrence_words_sha256", "COLD_OCCURRENCE_ROLE"),
        ):
            require(claim[field] == known[field], code, role)


def run_controls(targets):
    result = {}
    for role, field, replacement, code in (
        ("date_target", "observation_kind", targets["fossil_target"]["observation_kind"], "OBSERVATION_OPERATOR"),
        ("fossil_target", "depth_mcd", targets["date_target"]["depth_mcd"], "CHART_SUPPORT"),
        ("date_target", "released_source_sha256", targets["fossil_target"]["released_source_sha256"], "RELEASE_ROLE"),
        ("fossil_target", "occurrence_words_sha256", targets["fossil_target"]["forecast_sha256"], "COLD_OCCURRENCE_ROLE"),
    ):
        variant = deepcopy(targets)
        variant[role][field] = replacement
        try:
            validate_role_claims(targets, variant)
        except BindingError as error:
            require(str(error).startswith(code + ":"), "ADVERSE_CONTROL_MISMATCH", str(error))
            result[code] = str(error)
        else:
            raise BindingError(f"ADVERSE_CONTROL_ACCEPTED: {role}/{field}")
    return result


def verify(supplied=None, controls=False):
    chart_path = R01 + "/lake-ohrid-chart-and-observation.partial.json"
    clock_path = BASE + "/approved-linux/custody-replay.json"
    release_path = BASE + "/approved-linux/replay.json"
    cold_path = R01 + "/lake-ohrid-cold-observed-runtime.partial.json"
    chart_raw, clock_raw = original(REVISIONS["chart"], chart_path), original(REVISIONS["clock"], clock_path)
    release_raw, cold_raw = original(REVISIONS["release_proof"], release_path), original(REVISIONS["cold"], cold_path)
    chart = json.loads(chart_raw)
    require(chart["task"] == TASK and chart["formal_replay"]["environment_manifest_sha256"] == ENVIRONMENT
            and chart["formal_replay"]["compiler_sha256"] == COMPILER, "CHART_ENVIRONMENT_MISMATCH", chart_path)
    chart_source = chart["formal_replay"]["source"]
    match(original(REVISIONS["chart"], chart_source["path"]), chart_source, chart_source["path"])
    chart_formal = chart["formal_replay"]
    chart_archive = chart_formal["object_archive"]
    verify_objects(match(original(REVISIONS["chart"], chart_archive["path"]), chart_archive, "chart object archive"),
                   {chart_formal["object"]["path"]: chart_formal["object"]["sha256"]}, "original chart")
    joined_kernel = verify_application_kernel()
    scope_raw = (ROOT / APPLICATION / "upstream-interfaces.tar.gz").read_bytes()
    scope = verify_upstream(chart, archive_bytes(scope_raw))
    study_clock = verify_clock(clock_raw, REVISIONS["issued"], REVISIONS["release"])
    release_proof = verify_release_proof(release_raw)
    release_compiler = release_proof["compiler"]
    clock_proof = json.loads(clock_raw)
    require(joined_kernel["imports"] == {
        "imports/LakeOhridChart.olean": chart_formal["object"]["sha256"],
        "imports/OhridRelease.olean": release_compiler["release_object_sha256"],
        "imports/GeoLean/OneStrata/R01/OhridReleaseOriginals.olean": release_compiler["release_originals_object_sha256"],
        "imports/GeoLean/Proof/OneStrataDecimal.olean": release_compiler["decoder_object_sha256"],
        "imports/OhridFitReference.olean": release_compiler["fit_object_sha256"],
        "imports/GeoLean/Scientific/ForecastChronology.olean": clock_proof["forecast_chronology_object_sha256"],
        "imports/OhridStudyCustody.olean": clock_proof["ohrid_custody_object_sha256"],
    }, "JOIN_PREREQUISITE_MISMATCH", "exact accepted clock, chart and observed release modules")
    cold, worker = verify_cold(cold_raw, chart_raw)
    source_ref = chart["source_selection"]["record"]
    source = json.loads(match(original(REVISIONS["issued"], source_ref["path"]), source_ref, "source selection"))
    forecast_raw = original(REVISIONS["release"], BASE + "/fit-conditioned/forecast.json")
    forecast_sha = digest(forecast_raw)
    forecast = json.loads(forecast_raw)
    selection_raw = original(REVISIONS["issued"], BASE + "/conditioned-date-forecast-selection.json")
    selection = json.loads(selection_raw)
    require(reference_digest(selection["date_forecast_original_sha256"]) == forecast_sha
            and forecast["input_sha256"] == worker["input_sha256"]
            and forecast["forward_observation_sha256"] == cold["original_issue_evidence"]["original_full_occurrence_receipt"]["sha256"],
            "SHARED_FORECAST_MISMATCH", "same issued forecast, raw inputs and measured occurrence source")
    targets = {}
    for role, filename in RESERVE_FILES.items():
        original_role = RESERVE_ROLES[role]
        transport = original(REVISIONS["release"], BASE + "/released/" + filename)
        selected_release = cold["released_outcome_identity"]["originals"][original_role]
        match(transport, selected_release["transport"], role)
        held = match(gzip.decompress(transport), selected_release["original"], role)
        require(digest(held) == reference_digest(source["originals"][original_role]["sha256"]),
                "RELEASE_SOURCE_MISMATCH", role)
        selected_depth = source[role]["depth_mcd"]
        require(Fraction(selected_depth) == Fraction(forecast["targets"][role]["depth_mcd"])
                == -Fraction(chart["observed_chart"]["captured_forecast_supports"][role]["height_m"]),
                "CHART_FORECAST_MISMATCH", role)
        targets[role] = {
            "depth_mcd": str(Fraction(selected_depth)), "released_source_sha256": digest(held),
            "forecast_sha256": forecast_sha,
            "occurrence_words_sha256": worker["occurrence_factors"][role]["sha256"],
            "observation_kind": "argon_v5_age_band" if role == "date_target" else "planktic_focal_count",
        }
    age = json.loads(original(REVISIONS["release"], BASE + "/released/conditioned-date-score.json"))
    count = json.loads(original(REVISIONS["release"], BASE + "/released/focal-count-score.json"))
    require(reference_digest(age["selection_sha256"]) == digest(selection_raw)
            and reference_digest(age["laboratory_original_sha256"]) == targets["date_target"]["released_source_sha256"]
            and reference_digest(count["census_sha256"]) == targets["fossil_target"]["released_source_sha256"]
            and reference_digest(count["fossil_forecast_sha256"]) == forecast_sha
            and str(Fraction(count["count_target_mcd"])) == targets["fossil_target"]["depth_mcd"],
            "OBSERVATION_ROLE_MISMATCH", "released date and census report ancestry")
    fitted_raw = original(REVISIONS["fitted_proof"], FITTED + "/observation.json")
    fitted = verify_fitted_proof(fitted_raw, targets["date_target"]["occurrence_words_sha256"], forecast_raw,
                                cold["original_issue_evidence"]["original_full_occurrence_receipt"]["sha256"])
    require(targets["date_target"]["occurrence_words_sha256"]
            == targets["fossil_target"]["occurrence_words_sha256"], "FITTED_ROLE_MISMATCH", "the same observed tensor")
    if supplied is not None:
        validate_role_claims(targets, supplied)
    return {
        "format": "geolean-onestrata-ohrid-application-verification/1",
        "task": TASK, "verified_scope": "EXACT_LOCAL_W38_W48_W51_APPLICATION",
        "completion_credit": False, "revisions": REVISIONS,
        "checked_original_receipts": {name: pin(value) for name, value in
                                      (("chart", chart_raw), ("clock", clock_raw), ("release", release_raw), ("cold", cold_raw))},
        "upstream_interfaces": scope, "upstream_bundle": pin(scope_raw),
        "study_clock": study_clock, "roles": targets,
        "formal_application_join": joined_kernel, "original_conditioned_kernel": fitted,
        "observed": {"date_comparison": age["format"], "focal_comparison": count["format"],
                     "focal_count": count["focal_count"], "focal_effort": count["reported_effort"],
                     "common_count_log_score_difference": count["checkpoint_minus_reference_negative_log_score"],
                     "original_cold_output_matches": True},
        "adverse_controls": run_controls(targets) if controls else {},
        "remaining": [
            "Bind the complete candidate-specific registered proof request and admitted original witness.",
            "Bind the Linux joint proof and the separately measured Darwin conditioning kernel to their exact approved candidate roles.",
            "The measurements were public before the study. Historical checkpoint exposure remains unverified.",
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roles", type=Path, help="Recheck a separately selected target-role JSON map.")
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    supplied = json.loads(args.roles.read_bytes()) if args.roles else None
    try:
        data = json.dumps(verify(supplied, args.controls), indent=2, sort_keys=True) + "\n"
    except BindingError as error:
        parser.exit(1, f"{error}\n")
    if args.output:
        with args.output.open("x") as file:
            file.write(data)
    else:
        print(data, end="")


if __name__ == "__main__":
    main()
