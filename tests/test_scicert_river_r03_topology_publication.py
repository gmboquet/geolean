"""Stage and audit a controlled dated route publication without SciCert execution."""

from collections import Counter
import os
from pathlib import Path
import re
from struct import pack
import subprocess

import pytest

from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError
from geolean.core.lean_audit import audit
from tools import prepare_scicert_river_r03_topology_publication as topology


_FIXTURE = Path(__file__).parent / "fixtures/river_formation_r03_route"
_RAW_NAMES = {"chart": "chart.json", "before": "before.json"}


def controlled_topology(root, *, change=None):
    """Preserve the dated route fixture and replace the repeat survey with exact binary WKB."""
    contents = {}

    def retain(raw):
        raw = raw if type(raw) is bytes else canonical(raw)
        pin = raw_digest(raw)
        contents[pin] = raw
        return pin

    def document(name):
        return decode((_FIXTURE / name).read_bytes())

    roots = {role: retain((_FIXTURE / name).read_bytes()) for role, name in _RAW_NAMES.items()}
    publisher = ("trust_original", "charter")
    roots.update({role: retain({"controlled_role": role}) for role in publisher})
    model, baseline, registration = (retain((_FIXTURE / name).read_bytes())
                                     for name in ("model.txt", "baseline-survey.txt", "registration.txt"))
    # Little-endian OGC LineString with two exact planar points.
    survey_raw = pack("<BIIdddd", 1, 2, 2, 4, -1, 4, 1)
    survey = retain(survey_raw)
    before = document("before.json")
    after = document("after.json")
    after["survey_sha256"] = survey
    information = document("dated-information.json")
    design = None
    registration_pins = {registration}
    projection_pins = []
    native = change in ("native", "native-forged", "native-downgrade", "native-leak")
    chart = document("chart.json")
    corridors = []
    if native:
        chart["horizontal_datum"] = "EPSG:26910"
        contents.pop(roots["chart"])
        roots["chart"] = retain(chart)
        for branch, x in enumerate((1, 1, 4, 4)):
            half = "1/2" if branch % 2 == 0 else "3/8"
            corridors.append({
                "id": chart["edges"][branch]["id"], "upstream_m": [f"{x}/1", "-" + half],
                "downstream_m": [f"{x}/1", half], "max_abs_cross_m2": "1/4",
            })
    if change in ("projected", "unissued-design") or native:
        design = retain({
            "format": "scicert-river-r03-survey-corridors/1", "chart_sha256": roots["chart"],
            "projected_crs": chart["horizontal_datum"], "corridors": corridors,
        })
        for x, snapshot in ((1, before), (4, after)):
            if native:
                snapshot["chart_sha256"] = roots["chart"]
                snapshot["edge_states"] = [{"id": row["id"], "state": "PRESENT" if center == x else "ABSENT"}
                                           for row, center in zip(chart["edges"], (1, 1, 4, 4), strict=True)]
            registration_doc = {
                "format": "scicert-river-r03-survey-corridor-registration/1", "survey_design_sha256": design,
                **{key: snapshot[key] for key in ("survey_sha256", "acquired_s", "available_s")},
                "layer": "selected_controlled_geometry", "coordinate_radius_m": "1/8", "complete_edge_ids": [],
            }
            if native:
                measured_x = 5 if change == "native-forged" and snapshot is after else x
                projection_pin = retain({
                    "format": "scicert-river-r03-survey-centerline-projection/1", "survey_sha256": snapshot["survey_sha256"],
                    "lines_m": [[[f"{measured_x}/1", "-1/1"], [f"{measured_x}/1", "1/1"]]],
                })
                projection_pins.append(projection_pin)
                registration_doc.update(format=topology._NATIVE_REGISTRATION, empty_feature_ids=[],
                                        centerline_projection_sha256=projection_pin,
                                        complete_edge_ids=sorted(row["id"] for row in chart["edges"]))
            snapshot["survey_to_chart_sha256"] = retain(registration_doc)
        registration_pins = {before["survey_to_chart_sha256"], after["survey_to_chart_sha256"]}
        contents.pop(registration)
        contents.pop(roots["before"])
        roots["before"] = retain(before)
        information["inputs"] = [row for row in information["inputs"] if row["sha256"] != registration]
        if change != "unissued-design":
            information["inputs"].append({"sha256": design, "available_s": "1/1"})
        if change == "native-leak":
            information["inputs"].append({"sha256": projection_pins[1], "available_s": "1/1"})
    roots["after"] = retain(after)

    # Chart and baseline snapshot are issue inputs already present as typed roles.
    information["inputs"].extend([{"sha256": roots[key], "available_s": "3/2"} for key in ("chart", "before")])
    if change == "admin-issue-input":
        information["inputs"].append({"sha256": roots["charter"], "available_s": "1/1"})
    issue = retain(information)
    forecast = document("dated-forecast.json")
    forecast["information_sha256"] = issue
    forecast["baseline_sha256"] = roots["before"]
    forecast["chart_sha256"] = roots["chart"]
    roots["forecast"] = retain(forecast)
    geometry = {name + "_sha256": roots[name] for name in ("chart", "forecast", "before", "after")}
    roots["route_request"] = retain({"format": "scicert-river-r03-route-comparison-request/2", **geometry})
    report = document("dated-report.json")
    report.update(request_sha256=roots["route_request"], originals=geometry)
    report["scope"]["horizontal_datum"] = chart["horizontal_datum"]
    report["after"]["survey_sha256"] = survey
    for name, snapshot in (("before", before), ("after", after)):
        report[name]["survey_to_chart_sha256"] = snapshot["survey_to_chart_sha256"]
    report["issued_information"] = {"manifest_sha256": issue,
                                    "input_sha256s": sorted(row["sha256"] for row in information["inputs"])}
    if change == "narrow-bracket":
        report["net_switch_observation_bracket_s"] = ["1/1", "5/1"]
    roots["report"] = retain(report)

    source = raw_digest(b"controlled shared source/build")
    candidate = {"source_digest": source, "build_digest": source, "registry_digest": raw_digest(b"controlled registry")}
    scope = {"installed_candidate": candidate, "adopted_model_sha256": model, "signed_charter_sha256": roots["charter"]}
    if design is not None:
        scope["survey_design_sha256"] = design
    if native:
        scope["survey_native_replay_required"] = change != "native-downgrade"
    if change == "wrong-formal-model":
        scope["adopted_model_sha256"] = raw_digest(b"other model")
    roots["formal_request"] = retain({
        "format": "scicert-formal-proof-request/1", "task_id": "PROOF-REQUEST-PILOT-RIVER_FORMATION-R03",
        "case": "RIVER_FORMATION", "regime_cell": "bank_migration_avulsion_capture", "interface": "PILOT-RIVER_FORMATION-R03",
        "requested_handoff": topology.HANDOFF, "scicert_intake_task": "GEOLEAN-IN-PILOT-RIVER_FORMATION-R03",
        "endpoint": ["channel_path_topology", "change_timing"], "scope": scope,
    })
    roots["protocol"] = retain({
        "format": topology._NATIVE_PROTOCOL if native else f"scicert-river-r03-topology-custody-protocol/{1 if design is None else 2}",
        "candidate": candidate,
        **{role + "_sha256": roots[role] for role in ("formal_request", "charter", "chart", "before")},
        "model_sha256": model, "time_epoch": document("chart.json")["time_epoch"],
        "epoch_unix_s": 10, "issue_s": forecast["issued_at_s"], "horizon_s": forecast["valid_through_s"],
        "followup_window_s": ["4/1", "6/1"], "adopter": "controlled-signer-1",
        "forecaster": "controlled-signer-2", "custodian": "controlled-signer-3",
        **({"survey_design_sha256": design} if design is not None else {}),
    })
    detached = {}
    for i, role in enumerate(("protocol_commitment", "forecast_origin", "forecast_receipt", "survey_release"), 1):
        # Controlled identity bytes only. Detached signatures and field authority belong to SciCert.
        detached[role] = {
            "issuer": "controlled-signer-" + str(i), "issued_at": i,
            "attestation_sha256": retain({"controlled_envelope": role}),
            "payload_sha256": retain({"controlled_body": role}), "signature_sha256": retain(bytes([i]) * 64),
        }
    release = {"snapshot_sha256": roots["after"], **{key: after[key] for key in (
        "acquired_s", "available_s", "survey_sha256", "survey_to_chart_sha256",
    )}}
    if change == "foreign-release":
        release["available_s"] = "9/1"
    if native:
        release[topology._PROJECTION_PIN] = projection_pins[1]
    roots["publication_selection"] = retain({
        "format": f"scicert-river-r03-topology-publication-selection/{2 if native else 1}",
        **{role + "_sha256": roots[role] for role in ("protocol", "route_request")},
        **{role: receipt["attestation_sha256"] for role, receipt in detached.items()},
        "followup": release, "originals": {},
    })
    ordered = [roots[role] for role in ("route_request", "chart", "forecast", "before", "after", "report")]
    trust = raw_digest(b"controlled trust snapshot identity")
    supporting = {model, baseline, survey, issue, *registration_pins, *projection_pins}
    if design is not None:
        supporting.add(design)
    if change == "extra-support":
        supporting.add(retain(b"unreferenced extra supporting object"))
    manifest = {
        "format": topology.PUBLICATION, "status": "AUTHENTICATED_TOPOLOGY_ORIGINALS_PREPARED",
        "regime": "bank_migration_avulsion_capture", "formal_request_task": "PROOF-REQUEST-PILOT-RIVER_FORMATION-R03",
        "formal_handoff": topology.HANDOFF, "formal_intake": "GEOLEAN-IN-PILOT-RIVER_FORMATION-R03",
        "candidate": candidate, "trust_snapshot_sha256": trust, "formal_request_candidate_bound": True,
        "roles": roots, "ordered_geometry": list(reversed(ordered)) if change == "order" else ordered,
        "supporting": sorted(supporting), "attestations": detached, "comparison_status": "SUPPORTED",
        "native_proof_established": False, "field_qualification_established": False,
        "files": {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)} for pin, raw in contents.items()},
    }
    objects = root / "publication" / "objects"
    objects.mkdir(parents=True)
    for pin, raw in contents.items():
        (objects / pin[7:]).write_bytes(raw)
    if change == "binary-object":
        (objects / survey[7:]).write_bytes(survey_raw[::-1])
    original = objects.parent / topology.MANIFEST
    raw = canonical(manifest)
    original.write_bytes(raw)
    approval = root / "approval.json"
    approved = {
        "format": topology.APPROVAL, "publication_sha256": raw_digest(raw), "trust_snapshot": trust,
        "formal_request": roots["formal_request"], "publication_selection": roots["publication_selection"],
        "candidate": candidate, "unavailable": [survey] if change == "withdrawn" else [],
    }
    approval_raw = canonical(approved)
    approval.write_bytes(approval_raw)
    return original, approval, raw_digest(approval_raw), manifest, survey


@pytest.mark.parametrize("change", ["projected", "unissued-design"])
def test_projected_topology_stage_requires_the_adopted_design_in_the_issue_roster(tmp_path, change):
    publication, approval, pin, manifest, _ = controlled_topology(tmp_path, change=change)
    output = tmp_path / "prepared"
    if change == "unissued-design":
        with pytest.raises(VerificationError, match="RIVER_R03_TOPOLOGY_PUBLICATION_ROUTE_SURVEY_DESIGN"):
            topology.stage_publication(publication, approval, pin, output)
        assert not output.exists()
        return
    result = topology.stage_publication(publication, approval, pin, output)
    protocol = decode((publication.parent / manifest["files"][manifest["roles"]["protocol"]]["path"]).read_bytes())
    design = protocol["survey_design_sha256"]
    original = manifest["files"][design]["path"]
    assert design in result["supporting"]
    assert (output / original).read_bytes() == (publication.parent / original).read_bytes()


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("native", None), ("native-downgrade", "FORMAL_SCOPE"), ("native-leak", "SURVEY_PROJECTION"),
))
def test_native_topology_stage_selects_the_exact_projection_proof(tmp_path, change, diagnostic):
    publication, approval, pin, manifest, _ = controlled_topology(tmp_path, change=change)
    output = tmp_path / "prepared"
    if diagnostic is not None:
        with pytest.raises(VerificationError, match=diagnostic):
            topology.stage_publication(publication, approval, pin, output)
        assert not output.exists()
        return
    prepared = topology.stage_publication(publication, approval, pin, output)
    protocol = (output / topology.SURVEY_PROTOCOL).read_bytes()
    assert raw_digest(protocol) == manifest["roles"]["protocol"]
    design = prepared[topology.SURVEY_DESIGN]
    assert design == decode(protocol)["survey_design_sha256"]
    source = (output / topology.DRIVER).read_text()
    assert f'SurveyCorridorOriginals.check documents "{design}"' in source
    for role in ("before", "after"):
        snapshot = decode((output / manifest["files"][manifest["roles"][role]]["path"]).read_bytes())
        survey = snapshot["survey_sha256"]
        assert f'"{survey}".toUTF8.data.toList' in source
        assert raw_digest((output / manifest["files"][survey]["path"]).read_bytes()) == survey


@pytest.mark.parametrize("change", ["native", "native-forged"])
def test_staged_native_driver_checks_exact_edge_rosters(tmp_path, change):
    compiler = os.environ.get("GEOLEAN_TEST_NATIVE_CORRIDOR_COMPILER")
    lean_path = os.environ.get("GEOLEAN_TEST_NATIVE_CORRIDOR_PATH")
    if not compiler or not lean_path:
        pytest.skip("Select measured Lean and the matching native corridor import tree")
    publication, approval, pin, _, _ = controlled_topology(tmp_path, change=change)
    stage = tmp_path / "prepared"
    topology.stage_publication(publication, approval, pin, stage)
    if change == "native-forged":
        driver = stage / topology.DRIVER
        selected = driver.read_text()
        claim = "comparisonStatus = some .supported := by"
        assert selected.count(claim) == 1
        driver.write_text(selected.replace(claim, "comparisonStatus = none := by"))
    result = subprocess.run(
        [compiler, "-j", "1", "--tstack=32768", "./" + topology.DRIVER], cwd=stage,
        env={**os.environ, "LEAN_PATH": lean_path}, capture_output=True, text=True, timeout=120,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    audits = audit(result.stdout + result.stderr, topology.DECLARATIONS)
    assert all(row["passed"] for row in audits.values())


def test_stage_topology_preserves_exact_binary_and_issue_geometry(tmp_path, capsys):
    publication, approval, pin, manifest, survey = controlled_topology(tmp_path)
    output = tmp_path / "prepared"
    assert topology.main(["--publication", str(publication), "--approval", str(approval),
                          "--approval-sha256", pin, "--output", str(output)]) == 0
    prepared = (output / "preparation.json").read_bytes()
    assert capsys.readouterr().out.strip() == raw_digest(prepared)
    report = decode(prepared)
    assert report["comparison_status"] == "SUPPORTED" and report["kernel_checked"] is False
    assert report["field_qualification_established"] is report["custody_reauthenticated"] is False
    assert report["originals"] == manifest["files"]
    assert list(report["ordered_geometry"]) == manifest["ordered_geometry"]
    assert report["staged_originals"].keys() == set(manifest["ordered_geometry"]) | set(manifest["supporting"])
    assert report["candidate"]["source_digest"] == report["candidate"]["build_digest"]
    for original in report["staged_originals"].values():
        name = original["path"]
        assert (output / name).read_bytes() == (publication.parent / name).read_bytes()
    exact = (output / manifest["files"][survey]["path"]).read_bytes()
    encoded = (output / report["binary_encodings"][survey]["path"]).read_bytes()
    assert bytes.fromhex(encoded.decode("ascii")) == exact
    assert report["binary_encodings"][survey]["sha256"] == raw_digest(encoded)
    assert topology.stage_publication(publication, approval, pin, tmp_path / "second") == report


@pytest.mark.parametrize(("change", "diagnostic"), (
    ("order", "MANIFEST_ORDER"), ("binary-object", "FILES"), ("withdrawn", "MANIFEST_ROLES"),
    ("wrong-formal-model", "FORMAL_SCOPE"), ("admin-issue-input", "ROUTE_ISSUE"), ("extra-support", "ROUTE_SUPPORT"),
    ("foreign-release", "ROUTE_CUSTODY_PINS"),
))
def test_stage_topology_rejects_aliased_or_unselected_originals(tmp_path, change, diagnostic):
    publication, approval, pin, _, _ = controlled_topology(tmp_path, change=change)
    output = tmp_path / "refused"
    with pytest.raises(VerificationError, match="RIVER_R03_TOPOLOGY_PUBLICATION_" + diagnostic):
        topology.stage_publication(publication, approval, pin, output)
    assert not output.exists()


@pytest.mark.parametrize("change", (None, "narrow-bracket"))
def test_selected_original_topology_replays_in_lean(tmp_path, change):
    compiler = os.environ.get("GEOLEAN_TEST_RIVER_R03_TOPOLOGY_LEAN")
    if compiler is None:
        pytest.skip("Select the Lean compiler and built RouteOriginals import closure")
    publication, approval, pin, _, _ = controlled_topology(tmp_path, change=change)
    output = tmp_path / "prepared"
    preparation = topology.stage_publication(publication, approval, pin, output)
    driver = topology.DRIVER
    declarations = preparation["audit_declarations"]
    if change == "narrow-bracket":
        # Ask the kernel to prove the exact rejection without printing the
        # full failed positive reduction of the dependent report value.
        original = (output / driver).read_text()
        expected = "theorem checkedDatedTopology : comparisonStatus = some .supported := by"
        rejected = """theorem rejectsNarrowedBracket :
    (match check selected documents {} with
     | .error .calculationMismatch => true
     | _ => false) = true := by"""
        assert original.count(expected) == 1
        source = original.replace(expected, rejected).replace(
            "SelectedTopology.checkedDatedTopology", "SelectedTopology.rejectsNarrowedBracket",
        )
        driver = "RiverR03RejectedTopology.lean"
        (output / driver).write_text(source)
        declarations = [name.replace("checkedDatedTopology", "rejectsNarrowedBracket") for name in declarations]

    object_file = Path(driver).with_suffix(".olean")
    command = [compiler, "-j", "1", "--tstack=65536", "-o", str(object_file), "./" + driver]
    result = subprocess.run(command, cwd=output, capture_output=True, text=True, timeout=180)
    log = result.stdout + result.stderr
    (output / "axioms.log").write_text(log)
    names = re.findall(r"^'(\S+)' (?:depends on axioms: |does not depend on any axioms)", log, re.M)
    assert result.returncode == 0 and (output / object_file).is_file(), log
    assert Counter(names) == Counter(declarations)
    assert all(row["passed"] for row in audit(log, declarations).values())
