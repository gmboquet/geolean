#!/usr/bin/env python3
"""Stage published Source-to-Reservoir originals for finite charge replay."""

import argparse
import json
import os
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import decode
from geolean.core.wire_document_native import render_document
from tools.render_time_geology_receiver_input import MAX_GENERATED, MAX_STAGED, _open_directory, _pin, _read, donor_contract


LIMITS = Limits(bytes=4_194_304, depth=32, nodes=250_000, string_chars=8192)
MODULE = "GeoLean.Coupling.SourceReservoirOriginalCharge"
FITTED_MODULE = "GeoLean.Coupling.SourceReservoirFittedEvents"
KINETICS_MODULE = "GeoLean.Coupling.SourceReservoirKinetics"
INHERITED_MODULE = "GeoLean.Coupling.SourceReservoirInheritedMaterial"
PRESENT_MODULE = "GeoLean.Coupling.SourceReservoirPresent"
WELL_MODULE = "GeoLean.Coupling.SourceReservoirWellForecast"
NAMESPACE = "SourceReservoirOriginalChargeInput"
LINK = "L-SOURCE-TO-RESERVOIR"
PROOF_REQUEST = "sha256:bdc876bf695957dbcaf6b980acb14298f8ee1d4c31fa120736bcd47d52145332"
MAP = "sha256:9325c89611ca95c886808ce605dfee81273ac33de7335725381b46a87804642b"
PREPARED = "source-reservoir-prepared-originals.json"
PUBLISHED = "source-reservoir-originals.json"
PROFILES = {
    PREPARED: ("scicert-source-reservoir-geolean-preparation/1", "FINITE_ORIGINALS_PREPARED"),
    PUBLISHED: ("scicert-source-reservoir-geolean-publication/1", "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN"),
}
ARMS = ("baseline", "changed")
SCENARIOS = ("baseline", "age", "supply", "heat")
CASES = ("RESERVOIR_FORMATION", "OIL")


def _published_roster(manifest, request, mapping, full):
    if (request["task_id"] != "PROOF-REQUEST-" + LINK or request["interface"] != LINK
            or request["publication"]["task"] != LINK + "-INPUTS" or mapping["link"] != LINK
            or request["binding"] != manifest["geolean_binding"]
            or request["support"] != mapping["shared_support"] or manifest["support"] != request["support"]):
        raise ValueError("Published proof request and selected support differ from the registered link")
    declarations = {row["task"]: row for row in request["required_receipts"]}
    endpoints = manifest["native_endpoint_obligations"]
    if len(declarations) != 8 or declarations.keys() != endpoints.keys():
        raise ValueError("Published endpoint roster differs from the exact proof request")
    for side in ("upstream", "downstream"):
        for mapped in mapping[side]:
            task = mapped["native_task"]
            declared, row = declarations[task], endpoints[task]
            if (row["role"], row["case_id"], row["regime_cell"], row["charter_task"], row["owner"],
                    row["retained_original_role"], row["selected_original_sha256"], row["status"]) != (
                    side, mapped["pilot"], mapped["regime"], mapped["charter_task"], mapped["delivery_owner"],
                    mapped["retained_original_role"], declared["selected_original_sha256"],
                    "NATIVE_REPLAYED" if full else "PENDING"):
                raise ValueError(f"Published endpoint role differs: {task}")
            if (declared["role"], declared["pilot"], declared["regime"], declared["signed_adoption"]) != (
                    side, mapped["pilot"], mapped["regime"], mapped["charter_task"]):
                raise ValueError(f"Publication map and proof request disagree: {task}")


def _originals(manifest, manifest_name, publication_pin, objects, *, fitted_events, kinetics, inherited_material,
               present_retention, well_forecast, read_object):
    full = manifest_name == PUBLISHED
    if (manifest["format"], manifest["status"]) != PROFILES[manifest_name] or manifest["link_id"] != LINK:
        raise ValueError("Unexpected Source-to-Reservoir publication profile")
    if (manifest["publication_task"] != LINK + "-INPUTS" or manifest["proof_request_sha256"] != PROOF_REQUEST
            or manifest["map_sha256"] != MAP or manifest["candidate_proof_binding_established"] is not False
            or manifest["native_endpoint_originals_published"] is not full or manifest["adopted_wells_published"] is not full):
        raise ValueError("Publication does not select the registered open formal bind")
    roles = manifest["roles"]
    transfer = manifest["transfer"]
    selection = transfer["original_sha256s"]
    if type(selection) is not list or len(set(selection)) != len(selection):
        raise ValueError("Expected the exact finite transfer original roster")
    closure = {_pin(pin) for pin in selection}
    held = {_pin(value) for key, value in manifest.get("well", {}).items() if key.endswith("_sha256")}
    well_protocol = roles.get("well_protocol_sha256" if full else "pending_well_protocol_sha256")
    if well_protocol is not None:
        held.add(_pin(well_protocol))
    staged, opened = {}, {}
    source = f"import {MODULE}\n"
    if fitted_events:
        source += f"import {FITTED_MODULE}\n"
    if kinetics:
        source += f"import {KINETICS_MODULE}\n"
    if inherited_material:
        source += f"import {INHERITED_MODULE}\n"
    if present_retention:
        source += f"import {PRESENT_MODULE}\n"
    if well_forecast:
        source += f"import {WELL_MODULE}\n"
    source += "import GeoLean.Wire.DocumentAssembly\n"
    source += ("set_option maxRecDepth 100000\nset_option maxHeartbeats 200000000\n"
               f"namespace {NAMESPACE}\nopen GeoLean.Coupling.TimeGeologyReceiverInput (Original)\nopen {MODULE}\n"
               f'def publicationPin : String := "{publication_pin}"\n')
    total = 0

    def open_original(pin):
        nonlocal total
        pin = _pin(pin)
        if pin in held:
            raise ValueError("Withheld identity aliases a finite charge original")
        if pin not in opened:
            name = pin.removeprefix("sha256:")
            ref = manifest["files"][pin]
            if (ref["path"] != "objects/" + name or ref["sha256"] != pin or type(ref["bytes"]) is not int
                    or not 0 < ref["bytes"] <= LIMITS.bytes or total + ref["bytes"] > MAX_STAGED):
                raise ValueError("Original differs from the selected publication inventory")
            opened[pin] = read_object(objects, name, pin, ref["bytes"])
            total += ref["bytes"]
        return opened[pin]

    def reading(pin):
        return decode(open_original(pin), LIMITS)

    def document(name, pin, *, external=False):
        nonlocal source
        if not external and pin not in closure:
            raise ValueError(f"Required role outside the selected transfer closure: {name}")
        raw = open_original(pin)
        source += render_document(name + "Document", raw, limits=LIMITS, source_limit=MAX_GENERATED - len(source))
        source += f'def {name} : Original := ⟨"{pin}", {name}DocumentBytes, {name}DocumentValue, {name}DocumentValid⟩\n'
        staged[name + ".json"] = raw
        return decode(raw, LIMITS)

    # The only chronology files opened are the two selected request envelopes.
    # Protect their non-fit declarations before reading any exposed payload role.
    fit = roles["fit_chronologies"]
    if fit.keys() != set(ARMS):
        raise ValueError("Expected two registered fit chronology arms")
    for arm in ARMS:
        chronology = fit[arm]
        pin = chronology["request_sha256"]
        if pin not in closure:
            raise ValueError("Fit request outside the selected transfer closure")
        envelope = reading(pin)
        if envelope["format"] != "scicert-joint-chronology-request/1" or (
                envelope["model"], envelope["calibration"],
                [{"id": row["id"], "original_sha256": row["source"]} for row in envelope["controls"] if row["role"] == "fit"]
        ) != (chronology["model_sha256"], chronology["calibration_sha256"], chronology["fit_controls"]):
            raise ValueError("Published fitted chronology roles differ from original declarations")
        held.update(_pin(row["source"]) for row in envelope["controls"] if row["role"] in ("withheld", "tuned"))
    if held.intersection(opened) or closure.intersection(held):
        raise ValueError("Selected finite charge closure aliases held chronology or well data")

    _published_roster(manifest, reading(PROOF_REQUEST), reading(MAP), full)
    fitted_names = []
    if fitted_events:
        for arm, chronology in fit.items():
            document(arm + "Chronology", chronology["request_sha256"])
        assets = dict.fromkeys(pin for arm in ARMS for pin in (
            fit[arm]["model_sha256"], fit[arm]["calibration_sha256"],
            *(control["original_sha256"] for control in fit[arm]["fit_controls"]),
        ))
        for index, pin in enumerate(assets):
            name = f"fittedOriginal{index}"
            document(name, pin)
            fitted_names.append(name)
    charge = document("transfer", transfer["request_sha256"], external=True)
    protocol = document("protocol", charge["protocol_sha256"])
    geology = document("geology", charge["time_geology_sha256"])
    registration = document("registration", charge["receiver_registration_sha256"])
    result = document("result", transfer["result_sha256"], external=True)
    if (protocol["format"], geology["format"], result["format"], result["receivers"]) != (
            roles["protocol_format"], roles["time_geology_format"], transfer["result_format"], roles["receivers"]):
        raise ValueError("Published transfer identities differ from the retained originals")
    if (charge["protocol_sha256"], charge["time_geology_sha256"], charge["receiver_registration_sha256"],
            protocol["law_sha256"], geology["materials_sha256"], geology["chronologies"]) != (
            roles["transfer_protocol_sha256"], roles["time_geology_request_sha256"], roles["receiver_registration_sha256"],
            roles["law_sha256"], roles["time_geology_materials_sha256"], {arm: fit[arm]["request_sha256"] for arm in ARMS}):
        raise ValueError("Published role pins disagree with the exact transfer and chronology paths")
    scope_keys = ("formation", "trap", "frame", "section", "readout")
    published_events = [{"role": role, "id": protocol["events"][role]}
                        for role in ("deposition", "trap", "seal", "charge", "checkpoint")]
    if (any(roles[key] != protocol[key] for key in scope_keys) or roles["age_axis"] != result["axis"]
            or roles["event_order"] != published_events or roles["target_reference_id"] != result["target_reference_id"]
            or roles["modern_retention_sha256"] != protocol["modern_charge_sha256"]
            or well_protocol != protocol["well_protocol_sha256"]):
        raise ValueError("Published scientific context disagrees with the finite originals")
    if full and (result["readout"] != "modern" or well_protocol is None
                 or manifest["well"]["well_protocol_sha256"] != well_protocol
                 or manifest["field_qualification_established"] is not False):
        raise ValueError("Publication does not retain the selected modern well context")
    expected_scenarios = []
    for scenario in SCENARIOS:
        row = result["scenarios"][scenario]
        expected_scenarios.append({"id": scenario, **{role: row[role] for role in (
            "chronology_sha256", "supply_sha256", "heat_sha256", "supply_originals", "parameter_order",
        )}})
    if expected_scenarios != roles["scenarios"] or registration["receivers"] != roles["receivers"]:
        raise ValueError("Published perturbation or receiver roots disagree with the exact originals")
    if full:
        # Current endpoint evidence names historical use of these originals. This
        # finite path never opens a native graph or a released well input.
        for row in manifest["native_endpoint_obligations"].values():
            case = row["case_id"]
            if case in CASES:
                expected = {arm: [roles["receivers"][case]["inputs"][arm]] for arm in SCENARIOS}
            elif case in ("RIVER_FORMATION", "CARBON"):
                role = "river_source_sha256" if case == "RIVER_FORMATION" else "organic_source_sha256"
                expected = {arm: [result["scenarios"][scenario]["supply_originals"][role]]
                            for arm, scenario in (("baseline", "baseline"), ("changed", "supply"))}
            elif case == donor_contract().case:
                row_fit = fit["baseline"]
                expected = {"baseline": sorted([row_fit["request_sha256"], row_fit["model_sha256"],
                    row_fit["calibration_sha256"], *(control["original_sha256"] for control in row_fit["fit_controls"])])}
            else:
                raise ValueError("Unregistered published endpoint")
            if expected != row["original_inputs"]:
                raise ValueError("Published endpoint anchors differ from the finite roles")

    document("law", protocol["law_sha256"])
    if inherited_material:
        document("inheritedMaterial", geology["materials_sha256"])
    if present_retention:
        if protocol["readout"] != "modern":
            raise ValueError("Present retention requires the selected modern readout")
        document("presentRegistration", geology["receivers_sha256"])
        geometry_policy = document("presentGeometryPolicy", geology["present_transport_sha256"])
        retention_policy = document("presentRetentionPolicy", protocol["modern_charge_sha256"])
        for name, policy in (("presentGeometryAssumptions", geometry_policy),
                             ("presentRetentionAssumptions", retention_policy)):
            pin = _pin(policy["assumptions_sha256"])
            if pin not in closure:
                raise ValueError(f"Required assumptions outside the selected transfer closure: {name}")
            staged[name + ".original"] = open_original(pin)
            source += f"def {name} : String := {json.dumps(pin)}\n"
    if kinetics:
        for arm in ARMS:
            document(arm + "Heat", protocol["heat"][arm])
    for arm in ARMS:
        selected = document(arm + "Supply", protocol["supply"][arm])
        document(arm + "River", selected["river_source_sha256"])
        document(arm + "Carbon", selected["organic_source_sha256"])
    receivers = []
    for index, case in enumerate(CASES):
        for arm in SCENARIOS:
            name = f"receiver{index}{arm.capitalize()}"
            document(name, registration["receivers"][case]["inputs"][arm])
            receivers.append(f"⟨{json.dumps(case)}, {json.dumps(arm)}, {name}⟩")
    source += f"""
def selected : Originals := ⟨transfer, protocol, geology, registration, result, law,
    ⟨⟨baselineSupply, baselineRiver, baselineCarbon⟩, ⟨changedSupply, changedRiver, changedCarbon⟩⟩,
    [{', '.join(receivers)}]⟩

theorem checkedOriginalCharge : (replay selected).isSome = true := by decide +kernel
#print axioms checkedOriginalCharge
#print axioms {MODULE}.allocation_conserves
"""
    if fitted_events:
        source += f"""
def fittedCharge :=
  {FITTED_MODULE}.replay selected ⟨baselineChronology, changedChronology⟩ [{', '.join(fitted_names)}]

theorem checkedFittedEvents : fittedCharge.isSome = true := by decide +kernel
#print axioms checkedFittedEvents
"""
    if kinetics:
        source += f"""
def kineticCharge := {KINETICS_MODULE}.replay selected ⟨baselineHeat, changedHeat⟩

theorem checkedKineticCharge : kineticCharge.isSome = true := by decide +kernel
#print axioms checkedKineticCharge
#print axioms {KINETICS_MODULE}.rounds_outward
"""
    if inherited_material:
        source += f"""
def inherited := {INHERITED_MODULE}.replay selected inheritedMaterial

theorem checkedInheritedMaterial : inherited.isSome = true := by decide +kernel
#print axioms checkedInheritedMaterial
#print axioms GeoLean.Coupling.TimeGeologyMaterialLaw.inherited_exact
"""
    if present_retention:
        source += f"""
def presentOriginals : {PRESENT_MODULE}.Originals :=
  ⟨presentRegistration, presentGeometryPolicy, presentGeometryAssumptions,
    presentRetentionPolicy, presentRetentionAssumptions⟩

def presentGeometry := {PRESENT_MODULE}.replayGeometry selected inheritedMaterial presentOriginals

def presentRetention := {PRESENT_MODULE}.replayRetention selected presentOriginals

theorem checkedPresentGeometry : presentGeometry.isSome = true := by decide +kernel
theorem checkedPresentRetention : presentRetention.isSome = true := by decide +kernel
#print axioms checkedPresentGeometry
#print axioms checkedPresentRetention
#print axioms GeoLean.Coupling.TimeGeologyMaterialLaw.continuation_exact
#print axioms {PRESENT_MODULE}.component_conserves
"""
    if well_forecast:
        source += f"""
def wellForecast := {WELL_MODULE}.replay selected

theorem checkedWholeWellForecast : wellForecast.isSome = true := by decide +kernel
#print axioms checkedWholeWellForecast
"""
    source += f"end {NAMESPACE}\n"
    staged["Proof.lean"] = source.encode("utf-8")
    return staged


def select_replay_files(directory, manifest_name, publication_pin, *, fitted_events=False, kinetics=False,
                        inherited_material=False, present_retention=False, well_forecast=False,
                        read_object=None):
    if manifest_name not in PROFILES:
        raise ValueError("Unknown Source-to-Reservoir manifest name")
    root = _open_directory(directory)
    try:
        manifest = decode(_read(root, manifest_name, publication_pin), LIMITS)
        objects = _open_directory("objects", root)
        try:
            selected_present = present_retention or (well_forecast and manifest["roles"]["readout"] == "modern")
            selected_material = inherited_material or selected_present or well_forecast
            selected_kinetics = kinetics or selected_material
            return _originals(manifest, manifest_name, publication_pin, objects,
                              fitted_events=fitted_events or selected_kinetics, kinetics=selected_kinetics,
                              inherited_material=selected_material, present_retention=selected_present,
                              well_forecast=well_forecast, read_object=read_object or _read)
        finally:
            os.close(objects)
    finally:
        os.close(root)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--manifest", choices=tuple(PROFILES), required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--fitted-events", action="store_true", help="Reconstruct original fit-only event ages and cells.")
    parser.add_argument("--kinetics", action="store_true", help="Reconstruct fitted events and geological charge bands.")
    parser.add_argument("--inherited-material", action="store_true", help="Reconstruct geological material and charge.")
    parser.add_argument("--present-retention", action="store_true",
                        help="Also reconstruct present geometry and separate oil and gas enclosures.")
    parser.add_argument("--well-forecast", action="store_true",
                        help="Reconstruct well support unions without opening observations.")
    args = parser.parse_args()
    files = select_replay_files(args.publication, args.manifest, args.publication_sha256,
                               fitted_events=args.fitted_events, kinetics=args.kinetics,
                               inherited_material=args.inherited_material, present_retention=args.present_retention,
                               well_forecast=args.well_forecast)
    args.output.mkdir()
    for filename, raw in files.items():
        with (args.output / filename).open("xb") as stream:
            stream.write(raw)


if __name__ == "__main__":
    main()
