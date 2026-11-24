"""Bind the host-selected Water–Carbon v2 replay request to its publication."""

from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
import re
import stat
from typing import Callable

from .budget import Limits
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require


REQUEST_FORMAT = "scicert-water-carbon-geolean-signed-replay-request/2"
REPORT_FORMAT = "geolean-water-carbon-signed-consumer-replay/2"
PUBLICATION_FORMAT = "scicert-water-carbon-input-publication/3"
MANIFEST = "water-carbon-originals.json"
TASK = "GL-L-WATER-CARBON-HANDOFF"
CLAIM_ROLES = ("shared_support", "signed_nominal_conservation", "shared_uncertainty", "controlled_feedback")
LIMITS = Limits(bytes=4 * 1024 * 1024)
# The hydraulic packet can carry one 2 MiB mesh and four 16 MiB originals.
MAX_OBJECT_BYTES = 66 * 1024 * 1024 + 20 + len(b"scicert-flood-wet-dry-hydraulic-input/1\n")
MAX_STATEMENT_BYTES = 64 * 1024 * 1024
MAX_ARCHIVE_BYTES = 512 * 1024 * 1024
MAX_FILES = 2 * 256 + 32
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_REVISION = re.compile(r"[0-9a-f]{40}")
_DECLARATION = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")
_CONTEXT = ("proof_environment_sha256", "compiler_sha256", "import_inventory_sha256")
_CANDIDATE = ("source_digest", "build_digest", "registry_digest")
_REGIMES = {
    "FLOODING": "wet_dry_shocks_structures_and_sediment",
    "CARBON": "river_wetland_and_lateral_fluxes",
}
_COMPANION = (
    "selection_sha256", "regime_root_sha256", "native_lineage_sha256", "publication_sha256",
    "handoff_sha256", "binding_sha256", "published_native_result_sha256", "intake_result_sha256",
    "binding_context_sha256",
)
_MANIFEST_PINS = ("selection_sha256", "receipt_sha256", "published_receipt_sha256", "approval_sha256",
                  "trust_snapshot_sha256")
_OPEN_FLAGS = ("geolean_handoff_bound", "independent_cross_pilot_requirement_met", "field_qualification_established")
_ROLE_GROUPS = {"w52", "donor_export", "receiver", "feedback", "field_observations"}
_OPTIONAL_GROUPS = {"flooding_boundary", "sediment_transfer", "groundwater_stock", "groundwater_measurement"}
_FINITE_ROLES = ("inventory_sha256", "w52_source_sha256", "w52_request_sha256", "w52_candidate_sha256",
                 "w52_suite_sha256", "transfer_request_sha256")
_REPLAY_ROLES = ("w52_link_result_sha256", "checker_build", "proof_environment_sha256", "decision_projection_sha256")


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def _pin(value, code):
    require(type(value) is str and _PIN.fullmatch(value), code)
    return value


def _pins(values, code):
    return {_pin(value, code) for value in values}


def _object(value, code):
    require(type(value) is dict, code)
    return value


def _revision(value, code):
    require(type(value) is str and _REVISION.fullmatch(value), code)


@contextmanager
def _directory(name, *, parent=None):
    try:
        fd = os.open(name, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=parent)
    except OSError as error:
        raise VerificationError("WATER_CARBON_SIGNED_DIRECTORY", str(name)) from error
    try:
        yield fd
    finally:
        os.close(fd)


def _contents(directory, expected):
    seen = set()
    with _directory(".", parent=directory) as scan, os.scandir(scan) as entries:
        for item in entries:
            require(item.name in expected, "WATER_CARBON_SIGNED_CONTENTS", item.name)
            seen.add(item.name)
    require(seen == expected, "WATER_CARBON_SIGNED_CONTENTS")


def _measure(directory, name, budget, maximum, *, pin=None, size=None, retain=True):
    budget.tick()
    try:
        fd = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    except OSError as error:
        raise VerificationError("WATER_CARBON_SIGNED_FILE", name) from error
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and before.st_nlink == 1, "WATER_CARBON_SIGNED_FILE", name)
        require(0 < before.st_size <= maximum and (size is None or before.st_size == size),
                "WATER_CARBON_SIGNED_SIZE", name)
        digest, total = sha256(), 0
        kept = bytearray() if retain else None
        while block := stream.read(1024 * 1024):
            budget.tick()
            total += len(block)
            require(total <= before.st_size, "WATER_CARBON_SIGNED_SIZE", name)
            digest.update(block)
            if kept is not None:
                kept.extend(block)
        after = os.fstat(stream.fileno())
        require(total == before.st_size and after.st_size == before.st_size and after.st_nlink == before.st_nlink
                and before.st_mtime_ns == after.st_mtime_ns and before.st_ctime_ns == after.st_ctime_ns,
                "WATER_CARBON_SIGNED_FILE_CHANGED", name)
        require(pin is None or "sha256:" + digest.hexdigest() == pin, "WATER_CARBON_SIGNED_DIGEST", name)
        return None if kept is None else bytes(kept)


def _request(raw):
    code = "WATER_CARBON_SIGNED_REQUEST"
    request = _fields(decode(raw, LIMITS), (
        "format", "task_id", "inputs", "candidate", "geolean_revision", *_CONTEXT,
        "claims", "remaining_premises", "publication", "statements",
    ), code)
    require(raw == canonical(request, LIMITS) and (request["format"], request["task_id"], request["publication"]) ==
            (REQUEST_FORMAT, TASK, f"publication/{MANIFEST}"), code)
    _revision(request["geolean_revision"], code)
    _pins((request[name] for name in _CONTEXT), code)
    _pins(_fields(request["candidate"], _CANDIDATE, code).values(), code)
    inputs = _fields(request["inputs"], ("publication", "proof_request", "link_graph", "endpoints",
                                         "conditional_link_status"), code)
    _pins((inputs[name] for name in ("publication", "proof_request", "link_graph")), code)
    require(inputs["conditional_link_status"] in ("OPEN", "REJECTED"), code)
    claims = _fields(request["claims"], CLAIM_ROLES, code)
    statements = _fields(request["statements"], CLAIM_ROLES, code)
    premises = _fields(request["remaining_premises"], CLAIM_ROLES, code)
    declarations = {}
    for role in CLAIM_ROLES:
        claim = _fields(claims[role], ("declaration", "statement_sha256"), code)
        declaration, pin = claim["declaration"], _pin(claim["statement_sha256"], code)
        require(type(declaration) is str and len(declaration) <= 256 and _DECLARATION.fullmatch(declaration)
                and declarations.setdefault(declaration, pin) == pin, code)
        require(statements[role] == {"file": f"claim-{role}", "sha256": pin}, code)
        rows = premises[role]
        require(type(rows) is list and all(type(row) is str and row.strip() for row in rows)
                and len(set(rows)) == len(rows), code)
    return request


def _file_inventory(files):
    code = "WATER_CARBON_SIGNED_INVENTORY"
    require(type(files) is dict and 0 < len(files) <= MAX_FILES, code)
    total = 0
    for pin, row in files.items():
        _pin(pin, code)
        _fields(row, ("path", "bytes", "sha256"), code)
        require(row["sha256"] == pin and row["path"] == f"objects/{pin[7:]}"
                and type(row["bytes"]) is int and 0 < row["bytes"] <= MAX_OBJECT_BYTES, code, pin)
        total += row["bytes"]
        require(total <= MAX_ARCHIVE_BYTES, code)


def _endpoint_roots(endpoints, link_graph):
    code = "WATER_CARBON_SIGNED_ENDPOINTS"
    endpoints = _fields(endpoints, _REGIMES, code)
    originals, companions = set(), set()
    for case, regime in _REGIMES.items():
        companion = case.lower() + "_r03"
        entry = _fields(endpoints[case], ("charter_sha256", "native_result_sha256", "native_graph_sha256",
                                          "regime_cell", companion), code)
        _pin(entry["native_graph_sha256"], code)
        require(entry["regime_cell"] == regime, code, case)
        originals |= _pins((entry["charter_sha256"], entry["native_result_sha256"]), code)
        fields = _COMPANION + (("approval_lineage_sha256",) if case == "CARBON" else ())
        pins = _pins(_fields(entry[companion], fields, code).values(), code)
        require(len(pins) == len(fields) and companions.isdisjoint(pins), code, case)
        companions |= pins
    require(endpoints["CARBON"]["native_graph_sha256"] == link_graph
            and endpoints["FLOODING"]["native_graph_sha256"] != link_graph, code)
    return originals, companions


def _publication(raw, request):
    code = "WATER_CARBON_SIGNED_PUBLICATION"
    manifest = _fields(decode(raw, LIMITS), (
        "format", "task_id", "status", "source_revision", "candidate", "scope", "endpoints", "files",
        "conditional_link_status", *_MANIFEST_PINS, *_OPEN_FLAGS,
    ), code)
    require(raw == canonical(manifest, LIMITS) and (
        manifest["format"], manifest["task_id"], manifest["status"]
    ) == (PUBLICATION_FORMAT, "L-WATER-CARBON-INPUTS", "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN")
        and all(manifest[name] is False for name in _OPEN_FLAGS), code)
    _revision(manifest["source_revision"], code)
    pins = _pins((manifest[name] for name in _MANIFEST_PINS), code)
    inputs = request["inputs"]
    require(all(manifest[key] == inputs[key] for key in ("endpoints", "conditional_link_status"))
            and request["candidate"] == manifest["candidate"], code)
    files = manifest["files"]
    _file_inventory(files)
    originals, companions = _endpoint_roots(manifest["endpoints"], inputs["link_graph"])
    reserved = pins | {inputs["publication"], inputs["link_graph"], *request["candidate"].values(),
                       manifest["endpoints"]["FLOODING"]["native_graph_sha256"]}
    require(companions.isdisjoint(files.keys() | reserved), code)
    require({inputs["publication"], manifest["trust_snapshot_sha256"]}.isdisjoint(files), code)
    scope = _object(manifest["scope"], code)
    derived = _object(scope.get("derived_roots"), code)
    require((scope.get("format"), scope.get("link_id")) == ("scicert-water-carbon-publication-scope/1", "L-WATER-CARBON")
            and scope.get("regimes") == _REGIMES and all(scope.get(key) == manifest[key] for key in
                ("candidate", "approval_sha256", "conditional_link_status"))
            and scope.get("proof_request_sha256") == inputs["proof_request"]
            and derived.get("graph_sha256") == inputs["link_graph"], code)
    contract = _pin(scope.get("contract_sha256"), code)
    originals.update((manifest["selection_sha256"], manifest["published_receipt_sha256"], manifest["approval_sha256"],
                      inputs["proof_request"], contract))
    require(originals <= files.keys(), code)
    return manifest


def _role_pins(value, code):
    pending, pins = [value], set()
    while pending:
        entry = pending.pop()
        if type(entry) is dict:
            pending.extend(entry.values())
        else:
            pins.add(_pin(entry, code))
    return pins


def _reference_pins(value, code):
    refs = _object(value, code)
    for pin, item in refs.items():
        _pin(pin, code)
        _fields(item, ("path", "sha256"), code)
        require(item["sha256"] == pin and type(item["path"]) is str and item["path"], code)
    return set(refs)


def _bind_original_metadata(request, manifest, read):
    code = "WATER_CARBON_SIGNED_SCOPE"
    scope, inputs = manifest["scope"], request["inputs"]
    proof_request = _object(decode(read(inputs["proof_request"], LIMITS.bytes), LIMITS), code)
    require((proof_request.get("format"), proof_request.get("task_id"), proof_request.get("phase"),
             proof_request.get("status"), proof_request.get("interface")) ==
            ("scicert-formal-proof-request/1", "PROOF-REQUEST-L-WATER-CARBON", "prepare",
             "PREPARED_SOURCE_SCOPE", "L-WATER-CARBON"), code)
    contract = _fields(proof_request.get("contract"), ("path", "sha256", "bytes"), code)
    contract_pin = scope["contract_sha256"]
    require(contract["path"] == "contracts/formal-task-handoffs.json" and contract["sha256"] == contract_pin
            and type(contract["bytes"]) is int and manifest["files"][contract_pin]["bytes"] == contract["bytes"], code)

    selection = _fields(decode(read(manifest["selection_sha256"], LIMITS.bytes), LIMITS), (
        "format", "source_revision", "candidate", "receipt_sha256", "w52", "endpoints", "originals",
        "approval_sha256", "proof_request_sha256", "formal_contract_sha256", "pilot_contract_sha256",
        "flooding_r03_selection", "carbon_r03_selection",
    ), code)
    require(selection.get("format") == "scicert-water-carbon-input-publication-selection/3"
            and all(selection.get(key) == manifest[key] for key in
                ("source_revision", "candidate", "receipt_sha256", "approval_sha256"))
            and selection.get("proof_request_sha256") == inputs["proof_request"]
            and selection.get("formal_contract_sha256") == contract_pin, code)
    outer = _reference_pins(selection.get("originals"), code)
    selectors = _fields(selection.get("endpoints"), _REGIMES, code)
    endpoint_pins = []
    for case in _REGIMES:
        published = manifest["endpoints"][case]
        require(selectors[case] == {
            key: published[key] for key in ("charter_sha256", "native_result_sha256")
        }, code)
        companion = case.lower() + "_r03"
        selector = _fields(selection.get(companion + "_selection"), ("path", "sha256"), code)
        require(selector["sha256"] == published[companion]["selection_sha256"], code)
        endpoint_pins.extend(selectors[case].values())

    approval = _object(decode(read(manifest["approval_sha256"], LIMITS.bytes), LIMITS), code)
    require(approval.get("format") == "scicert-w52-water-carbon-host-approval/1"
            and approval.get("candidate") == manifest["candidate"], code)
    approved = _reference_pins(approval.get("originals"), code)
    released = approval.get("released_field_sha256s")
    require(type(released) is list and released, code)
    release_pins = _pins(released, code)
    require(len(release_pins) == len(released) and release_pins <= approved and outer.isdisjoint(release_pins), code)
    metadata = {manifest["selection_sha256"], manifest["published_receipt_sha256"]}
    require(approved.isdisjoint(metadata | {manifest["approval_sha256"]}) and outer.isdisjoint(metadata)
            and manifest["files"].keys() == outer | approved | metadata, code)

    roles = _object(scope.get("input_roots"), code)
    require(_ROLE_GROUPS <= roles.keys() <= (_ROLE_GROUPS | _OPTIONAL_GROUPS), code)
    finite = _fields(roles["w52"], _FINITE_ROLES, code)
    w52_selection = _fields(selection.get("w52"), ("source_sha256", "request_sha256", "inventory_sha256",
                                                  "original_sha256s"), code)
    w52 = w52_selection["original_sha256s"]
    require(type(w52) is list and 0 < len(w52) <= 256, code)
    w52_pins = _pins(w52, code)
    require(len(w52_pins) == len(w52) and _pins(finite.values(), code) <= w52_pins <= outer, code)
    outer_roots = (*endpoint_pins, manifest["approval_sha256"], inputs["proof_request"], contract_pin)
    require(len(set(outer_roots)) == len(outer_roots) and w52_pins.isdisjoint(outer_roots)
            and outer == w52_pins.union(outer_roots), code)
    require(len(set(finite.values())) == len(finite)
            and finite["w52_source_sha256"] == w52_selection["source_sha256"]
            and finite["w52_request_sha256"] == w52_selection["request_sha256"]
            and finite["inventory_sha256"] == w52_selection["inventory_sha256"] == selection["pilot_contract_sha256"], code)
    require(all(_role_pins(roles[group], code) <= approved for group in roles.keys() - {"w52"}), code)
    receiver = _object(roles["receiver"], code)
    lineage = {
        **finite,
        "receiver_protocol_sha256": _pin(receiver.get("receiver_protocol_sha256"), code),
        "receiver_run_sha256": _pin(receiver.get("receiver_run_sha256"), code),
        "graph_sha256": inputs["link_graph"],
        "trust_snapshot_sha256": manifest["trust_snapshot_sha256"],
        **{role: _pin(approval.get(role), code) for role in _REPLAY_ROLES},
    }
    require(all(approval.get(role) == pin for role, pin in lineage.items()), code)

    replay_raw = read(manifest["published_receipt_sha256"], LIMITS.bytes)
    replay = _object(decode(replay_raw, LIMITS), code)
    require(replay_raw == canonical(replay, LIMITS) and (
        replay.get("format"), replay.get("status"), replay.get("link_id"), replay.get("graph_sha256")
    ) == ("scicert-w52-water-carbon-host-replay/1", "SCOPED_NATIVE_RECEIVER_REPLAY", "L-WATER-CARBON", inputs["link_graph"])
        and replay.get("result_sha256") == manifest["receipt_sha256"]
        and all(replay.get(key) == manifest[key] for key in
                ("candidate", "approval_sha256", "trust_snapshot_sha256", "conditional_link_status"))
        and all(replay.get(role) == pin for role, pin in lineage.items())
        and replay.get("released_field_sha256s") == sorted(release_pins), code)
    body = {key: value for key, value in replay.items() if key != "result_sha256"}
    require(raw_digest(canonical(body, LIMITS)) == manifest["receipt_sha256"], code)

    registered = _fields(proof_request.get("registered_model"),
                         ("mode", "adopted_model_sha256", "endpoint_root_digests"), code)
    require(type(registered["mode"]) is str and registered["mode"].strip(), code)
    endpoints = _fields(registered.get("endpoint_root_digests"),
                        (f"PILOT-{case}-R03-NATIVE" for case in _REGIMES), code)
    for case in _REGIMES:
        pin = endpoints[f"PILOT-{case}-R03-NATIVE"]
        require(pin is None or pin == manifest["endpoints"][case]["native_graph_sha256"], code)
    adopted_model = registered.get("adopted_model_sha256")
    if adopted_model is not None:
        _pin(adopted_model, code)
        feedback = _object(roles["feedback"], code)
        execution = _object(decode(read(_pin(feedback.get("execution_protocol"), code), LIMITS.bytes), LIMITS), code)
        protocol = _pin(execution.get("feedback_protocol"), code)
        require({protocol, adopted_model} <= approved, code)
        plan = _object(decode(read(protocol, LIMITS.bytes), LIMITS), code)
        require(plan.get("model_sha256") == adopted_model, code)
    return proof_request


@dataclass(frozen=True)
class SignedReplayInputs:
    request_sha256: str
    request: dict
    publication: dict
    proof_request: dict
    read_original: Callable[[str, int], bytes]
    read_statement: Callable[[str], bytes]


@contextmanager
def open_signed_replay_inputs(request_path, *, budget):
    """Validate the archive staged by the host after it authenticates the signed handoff."""
    request_path = Path(request_path)
    with ExitStack() as stack:
        root = stack.enter_context(_directory(request_path.parent))
        request_raw = _measure(root, request_path.name, budget, LIMITS.bytes)
        request = _request(request_raw)
        publication = stack.enter_context(_directory("publication", parent=root))
        publication_raw = _measure(publication, MANIFEST, budget, LIMITS.bytes, pin=request["inputs"]["publication"])
        manifest = _publication(publication_raw, request)
        sizes = {pin: row["bytes"] for pin, row in manifest["files"].items()}
        statement_pins = {role: ref["sha256"] for role, ref in request["statements"].items()}
        objects = stack.enter_context(_directory("objects", parent=publication))
        names = {pin[7:] for pin in sizes}
        _contents(publication, {MANIFEST, "objects"})
        _contents(objects, names)

        def read_original(pin, maximum=MAX_OBJECT_BYTES):
            _pin(pin, "WATER_CARBON_SIGNED_UNSELECTED_ORIGINAL")
            require(pin in sizes, "WATER_CARBON_SIGNED_UNSELECTED_ORIGINAL", pin)
            return _measure(objects, pin[7:], budget, min(maximum, MAX_OBJECT_BYTES),
                            pin=pin, size=sizes[pin])

        def read_statement(role, *, retain=True):
            require(role in CLAIM_ROLES, "WATER_CARBON_SIGNED_UNSELECTED_STATEMENT")
            return _measure(root, f"claim-{role}", budget, MAX_STATEMENT_BYTES, pin=statement_pins[role], retain=retain)

        proof_request = _bind_original_metadata(request, manifest, read_original)
        for role in CLAIM_ROLES:
            read_statement(role, retain=False)
        for pin, size in sizes.items():
            _measure(objects, pin[7:], budget, MAX_OBJECT_BYTES, pin=pin, size=size, retain=False)
        _contents(objects, names)
        _contents(publication, {MANIFEST, "objects"})
        yield SignedReplayInputs(raw_digest(request_raw), request, manifest, proof_request,
                                 read_original, read_statement)
