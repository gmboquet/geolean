"""Reopen the exact SciCert Reservoir R01 publication for original-input binding."""

from .codec import canonical, decode, raw_digest
from .errors import require
from . import reservoir_r01_request as r01


MANIFEST = "reservoir-r01-geolean-inputs.json"
FORMAT = "scicert-reservoir-r01-geolean-comparison-inputs/1"
_CODE = "RESERVOIR_R01_PUBLICATION"
_ROLES = ("candidate", "trust", "checker_source", "source_selection", "source_review", "selection", "review")
_FIELDS = ("format", "witness_task", "proof_binding_task", "scope", "candidate", "trust_snapshot_sha256",
           "proof_request_sha256", "roles", "files", "original_roles", "opened_original_sha256s",
           "withheld_unpublished_sha256s", "source_result_sha256", "result_sha256", "decision",
           "formal_handoff_authenticated", "field_qualification_established")


def _trust(raw, selected):
    code = _CODE + "_TRUST"
    value = decode(raw, r01._LIMITS)
    require(type(value) is dict, code)
    if value.get("format") == "scicert-trust-snapshot/0.1":
        value.pop("format")
    names = {"as_of", "expires_at", "issuers"}
    require(names <= value.keys() <= names | {"withdrawn", "advisories"}, code)
    require(type(value["as_of"]) is type(value["expires_at"]) is int
            and 0 <= value["as_of"] <= value["expires_at"] and type(value["issuers"]) is dict, code)
    restricted = set()
    for name in ("withdrawn", "advisories"):
        rows = value.setdefault(name, [])
        require(type(rows) is list and all(type(row) is str for row in rows), code)
        value[name] = sorted(set(rows))
        restricted.update(rows)
    require(raw_digest(b"scicert-core/0.2\0" + canonical(value, r01._LIMITS)) == selected, code)
    return restricted


def manifest(raw, publication_sha256):
    code = _CODE + "_MANIFEST"
    require(r01._pin(publication_sha256), code)
    r01._pinned(raw, publication_sha256, code, r01._SELECTION_MAX)
    value = r01._fields(decode(raw, r01._LIMITS), _FIELDS, code)
    require(raw == canonical(value, r01._LIMITS)
            and (value["format"], value["witness_task"], value["proof_binding_task"], value["scope"])
            == (FORMAT, r01.WITNESS, r01.BIND, r01.REGIME)
            and value["formal_handoff_authenticated"] is False and value["field_qualification_established"] is False
            and all(r01._pin(value[name]) for name in ("trust_snapshot_sha256", "proof_request_sha256",
                                                       "source_result_sha256", "result_sha256")), code)
    roles = r01._fields(value["roles"], _ROLES, code)
    require(all(map(r01._pin, roles.values())), code)
    for index, left in enumerate(_ROLES):
        for right in _ROLES[index + 1:]:
            require(roles[left] != roles[right] or (left, right) in {
                ("source_selection", "selection"), ("source_review", "review")}, code)
    opened = r01._roster(value["opened_original_sha256s"], code)
    withheld = r01._roster(value["withheld_unpublished_sha256s"], code)
    require(len(opened) + len(withheld) <= 128 and opened.isdisjoint(roles.values())
            and withheld.isdisjoint({publication_sha256, *opened, *roles.values()})
            and publication_sha256 not in opened | set(roles.values()), code)
    files = r01._fields(value["files"], opened | set(roles.values()), code)
    for pin, raw_entry in files.items():
        entry = r01._fields(raw_entry, ("path", "sha256", "bytes"), code)
        require(entry["sha256"] == pin and entry["path"] == "objects/" + pin[7:]
                and type(entry["bytes"]) is int and 0 < entry["bytes"] <= r01._LIMITS.bytes, code)
    require(sum(file["bytes"] for file in files.values()) <= 64 * 1024 * 1024, code)
    return value


def _translation(source_selection, portable_selection, source_review, portable_review, publication):
    code = _CODE + "_TRANSLATION"
    selection = decode(source_selection, r01._LIMITS)
    require(type(selection) is dict and type(selection.get("originals")) is dict
            and all(map(r01._pin, selection["originals"])), code)
    for pin, ref in selection["originals"].items():
        require(r01._fields(ref, ("path", "sha256"), code)["sha256"] == pin, code)
    expected_selection = {**selection, "originals": {pin: {"path": pin[7:], "sha256": pin} for pin in selection["originals"]}}
    require(canonical(expected_selection, r01._LIMITS) == portable_selection, code)
    review = decode(source_review, r01._LIMITS)
    require(type(review) is dict and canonical(review, r01._LIMITS) == source_review
            and review.get("selection_sha256") == raw_digest(source_selection), code)
    old_result = review.pop("result_sha256", None)
    require(old_result == publication["source_result_sha256"] == raw_digest(canonical(review, r01._LIMITS)), code)
    review["selection_sha256"] = raw_digest(portable_selection)
    new_result = raw_digest(canonical(review, r01._LIMITS))
    require(new_result == publication["result_sha256"], code)
    require(canonical({**review, "result_sha256": new_result}, r01._LIMITS) == portable_review, code)


def bind(raw, *, publication_sha256, proof_request_sha256, candidate, trust_sha256, original, unavailable=frozenset()):
    """Authenticate exact archive bytes to host-selected roots and bind the finite comparison."""
    code = _CODE + "_BINDING"
    published = manifest(raw, publication_sha256)
    candidate = r01._fields(candidate, ("source_digest", "build_digest", "registry_digest"), code)
    require(all(map(r01._pin, (*candidate.values(), proof_request_sha256, trust_sha256)))
            and type(unavailable) is frozenset and all(map(r01._pin, unavailable))
            and published["candidate"] == candidate and published["trust_snapshot_sha256"] == trust_sha256
            and published["proof_request_sha256"] == proof_request_sha256, code)
    roster = published["files"]
    roles = published["roles"]
    challenged = {publication_sha256, trust_sha256, *candidate.values(), *roster,
                  published["source_result_sha256"], published["result_sha256"]}
    require(challenged.isdisjoint(unavailable), code)
    captured = {}

    def read(pin, maximum):
        require(pin in roster and roster[pin]["bytes"] <= maximum, code)
        size = roster[pin]["bytes"]
        if pin not in captured:
            original_raw = r01._pinned(original(pin, size), pin, code, size)
            require(len(original_raw) == size, code)
            captured[pin] = original_raw
        return captured[pin]

    trust = _trust(read(roles["trust"], r01._LIMITS.bytes), trust_sha256)
    require(challenged.isdisjoint(trust) and decode(read(roles["candidate"], r01._SELECTION_MAX), r01._LIMITS) == candidate, code)
    selection = read(roles["selection"], r01._SELECTION_MAX)
    review = read(roles["review"], r01._LIMITS.bytes)
    _translation(read(roles["source_selection"], r01._SELECTION_MAX), selection,
                 read(roles["source_review"], r01._LIMITS.bytes), review, published)
    result = r01.bind(selection, review, selection_sha256=roles["selection"], review_sha256=roles["review"],
                      proof_request_sha256=proof_request_sha256, candidate=candidate, trust_sha256=trust_sha256,
                      checker_source=read(roles["checker_source"], r01._SELECTION_MAX),
                      read_original=lambda reference, limit: read(reference["sha256"], limit),
                      unavailable=unavailable | frozenset(filter(r01._pin, trust)))
    require(result["result_sha256"] == published["result_sha256"]
            and result["projection_decision"] == published["decision"]
            and result["original_roles"] == published["original_roles"]
            and result["opened_original_sha256s"] == published["opened_original_sha256s"]
            and result["unopened_protected_sha256s"] == published["withheld_unpublished_sha256s"]
            and captured.keys() == roster.keys(), code)
    return {**result, "publication_sha256": publication_sha256, "publication_originals_bound": True}, captured, review
