"""Controls for selecting W39 originals without invoking the SciCert producer."""

import json
from pathlib import Path

import pytest

from geolean.core.codec import canonical, raw_digest
from geolean.core.errors import VerificationError
from tools import prepare_scicert_syntax_publication as ingress


_SOURCE = (Path(__file__).resolve().parent / "fixtures/language_v1_original_imports/relativity.sci")
_REQUEST_ROLES = ("original_source", "case_registration", "language_grammar", "acceptance_findings")
_SCOPE = "SOURCE_BOUND_STATIC_TYPING"


@pytest.fixture
def publication():
    root = _SOURCE.read_bytes()
    provider = b'language "1.0";\nmodule scicert.logic version "1.0";\n'
    files = {
        "original_source": root,
        "logic_source": provider,
        "case_registration": b"scoped case fixture",
        "language_grammar": b"archived grammar",
        "acceptance_findings": b"original fixture findings",
        "provider_grammar": b"selected provider grammar",
    }
    raw_request = {
        "format": "scicert-formal-proof-request/1",
        "task_id": "PROOF-REQUEST-W39-LANG01",
        "formal_task": "GL-W39-LANG01",
        "requested_handoff": "GL-W39-LANG01-HANDOFF",
        "original_publication_task": "W39-LANG01-PUBLISH-INPUTS",
        "scicert_intake_task": "GEOLEAN-IN-W39-LANG01",
        "candidate": {
            "language_version": "1.0",
            "input_identities": {
                **{role: {"path": role, "revision": "1" * 40, **ingress._index(files[role])}
                   for role in _REQUEST_ROLES},
                "module": "dogfood.relativity",
                "module_version": "1.0",
                "required_import": {"module": "scicert.logic", "version": "1.0", "alias": "logic"},
                "original_token_offsets": {
                    "import scicert.logic": 58, "record Separation": 175,
                    "claim invariance": 893, "study relativity_check": 1182,
                },
            },
        },
    }
    files["proof_request"] = canonical(raw_request)
    owner = {"name": "dogfood.relativity", "version": "1.0", "source_sha256": raw_digest(root)}
    imported = {"name": "scicert.logic", "version": "1.0", "source_sha256": raw_digest(provider)}
    lock = {
        "format": "scicert-v1-local-module-lock/1", "root": owner, "symbols": [],
        "modules": [{**imported, "source_bytes": len(provider), "imports": []},
                    {**owner, "source_bytes": len(root), "imports": [{"namespace": "logic", **imported}]}],
        "linked_ast_sha256": raw_digest(b"linked fixture"),
        "semantic_preservation_proved": False, "scientific_qualification_established": False,
    }
    files["module_lock"] = json.dumps(lock, indent=2).encode()
    resolved = raw_digest(canonical(lock))
    ast = {
        "language": "1.0", **owner,
        "declarations": [
            {"kind": "import", "fields": {"name": "scicert.logic", "version": "1.0", "alias": "logic"},
             "span": {"start": 58, "end": 102, "line": 4, "column": 1}},
            {"kind": "record", "span": {"start": 175}},
        ],
    }
    files["positioned_ast"] = canonical(ast)
    candidate = {role: raw_digest(role.encode()) for role in ("source_digest", "build_digest", "registry_digest")}
    authority = dict.fromkeys(ingress._AUTHORITY, False)
    required = {"typed_inputs": "OPEN"}
    files["static_admission"] = canonical({
        "format": "scicert-df01-relativity-admission/1", "status": "OPEN", "scope": _SCOPE,
        "authority": authority, "required_originals": required,
        "module_lock": {"reconstructed": lock, "resolved_sha256": resolved,
                        "selected_original_sha256": raw_digest(files["module_lock"]), "supplied_original_matches": True},
    })
    files["selection"] = canonical({
        "format": ingress.SELECTION, "candidate": candidate, "source_commit": "1" * 40,
        **{role: {"path": role, "sha256": raw_digest(files[role])} for role in ingress._SELECTED},
    })
    marker = {
        "format": ingress.PUBLICATION, "status": "SCOPED_FRONT_END_ORIGINALS_PREPARED",
        "candidate": candidate, "source_commit": "1" * 40, "request_task": "PROOF-REQUEST-W39-LANG01",
        "formal_handoff": "GL-W39-LANG01-HANDOFF", "scope": _SCOPE, "authority": authority,
        "required_originals": required, "module_lock_sha256": resolved, "parser_limits": ingress._PARSER_LIMITS,
    }
    return marker, files


def prepare(marker, files, *, override=None, request=None, first_record=False):
    raw = canonical({**marker, "roles": {name: ingress._index(data) for name, data in files.items()}})
    originals = {raw_digest(content): content for content in files.values()}
    originals.update(override or {})
    return ingress.prepare_publication(
        raw, expected_publication=raw_digest(raw), expected_request=request or raw_digest(files["proof_request"]),
        original=lambda pin, size: originals[pin][:size + 1], first_record=first_record,
    )


def test_prepares_original_prefix_and_keeps_full_proof_open(publication):
    marker, files = publication
    result, lean, retained = prepare(marker, files)
    assert result["format"] == ingress.RESULT and result["generated_source"] == ingress._index(lean)
    assert result["root_owner"] == 1 and result["provider_owner"] == 0
    assert result["expected_import_span"] == {"start": 58, "end": 102, "line": 4, "column": 1}
    assert b"checkOriginalImports defaultLimits ownerBytes nodes 1" in lean
    assert b"checkOriginalImports defaultLimits providerBytes nodes 0" in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False
    assert all(retained[raw_digest(content)] == content for content in files.values())


def test_refuses_a_foreign_request_or_altered_provider(publication):
    marker, files = publication
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_REQUEST"):
        prepare(marker, files, request=raw_digest(b"foreign request"))
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_ORIGINAL"):
        prepare(marker, files, override={raw_digest(files["logic_source"]): b"other provider"})


def test_refuses_a_republished_wrong_lock_or_import_span(publication):
    baseline, inputs = publication
    marker, files = baseline.copy(), inputs.copy()
    lock = json.loads(files["module_lock"])
    lock["modules"][1]["imports"][0]["version"] = "1.1"
    files["module_lock"] = canonical(lock)
    selection = json.loads(files["selection"])
    selection["module_lock"]["sha256"] = raw_digest(files["module_lock"])
    files["selection"] = canonical(selection)
    marker["module_lock_sha256"] = raw_digest(files["module_lock"])
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_LOCK"):
        prepare(marker, files)

    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][0]["span"]["start"] = 59
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_IMPORT"):
        prepare(marker, files)


def record_projection():
    def span(start, end, column):
        return {"start": start, "end": end, "line": 7, "column": column}

    def field(name, start, annotation_start, end, column):
        return {
            "kind": "parameter",
            "fields": {
                "name": name, "type": {"kind": "type", "fields": {"name": "Rational", "args": []},
                                       "span": span(annotation_start, end, column + annotation_start - start)},
            },
            "span": span(start, end, column),
        }

    return {
        "kind": "record",
        "fields": {"name": "Separation", "generics": [],
                   "members": [field("time", 195, 201, 209, 21), field("space", 211, 218, 226, 37)]},
        "span": span(175, 229, 1),
    }


def test_prepares_record_with_all_selected_field_and_type_spans(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][1] = record_projection()
    files["positioned_ast"] = canonical(ast)
    result, lean, _ = prepare(marker, files, first_record=True)
    assert result["format"] == ingress.RECORD_RESULT
    want = result["expected_first_record"]
    assert want["name"] == "Separation"
    assert [field["name"] for field in want["members"]] == ["time", "space"]
    assert [field["type"]["span"]["start"] for field in want["members"]] == [201, 218]
    assert b"checkOriginalFirstRecord defaultLimits original expected" in lean
    assert b"original_owner_import" not in lean
    assert result["kernel_checked"] is result["full_syntax_and_type_proof_established"] is False


def test_record_scope_rejects_an_unadmitted_type_argument(publication):
    marker, files = publication
    ast = json.loads(files["positioned_ast"])
    ast["declarations"][1] = record_projection()
    ast["declarations"][1]["fields"]["members"][0]["fields"]["type"]["fields"]["args"] = ["unselected type"]
    files["positioned_ast"] = canonical(ast)
    with pytest.raises(VerificationError, match="SCICERT_W39_SYNTAX_POSITIONED_RECORD"):
        prepare(marker, files, first_record=True)
