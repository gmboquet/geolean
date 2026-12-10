"""Physical completion requires an explicit reviewed basis and a compatible paper theorem."""

import hashlib
import json
from pathlib import Path
import sys

import pytest

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "tools"))
import check_earth_challenge_complete_theories as completion
from physical_basis import basis_checks

SCOPE = "finite-particle-linear-momentum/1"
LAW = "ROOT_LOCAL_LINEAR_MOMENTUM_CONSERVATION"
NEWTON = "GeoLean.Physics.NewtonianMomentum"
ROOT = NEWTON + ".total_balance"
CERTIFICATE = NEWTON + ".total_balance_basis"
NODES = {LAW: {"kind": "fundamental_law", "formalization_status": "STARTING_PHYSICS_LAW_ASSUMED",
               "lean_modules": []},
         "ROUTE": {"kind": "paper_route", "lean_modules": []}}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


@pytest.fixture
def review_case(tmp_path):
    # Only the kernel and its pretty-printed report are stubbed. The review,
    # pages, module closure, binder correspondence and statement hashes are
    # read by the normal verifier.
    source_bytes = b"source-version-fixture"
    page_bytes = b"page-one-fixture"
    (tmp_path / "source").write_bytes(source_bytes)
    (tmp_path / "page").write_bytes(page_bytes)
    source = {
        "source_id": "case", "doi_family": "family", "original_pdf_sha256": digest(source_bytes),
        "original_pdf_path_in_external_corpus": "source", "route_ids": ["ROUTE"],
        "scientific_workflow_review_status": "ELIGIBLE_SOURCE_CHECKED_WORKFLOW",
        "source_theory_receipt_sha256": None, "source_reviewed_workflow_sha256": digest(b"workflow"),
    }
    anchor = {"page": 1, "locator": "equation", "interpretation": "fixture model"}
    statement = f"∀ w : {NEWTON}.World, {NEWTON}.Laws w → {NEWTON}.TotalBalance w"
    binders = [
        {"name": "w", "type": NEWTON + ".World", "proposition": False},
        {"name": "h", "type": NEWTON + ".Laws w", "proposition": True},
    ]
    root = {**anchor, "theorem": ROOT, "statement_sha256": digest(statement.encode())}
    review = {
        "format": "earth-source-complete-lean-theory-review/1", "source_id": "case",
        "doi_family": "family", "canonical_family": "family", "family_resolution": "one version",
        "paper_version": "fixture", "original_pdf_sha256": digest(source_bytes),
        "workflow_evidence_sha256": source["source_reviewed_workflow_sha256"],
        "open_issues": [], "full_scicert_certificate_issued": False,
        "reviewed_pages": [{"physical_pdf_page": 1, "visually_inspected": True, "path": "page",
                            "sha256": digest(page_bytes)}],
        "model_scope": {k: anchor for k in completion.SCOPE_FIELDS},
        "paper_theorem": root, "claims": {"balance": root},
        "binders": [{**anchor, **binder} for binder in binders],
        "dependency_discharges": {
            "ROUTE": {**anchor, "kind": "paper_theorem"},
            LAW: {**anchor, "kind": "source_hypothesis", "binder_index": 1},
        },
        "lean_module_sha256": completion.module_source_hashes(REPO, [NEWTON], {}),
    }
    return source, review, {"theorem": ROOT, "module": NEWTON, "statement": statement,
                            "binders": binders, "axioms": ["propext"]}


def verify(tmp_path, source, review):
    raw = json.dumps(review).encode()
    (tmp_path / "review.json").write_bytes(raw)
    binding = {"path": "review.json", "sha256": digest(raw)}
    return completion.verified_completions(REPO, tmp_path, [(source, binding, set(NODES))], NODES)["case"]


@pytest.mark.parametrize("explicit_scope", [False, True])
def test_same_paper_needs_explicit_scope_for_physical_credit(tmp_path, monkeypatch, review_case, explicit_scope):
    source, review, root_report = review_case
    if explicit_scope:
        review["physical_scope"] = SCOPE

    def kernel(repo, requests, checks):
        if explicit_scope:
            assert set(requests) == {ROOT, CERTIFICATE}
            assert any("∀ w" in check and ("@" + ROOT) in check for check in checks)
            assert any("PhysicalConsequence" in check and CERTIFICATE in check for check in checks)
        else:
            assert set(requests) == {ROOT}
            assert not checks
        return {name: dict(root_report, theorem=name) for name in requests}

    monkeypatch.setattr(completion, "lean_reports", kernel)
    result = verify(tmp_path, source, review)
    assert result["paper_theorem"] == ROOT
    if explicit_scope:
        assert result["physical_basis"] == {"scope": SCOPE, "certificate": CERTIFICATE}
    else:
        assert "physical_basis" not in result


@pytest.mark.parametrize("scope", ["", None, [], {}, "unreviewed/1"])
def test_rejects_supplied_empty_or_unreviewed_scope(review_case, scope):
    _, review, _ = review_case
    with pytest.raises(ValueError, match="physical scope"):
        basis_checks(dict(review, physical_scope=scope), NODES)


def test_scope_requires_its_own_basic_law(review_case):
    _, review, _ = review_case
    review["physical_scope"] = SCOPE
    del review["dependency_discharges"][LAW]
    review["dependency_discharges"]["ROOT_THERMODYNAMICS"] = {"kind": "source_hypothesis"}
    with pytest.raises(ValueError, match=LAW):
        basis_checks(review, NODES)


def test_rejects_undeclared_independent_input(review_case):
    _, review, _ = review_case
    review["physical_scope"] = SCOPE
    review["dependency_discharges"]["INPUT_BOUNDARY_CONDITION"] = {"kind": "source_hypothesis"}
    with pytest.raises(ValueError, match="source premise"):
        basis_checks(review, NODES)


def test_mismatched_root_sent_to_kernel_and_rejection_propagates(tmp_path, monkeypatch, review_case):
    source, review, _ = review_case
    wrong_root = NEWTON + ".no_universal_momentum_value"
    review["physical_scope"] = SCOPE
    review["paper_theorem"]["theorem"] = wrong_root

    def reject_wrong_type(repo, requests, checks):
        assert wrong_root in requests
        assert any(check.endswith("@" + wrong_root) and ".TotalBalance w" in check for check in checks)
        raise ValueError("kernel type mismatch")

    monkeypatch.setattr(completion, "lean_reports", reject_wrong_type)
    with pytest.raises(ValueError, match="kernel type mismatch"):
        verify(tmp_path, source, review)


@pytest.mark.parametrize("replacement", ["theorem", "state_binder"])
def test_physical_root_must_be_bound_to_a_law_premise(tmp_path, review_case, monkeypatch, replacement):
    source, review, _ = review_case
    review["physical_scope"] = SCOPE
    law = review["dependency_discharges"][LAW]
    if replacement == "theorem":
        law.update(kind="lean_theorem", theorem=NEWTON + ".no_universal_momentum_value",
                   statement_sha256=digest(b"some other theorem"))
    else:
        law["binder_index"] = 0

    def unexpected_kernel(*args):
        pytest.fail("invalid physical-law discharge reached the Lean audit")

    monkeypatch.setattr(completion, "lean_reports", unexpected_kernel)
    with pytest.raises(ValueError):
        verify(tmp_path, source, review)
