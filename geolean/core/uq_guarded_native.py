"""Replay one requested UQ theorem profile using its original documents."""

import json
from pathlib import Path
import re

from .budget import Budget
from .codec import decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.UQ.GuardedSource"
ORIGINAL_ROLES = ("source", "request", "law", "evidence")
METHOD_AUDITS = tuple(f"{MODULE}.{name}" for name in (
    "Certificate.scope_sound", "Certificate.sound", "selected_sound", "selected_scope_authority",
))
_NAMESPACE = "GuardedUQInput"
_PROFILES = {
    "forward/v2": "forwardEnclosure",
    "continuous-posterior/v2": "conditionalPosterior",
    "robust-global-dual/v2": "globalMomentBound",
}
_SOURCE_LIMIT = 262_144
PARTITIONED_PROFILE = "partitioned-global-dual"
PARTITIONED_ROLES = ("request", "model", "law", "witness", "report")
_PARTITIONED_MODULE = "GeoLean.UQ.PartitionedDualGuard"
_PARTITIONED_NAMESPACE = "PartitionedDualInput"
_PARTITIONED_AUDITS = tuple(f"{_PARTITIONED_MODULE}.{name}" for name in (
    "certificate_claim", "selected_claim", "selected_refusal",
))
_PARTITIONED_FAILURES = frozenset({
    "requestRejected", "modelRejected", "lawRejected", "witnessRejected", "reportRejected",
    "originalMismatch", "scopeMismatch", "invalidPartition", "invalidDual", "invalidWitness",
    "projectionMismatch", "ceilingExceeded",
})


def _byte_definition(role, original):
    require(all(32 <= byte <= 126 or byte in (9, 10, 13) for byte in original),
            "UQ_ORIGINAL_ASCII", role)
    text = original.decode("ascii")
    chunks = [json.dumps(text[start:start + 4096]) for start in range(0, len(text), 4096)]
    fragments = ",\n  ".join(f"{chunk}.toUTF8.data.toList" for chunk in chunks)
    return f"def {role}Bytes : List UInt8 := List.flatten [\n  {fragments}]\n"


def _render_scope(originals, limits):
    law, evidence, source = (decode(originals[role], limits) for role in ("law", "evidence", "source"))
    try:
        scope = {
            "law": {
                "family": law["projection"]["family"],
                "model_premises": law["projection"]["model_premises"],
                "origin": law["origin"],
                "assumptions": law["assumptions"],
            },
            "evidence": {"origin": evidence["origin"], "assumptions": evidence["assumptions"]},
            "surrogate_basis": source["channels"]["surrogate"]["basis"],
        }
    except (KeyError, TypeError) as exc:
        raise VerificationError("UQ_ORIGINAL_SCOPE") from exc
    model = scope["law"]
    support = scope["evidence"]
    texts = (model["origin"], model["family"], support["origin"], scope["surrogate_basis"])
    lists = (model["assumptions"], model["model_premises"], support["assumptions"])
    require(all(type(value) is str for value in texts), "UQ_ORIGINAL_SCOPE")
    require(all(type(items) is list and all(type(item) is str for item in items) for items in lists),
            "UQ_ORIGINAL_SCOPE")
    origin, family, evidence_origin, basis = map(json.dumps, texts)
    assumptions, premises, evidence_assumptions = map(json.dumps, lists)
    return scope, f"⟨⟨{origin}, {assumptions}, {family}, {premises}⟩, {evidence_origin}, {evidence_assumptions}, {basis}⟩"


def render_source(profile, originals, expected_request_sha256, *, budget, refusal=False):
    """Embed exact bytes and render a fixed positive or adversarial proposition."""
    require(type(profile) is str and profile in _PROFILES, "UNSUPPORTED_UQ_PROFILE")
    require(type(originals) is dict, "UQ_ORIGINAL_ROLES")
    originals = dict(originals)
    require(set(originals) == set(ORIGINAL_ROLES), "UQ_ORIGINAL_ROLES")
    limits = budget.limits
    max_source = min(_SOURCE_LIMIT, limits.bytes)
    require(all(type(raw) is bytes and raw for raw in originals.values()), "BYTE_INPUT_REQUIRED")
    require(sum(map(len, originals.values())) <= max_source, "KERNEL_SOURCE_BYTE_LIMIT")
    measured = {role: raw_digest(originals[role]) for role in ORIGINAL_ROLES}
    require(type(expected_request_sha256) is str and measured["request"] == expected_request_sha256,
            "UQ_REQUEST_IDENTITY")
    definitions = "".join(_byte_definition(role, originals[role]) for role in ORIGINAL_ROLES)
    pins = ", ".join(json.dumps(measured[role]) for role in ("source", "law", "evidence"))
    source = f"""import {MODULE}

namespace {_NAMESPACE}
open GeoLean.UQ.GuardedSource
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

{definitions}
def originals : Originals := ⟨sourceBytes, requestBytes, lawBytes, evidenceBytes, {pins}⟩
def wireLimits : GeoLean.Wire.Limits := ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def selected := replay .{_PROFILES[profile]} originals wireLimits {limits.input_integer_bits}
"""
    scope = None
    if refusal:
        source += """
theorem refused : selected.isNone = true := by decide +kernel
#print axioms refused
"""
    else:
        scope, literal = _render_scope(originals, limits)
        source += f"""
def scope : Scope := {literal}
theorem selected_scope : selected.map Certificate.scope = some scope := by decide +kernel
theorem authority : ∃ c, selected = some c ∧ c.scope = scope ∧ c.Claim ∧
    scope.law.family = c.declaredLaw.family ∧ scope.law.premises = c.declaredLaw.premises ∧
    c.declaredLaw.sourceDigest = originals.lawDigest ∧ c.surrogate.Resolved ∧
    scope.surrogateBasis = c.surrogate.basis :=
  selected_scope_authority selected_scope
theorem certified : ∃ c, selected = some c ∧ c.scope = scope ∧ c.Claim := by
  obtain ⟨c, replayed, scopeMatches, claim, _⟩ := authority
  exact ⟨c, replayed, scopeMatches, claim⟩
#print axioms selected_scope
#print axioms authority
#print axioms certified
"""
    source += f"end {_NAMESPACE}\n"
    require(len(source.encode("utf-8")) <= max_source, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured, scope


def _replay(profile, originals, expected_request_sha256, installation, proof_source, budget, *, refusal):
    source, measured, scope = render_source(profile, originals, expected_request_sha256,
                                            budget=budget, refusal=refusal)
    names = ("refused",) if refusal else ("selected_scope", "authority", "certified")
    audits = tuple(f"{_NAMESPACE}.{name}" for name in names)
    evidence = check_owned_source(
        installation, [MODULE], METHOD_AUDITS, audits, source, proof_source, budget,
        helpers=(Path(__file__),), source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    report = {
        "format": "geolean-guarded-uq-original-replay/1",
        "requested_profile": profile,
        "original_sha256": measured,
        "outcome": "refused" if refusal else "conditional-formal-result",
        "theorem": audits[-1],
        "kernel_evidence": evidence,
    }
    if scope is not None:
        report["scope"] = scope
    return report


def replay(profile, originals, expected_request_sha256, installation, proof_source, *, budget=None):
    """Return a checked conditional claim and its exact model scope."""
    return _replay(profile, originals, expected_request_sha256, installation, proof_source,
                   budget or Budget(), refusal=False)


def prove_refusal(profile, originals, expected_request_sha256, installation, proof_source, *, budget=None):
    """Compile the exact negating guard outcome for one assigned adverse input."""
    return _replay(profile, originals, expected_request_sha256, installation, proof_source,
                   budget or Budget(), refusal=True)


def render_partitioned_source(originals, expected_request_sha256, candidate, *, budget, refusal=None):
    """Embed the five original files and the verifier-selected candidate pin."""
    require(type(originals) is dict and set(originals) == set(PARTITIONED_ROLES), "UQ_ORIGINAL_ROLES")
    originals = dict(originals)
    require(type(candidate) is dict and set(candidate) == {"sha256", "bytes"}, "UQ_CANDIDATE_IDENTITY")
    candidate = dict(candidate)
    require(type(candidate["sha256"]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", candidate["sha256"])
            and type(candidate["bytes"]) is int and 0 < candidate["bytes"] < 2**63, "UQ_CANDIDATE_IDENTITY")
    require(refusal is None or (type(refusal) is str and refusal in _PARTITIONED_FAILURES), "UQ_REFUSAL_CODE")
    limits = budget.limits
    max_source = min(_SOURCE_LIMIT, limits.bytes)
    require(all(type(raw) is bytes and raw for raw in originals.values()), "BYTE_INPUT_REQUIRED")
    require(sum(map(len, originals.values())) <= max_source, "KERNEL_SOURCE_BYTE_LIMIT")
    measured = {role: {"sha256": raw_digest(originals[role]), "bytes": len(originals[role])}
                for role in PARTITIONED_ROLES}
    require(type(expected_request_sha256) is str and measured["request"]["sha256"] == expected_request_sha256,
            "UQ_REQUEST_IDENTITY")
    definitions = "".join(_byte_definition(role, originals[role]) for role in PARTITIONED_ROLES)
    fields = ", ".join(f"{role}Bytes" for role in PARTITIONED_ROLES)
    pins = ", ".join(f"⟨{json.dumps(pin['sha256'])}, {pin['bytes']}⟩" for pin in (candidate, *measured.values()))
    source = f"""import {_PARTITIONED_MODULE}

namespace {_PARTITIONED_NAMESPACE}
open GeoLean.UQ.PartitionedDualSource GeoLean.UQ.PartitionedDualGuard
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

{definitions}
def originals : Originals := ⟨{fields}⟩
def pins : Pins := ⟨{pins}⟩
def limits : GeoLean.Wire.Limits := ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def selected := replay originals pins limits {limits.input_integer_bits}
"""
    if refusal is None:
        source += """
theorem accepted : failure? selected = none := by decide +kernel
theorem certified : ∃ checked, selected = .ok checked ∧ Claim checked := selected_claim accepted
#print axioms accepted
#print axioms certified
"""
    else:
        source += f"""
theorem refused : selected = .error .{refusal} :=
  selected_refusal (show failure? selected = some .{refusal} by decide +kernel)
#print axioms refused
"""
    source += f"end {_PARTITIONED_NAMESPACE}\n"
    require(len(source.encode("utf-8")) <= max_source, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured


def _replay_partitioned(originals, expected_request_sha256, candidate, installation, proof_source, budget, refusal):
    originals = dict(originals) if type(originals) is dict else originals
    candidate = dict(candidate) if type(candidate) is dict else candidate
    source, measured = render_partitioned_source(originals, expected_request_sha256, candidate,
                                                 budget=budget, refusal=refusal)
    names = ("accepted", "certified") if refusal is None else ("refused",)
    audits = tuple(f"{_PARTITIONED_NAMESPACE}.{name}" for name in names)
    evidence = check_owned_source(
        installation, [_PARTITIONED_MODULE], _PARTITIONED_AUDITS, audits, source, proof_source, budget,
        helpers=(Path(__file__),), source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    receipt = {
        "format": "geolean-guarded-partitioned-dual-original-replay/1",
        "requested_profile": PARTITIONED_PROFILE,
        "candidate": candidate,
        "originals": measured,
        "outcome": "refused" if refusal is not None else "conditional-formal-result",
        "theorem": audits[-1],
        "kernel_evidence": evidence,
    }
    if refusal is not None:
        receipt["failure"] = refusal
    else:
        request, law, result = (decode(originals[role], budget.limits) for role in ("request", "law", "report"))
        receipt["scope"] = {
            "domain": law["domain"],
            "law_family": law["family"],
            "moment": law["moment"],
            "target": law["target"],
            "maximum_upper": request["maximum_upper"],
            "maximum_gap": request["maximum_gap"],
            "numerical_radius": result["numerical_radius"],
            "result": result["result"],
        }
    return receipt


def replay_partitioned(originals, expected_request_sha256, candidate, installation, proof_source, *, budget=None):
    """Check a partitioned global dual claim for the independently selected originals."""
    return _replay_partitioned(originals, expected_request_sha256, candidate, installation, proof_source,
                               budget or Budget(), None)


def prove_partitioned_refusal(originals, expected_request_sha256, candidate, failure, installation,
                              proof_source, *, budget=None):
    """Check that the selected originals produce the independently expected typed refusal."""
    require(type(failure) is str and failure in _PARTITIONED_FAILURES, "UQ_REFUSAL_CODE")
    return _replay_partitioned(originals, expected_request_sha256, candidate, installation, proof_source,
                               budget or Budget(), failure)
