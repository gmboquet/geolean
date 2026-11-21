"""Replay one requested UQ theorem profile using its original documents."""

import json
from pathlib import Path

from .budget import Budget
from .codec import decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.UQ.GuardedSource"
ORIGINAL_ROLES = ("source", "request", "law", "evidence")
METHOD_AUDITS = tuple(f"{MODULE}.{name}" for name in (
    "Certificate.scope_sound", "Certificate.sound", "selected_sound",
))
_NAMESPACE = "GuardedUQInput"
_PROFILES = {
    "forward/v2": "forwardEnclosure",
    "continuous-posterior/v2": "conditionalPosterior",
    "robust-global-dual/v2": "globalMomentBound",
}
_SOURCE_LIMIT = 262_144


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
theorem certified : ∃ c, selected = some c ∧ c.scope = scope ∧ c.Claim :=
  selected_sound selected_scope
#print axioms selected_scope
#print axioms certified
"""
    source += f"end {_NAMESPACE}\n"
    require(len(source.encode("utf-8")) <= max_source, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, measured, scope


def _replay(profile, originals, expected_request_sha256, installation, proof_source, budget, *, refusal):
    source, measured, scope = render_source(profile, originals, expected_request_sha256,
                                            budget=budget, refusal=refusal)
    names = ("refused",) if refusal else ("selected_scope", "certified")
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
