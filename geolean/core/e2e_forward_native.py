"""Owned replay of the registered forward publication and its six originals."""

from fractions import Fraction
import json
from pathlib import Path
import re

from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Dynamics.E2EForwardPublication"
DOCUMENTS = ("source", "execution", "numerical", "request", "registration", "publication")
CUSTODY = ("diffusionModel", "reservoirModel", "registration", "packet", "samplingModel")
BOUNDS = ("coordinateRadius", "discreteOutput", "lower", "upper")
THEOREM = "RegisteredForwardInput.certified"
REFUSAL = "RegisteredForwardInput.refused"
_METHODS = tuple(f"{MODULE}.{name}" for name in
                 ("replayBytes_sound", "forcedTerminal_eq_integral", "Consequences.realized"))
_SOURCE_LIMIT = 2 * 1024 * 1024
_RATIONAL = re.compile(r"-?[0-9]+/[1-9][0-9]*")
_DOMAIN = b"scicert-core/0.2\0"


def _identity(protocol, limits):
    return raw_digest(_DOMAIN + canonical({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1",
        "protocol": {key: value for key, value in protocol.items() if key != "identity"},
    }, limits))


def _measure_custody(documents, limits):
    source, execution, numerical, publication = (
        decode(documents[role], limits) for role in ("source", "execution", "numerical", "publication")
    )
    try:
        for protocol in (source, execution):
            require(protocol["identity"] == {
                "algorithm": "scicert-canonical-json-sha256-domain", "digest": _identity(protocol, limits),
            }, "FORWARD_PROTOCOL_CUSTODY")
        model = source["model"]
        forcing = publication["reservoirs"]["registered_reservoir_forcing"]
        sampling = {
            "reservoirs": model["reservoirs"],
            "registered_forcing": {k: v for k, v in forcing.items() if k != "sampling_model_sha256"},
        }
        return {
            "diffusionModel": raw_digest(canonical(model["diffusion"], limits)),
            "reservoirModel": raw_digest(canonical(model["reservoirs"], limits)),
            "registration": raw_digest(documents["registration"]),
            "packet": raw_digest(canonical(numerical["packet"], limits)),
            "samplingModel": raw_digest(canonical(sampling, limits)),
        }
    except (AttributeError, KeyError, TypeError) as error:
        raise VerificationError("FORWARD_CUSTODY_DOCUMENTS", "Invalid original model or report") from error


def _rational(text, bits):
    require(type(text) is str and len(text) <= 2 * bits + 3 and _RATIONAL.fullmatch(text),
            "FORWARD_FEM_BOUND")
    value = Fraction(text)
    require(text == f"{value.numerator}/{value.denominator}"
            and max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits,
            "FORWARD_FEM_BOUND")
    return f"(({value.numerator} : ℚ) / {value.denominator})"


def _byte_declaration(role, raw):
    require(raw.isascii() and all(32 <= byte < 127 or byte in (9, 10, 13) for byte in raw),
            "FORWARD_DOCUMENT_ASCII", role)
    text = raw.decode("ascii")
    literals = (json.dumps(text[i:i + 4096]) for i in range(0, len(text), 4096))
    values = ",\n  ".join(f"{literal}.toUTF8.data.toList" for literal in literals)
    return f"def {role}Bytes : List UInt8 := List.flatten [\n  {values}]\n"


def input_declarations(documents, custody, bounds, *, budget):
    """Measure the selected originals and render the shared input declarations."""
    limits = budget.limits
    maximum = min(_SOURCE_LIMIT, limits.bytes)
    require(type(documents) is dict and documents.keys() == set(DOCUMENTS)
            and all(type(raw) is bytes and raw for raw in documents.values()), "FORWARD_DOCUMENT_ROLES")
    require(sum(map(len, documents.values())) <= maximum, "KERNEL_SOURCE_BYTE_LIMIT")
    require(type(bounds) is dict and bounds.keys() == set(BOUNDS), "FORWARD_FEM_BOUNDS")
    require(type(custody) is dict and custody == _measure_custody(documents, limits), "FORWARD_SOURCE_CUSTODY")
    bits = min(8192, limits.arithmetic_bits)
    fem = ", ".join(_rational(bounds[role], min(bits, limits.input_integer_bits)) for role in BOUNDS)
    pins = ", ".join(json.dumps(custody[role]) for role in CUSTODY)
    original = ", ".join(f"{role}Bytes" for role in DOCUMENTS)
    declarations = "".join(_byte_declaration(role, documents[role]) for role in DOCUMENTS)
    source = f"""namespace RegisteredForwardInput
open GeoLean.Wire GeoLean.Dynamics.E2EForwardPublication
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

{declarations}
def wireLimits : Limits := ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def pins : Custody := ⟨{pins}⟩
def original : OriginalDocuments := ⟨{original}⟩
def bounds : GeoLean.FEM.MixedSquareReplay.RequestedBounds := ⟨{fem}⟩
end RegisteredForwardInput
"""
    require(len(source.encode("utf-8")) <= maximum, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source


def render_source(documents, custody, bounds, *, budget, refusal=False):
    """Measure the selected originals and render the fixed kernel proposition."""
    require(type(refusal) is bool, "FORWARD_REPLAY_PROFILE")
    declarations = input_declarations(documents, custody, bounds, budget=budget)
    bits = min(8192, budget.limits.arithmetic_bits)
    source = f"""import {MODULE}

{declarations}
namespace RegisteredForwardInput
open GeoLean.Wire GeoLean.Dynamics.E2EForwardPublication
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

def result := replayBytes wireLimits {bits} pins original bounds
"""
    if refusal:
        source += """
theorem refused : result.isNone = true := by decide +kernel
#print axioms refused
"""
    else:
        source += f"""
theorem accepted : result.isSome = true := by
  try decide +kernel
  all_goals
    have rejected : result.isNone = true := by decide +kernel
    fail "FORWARD_REPLAY: kernel confirmed refusal"

theorem certified : ∃ replayed, result = some replayed ∧ FromOriginal wireLimits {bits} pins original replayed := by
  let replayed := result.get accepted
  have matched : result = some replayed := Option.eq_some_of_isSome accepted
  exact ⟨replayed, matched, replayBytes_sound matched⟩

#print axioms accepted
#print axioms certified
"""
    source += "end RegisteredForwardInput\n"
    require(len(source.encode("utf-8")) <= min(_SOURCE_LIMIT, budget.limits.bytes), "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source


def replay(documents, custody, bounds, installation, proof_source, *, budget=None, refusal=False):
    """Compile and retain the audited forward proof or typed refusal."""
    budget = budget or Budget()
    selected = dict(documents) if type(documents) is dict else documents
    custody = dict(custody) if type(custody) is dict else custody
    bounds = dict(bounds) if type(bounds) is dict else bounds
    source = render_source(selected, custody, bounds, budget=budget, refusal=refusal)
    audits = (REFUSAL,) if refusal else ("RegisteredForwardInput.accepted", THEOREM)
    evidence = check_owned_source(
        installation, (MODULE,), _METHODS, audits, source, proof_source, budget, helpers=(Path(__file__),),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    return {
        "format": "geolean-registered-forward-original-replay/1",
        "scope": "Registered two-cell FEM, diffusion mean and both histories at the shared continuum output",
        "input_sha256": {role: raw_digest(selected[role]) for role in DOCUMENTS},
        "custody": custody,
        "requested_fem_bounds": bounds,
        "theorem": REFUSAL if refusal else THEOREM,
        "kernel_evidence": evidence,
    }
