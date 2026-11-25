"""Check the selected Water–Carbon support statement with the owned Lean decoder."""

from dataclasses import dataclass
import json
from pathlib import Path

from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .water_carbon_shared_support import SharedSupport, select_shared_support
from .water_carbon_signed_inputs import _CANDIDATE, _fields, _pin


MODULE = "GeoLean.Coupling.WaterCarbonSupportStatement"
FORMAT = "geolean-water-carbon-shared-support-statement/1"
ROLE = "shared_support"
DECLARATION = "WaterCarbonSupportInput.checkedSharedSupport"
_CONTEXT = ("publication_sha256", "proof_request_sha256", "link_graph_sha256", "published_approval_sha256")
_ROLES = ("transferRequest", "donorField", "donorMesh", "receiverMesh", "overlapAreas",
          "commonClock", "receiverDeclaration")
_CODE = "WATER_CARBON_SIGNED_SUPPORT_STATEMENT"
_LIMIT = 4096
_ACCEPTED = "GEOLEAN_WATER_CARBON_SUPPORT=MATCHED"
_REFUSED = "GEOLEAN_WATER_CARBON_SUPPORT=REFUSED"
_METHODS = tuple(f"{MODULE}.{name}" for name in ("matches_exact", "matches_sound", "decideCorrespondence"))


@dataclass(frozen=True)
class SelectedSupportStatement:
    context: dict
    original: bytes
    support: SharedSupport


def publication_context(inputs):
    """Return the publication bindings carried by a host-selected statement."""
    roots = inputs.request["inputs"]
    return {
        "publication_sha256": roots["publication"], "proof_request_sha256": roots["proof_request"],
        "link_graph_sha256": roots["link_graph"], "published_approval_sha256": inputs.publication["approval_sha256"],
        "candidate": inputs.request["candidate"].copy(),
    }


def statement_context(inputs):
    return {"format": FORMAT, "role": ROLE, "declaration": DECLARATION, **publication_context(inputs)}


def render_publication_context(context, code):
    def quote(pin):
        return json.dumps(_pin(pin, code))

    pins = ", ".join(quote(context[name]) for name in _CONTEXT)
    candidate = ", ".join(quote(context["candidate"][name]) for name in _CANDIDATE)
    return f"⟨{pins}, ({candidate})⟩"


def select_support_statement(inputs, *, budget):
    require(inputs.request["claims"][ROLE]["declaration"] == DECLARATION, _CODE)
    raw = inputs.read_statement(ROLE)
    require(0 < len(raw) <= min(_LIMIT, budget.limits.bytes), _CODE)
    budget.tick(len(raw))
    context = statement_context(inputs)
    statement = _fields(decode(raw, budget.limits), (*context, "support"), _CODE)
    require(all(statement[name] == value for name, value in context.items()), _CODE)
    require(raw == canonical(statement, budget.limits), _CODE)
    return SelectedSupportStatement(context, raw, select_shared_support(inputs, budget=budget))


def render_support_fields(indices, code):
    fields = []
    for role in _ROLES:
        index = indices[role]
        size = index["bytes"]
        require(type(size) is int and 0 < size <= 4 * 1024 * 1024, code)
        fields.append(f'  {role} := ⟨{json.dumps(_pin(index["digest"], code))}, {size}⟩')
    return "\n".join(fields)


def _render(selected, budget):
    context = render_publication_context(selected.context, _CODE)
    fields = render_support_fields(selected.support.indices, _CODE)
    limits = budget.limits
    return f"""import {MODULE}

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace WaterCarbonSupportInput
open GeoLean.Coupling.WaterCarbonSupportStatement
open GeoLean.Coupling.WaterCarbonPrefix (Support)
open GeoLean.Wire (Limits)
open GeoLean.Wire.Fields (decodeBytes)

def wireLimits : Limits := ⟨{min(limits.bytes, _LIMIT)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def context : Context := {context}
def selected : Support where
{fields}

def statementBytes := (include_str "claim-shared_support").toUTF8.data.toList
def admission : {{ accepted : Bool // matchesBytes wireLimits context selected statementBytes = accepted }} := by
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩

theorem checkedSharedSupport :
    if admission.val then Corresponds wireLimits context selected statementBytes
    else decodeBytes (decodeStatement context) statementBytes wireLimits ≠ some selected :=
  decideCorrespondence admission
#print axioms checkedSharedSupport
#eval IO.println (if admission.val then "{_ACCEPTED}" else "{_REFUSED}")
end WaterCarbonSupportInput
"""


def replay(selected, installation, stage, *, budget):
    """Compile and audit the selected original under the pinned installation."""
    stage = Path(stage)
    with (stage / f"claim-{ROLE}").open("xb") as original:
        original.write(selected.original)
    receipt = check_owned_source(
        installation, (MODULE,), _METHODS, (DECLARATION,), _render(selected, budget),
        stage / "Proof.lean", budget, helpers=(
            Path(__file__), Path(__file__).with_name("water_carbon_shared_support.py"),
            Path(__file__).with_name("spacetime_overlay.py"),
            Path(__file__).with_name("water_carbon_signed_inputs.py"),
        ),
    )
    messages = [line for line in receipt["input_diagnostics"].splitlines() if line in (_ACCEPTED, _REFUSED)]
    require(messages == [_ACCEPTED], _CODE)
    with (stage / "support-geometry.json").open("xb") as geometry:
        geometry.write(selected.support.geometry)
    return {**receipt, "claim_sha256": raw_digest(selected.original), "claim_declaration": DECLARATION,
            "scope": ROLE, "support_indices": selected.support.indices, "clock": selected.support.clock}
