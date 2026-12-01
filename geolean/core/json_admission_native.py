"""Compose an exact JSON parse proof from a checked lexical witness."""

import re

from .errors import require
from .wire_document_native import MODULE, render_document


MODULES = (MODULE, "GeoLean.Wire.DocumentLimits", "GeoLean.Wire.GrammarCompleteness")
_LEAN_NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9_]*(?:\.[a-zA-Z][a-zA-Z0-9_]*)*")


def render_admission(name, raw, *, original_bytes, lean_limits, limits=None, source_limit=262_144):
    """Emit a witness and prove the ordinary parser admits the selected original.

    Import MODULES above the generated declarations. The selected byte and
    limit names refer to existing Lean definitions. The kernel checks exact
    original-byte equality and the selected resource limits independently.
    """
    for binding in (original_bytes, lean_limits):
        require(type(binding) is str and _LEAN_NAME.fullmatch(binding) is not None, "WIRE_GRAMMAR_BINDING")

    document = render_document(name, raw, limits=limits, source_limit=source_limit)
    source = document + f"""
section
open GeoLean.Wire GeoLean.Wire.Grammar
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem {name}OriginalBytes : {original_bytes} = {name}Bytes := by
  decide +kernel

theorem {name}OriginalLimits : checkDocumentLimits {lean_limits} {name}Bytes {name}Value = true := by
  decide +kernel

theorem {name}Parse : parseBytes {original_bytes} {lean_limits} = .ok {name}Value := by
  rw [{name}OriginalBytes]
  exact decoder_complete _ _ _ {name}Valid (checkDocumentLimits_sound {name}OriginalLimits)

#print axioms {name}OriginalBytes
#print axioms {name}OriginalLimits
#print axioms {name}Parse
end
"""
    require(len(source.encode("ascii")) <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    return source
