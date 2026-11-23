"""Render owned proofs over a separately approved original assemblage study."""

from collections.abc import Mapping
import json
from pathlib import Path
import re

from .budget import Budget
from .codec import decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source
from .store import StoredAttachments

MODULE = "GeoLean.Validation.AssemblageSelectedOriginalStudyReport"
SOURCE_LIMIT = 262_144
REPORT_PREFIX = "GEOLEAN_ASSEMBLAGE_RESULT "
_NAMESPACE = "OriginalAssemblageStudyInput"
_FORMAT = "geolean-original-assemblage-study/1"
_REPORT_FORMAT = "geolean-original-assemblage-study-result/1"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_METHOD_NAMESPACE = "GeoLean.Validation.AssemblageObservation"
_METHODS = tuple(f"{_METHOD_NAMESPACE}.{name}" for name in (
    "DyadicBracket.finish",
    "checkOriginalStudy",
    "checkSelectedOriginalStudy",
    "CheckedSelectedOriginalStudy.result_sources",
    "CheckedSelectedOriginalStudy.result_sound",
    "CheckedSelectedOriginalStudy.report_exact_sources",
))
_REFUSALS = {
    "packet_rejected": ".study (.packet .packetRejected)",
    "lineage_acquisition": ".study (.lineage (.acquisitionMismatch _))",
    "ancestry_shared_root": ".study (.ancestry .sharedRoot)",
    "reference_repeated_source": ".study (.referenceOriginals .repeatedSource)",
    "calibration_incompatible": ".study (.calibration (.incompatibleTrials _))",
    "calibration_empty": ".study (.calibration (.emptySupport _))",
    "calibration_stale": ".study (.calibration (.staleSupport _ _))",
}
REFUSAL_KINDS = tuple(_REFUSALS)


def _fields(value, *keys):
    require(type(value) is dict and value.keys() == set(keys), "ASSEMBLAGE_MANIFEST_FIELDS")
    return value


def _array(value):
    require(type(value) is list, "ASSEMBLAGE_MANIFEST_ARRAY")
    return value


def _pin(value):
    fields = _fields(value, "sha256", "bytes")
    digest, size = fields["sha256"], fields["bytes"]
    require(type(digest) is str and _DIGEST.fullmatch(digest) is not None
            and type(size) is int and size > 0, "ASSEMBLAGE_SOURCE_PIN")
    return digest, size


def _pin_literal(digest, size):
    return f"⟨{json.dumps(digest)}, {size}⟩"


def _list(items):
    return "[" + ", ".join(items) + "]"


def render_source(manifest, expected_manifest, attachments, *, budget: Budget, refusal=None):
    """Return fixed Lean proof source and its audit declaration name."""
    limits = budget.limits
    source_limit = min(SOURCE_LIMIT, limits.bytes)
    budget.tick()
    require(type(expected_manifest) is str and _DIGEST.fullmatch(expected_manifest) is not None,
            "ASSEMBLAGE_MANIFEST_PIN")
    require(type(manifest) is bytes, "BYTE_INPUT_REQUIRED")
    require(0 < len(manifest) <= limits.bytes, "BYTE_LIMIT")
    require(2 * len(manifest) < source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    require(raw_digest(manifest) == expected_manifest, "ASSEMBLAGE_MANIFEST_IDENTITY")
    require(isinstance(attachments, (Mapping, StoredAttachments)), "ASSEMBLAGE_ATTACHMENTS")
    require(refusal is None or (type(refusal) is str and refusal in _REFUSALS), "ASSEMBLAGE_REFUSAL")

    selected = _fields(decode(manifest, limits), "format", "packet", "evidence", "observation_register",
                       "chronology", "assay", "acquisitions", "ancestry", "exposure", "references")
    require(selected["format"] == _FORMAT, "ASSEMBLAGE_MANIFEST_FORMAT")
    exposure = _fields(selected["exposure"], "sources", "families")
    references = _fields(selected["references"], "reference", "taphonomy", "classification", "genealogies")
    families = _array(exposure["families"])
    require(all(type(name) is str and 0 < len(name) <= 128 for name in families),
            "ASSEMBLAGE_EXPOSURE_FAMILY")
    lines = []
    source_size = 0
    attachment_size = len(manifest)
    documents = {}

    def emit(line):
        nonlocal source_size
        budget.tick()
        source_size += len(line.encode("utf-8")) + 1
        require(source_size <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
        lines.append(line)

    def emit_document(name, digest, size, raw):
        require(source_size + 2 * len(raw) < source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
        contents = "[" + ",".join(map(str, raw)) + "]"
        emit(f"def {name} : Document := ⟨{contents}, {_pin_literal(digest, size)}⟩")

    def document(value):
        nonlocal attachment_size
        budget.tick()
        digest, size = _pin(value)
        if digest in documents:
            name, measured_size = documents[digest]
            require(size == measured_size, "ASSEMBLAGE_ATTACHMENT_IDENTITY", path=digest)
            return name
        attachment_size += size
        require(attachment_size <= limits.bytes, "BYTE_LIMIT")
        require(source_size + 2 * size < source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
        if isinstance(attachments, StoredAttachments):
            raw = attachments.get_bounded(digest, size)
            require(raw is not None, "ASSEMBLAGE_ATTACHMENT_MISSING", path=digest)
        else:
            require(digest in attachments, "ASSEMBLAGE_ATTACHMENT_MISSING", path=digest)
            raw = attachments[digest]
        require(type(raw) is bytes and len(raw) == size, "ASSEMBLAGE_ATTACHMENT_IDENTITY", path=digest)
        require(raw_digest(raw) == digest, "ASSEMBLAGE_ATTACHMENT_IDENTITY", path=digest)
        name = f"original{len(documents)}"
        emit_document(name, digest, size, raw)
        documents[digest] = name, size
        return name

    def document_list(values):
        return _list(document(value) for value in _array(values))

    def pins(values):
        return _list(_pin_literal(*_pin(value)) for value in _array(values))

    def stream(value):
        fields = _fields(value, "stream", "upstream")
        return f"⟨{document(fields['stream'])}, {document_list(fields['upstream'])}⟩"

    emit(f"import {MODULE}")
    emit(f"namespace {_NAMESPACE}")
    emit("open GeoLean.Validation.AssemblageObservation GeoLean.Validation.SharedBiasOriginals")
    emit("set_option maxRecDepth 40000")
    emit("set_option maxHeartbeats 8000000")
    emit_document("manifest", expected_manifest, len(manifest), manifest)
    packet = document(selected["packet"])
    evidence = document_list(selected["evidence"])
    register = document(selected["observation_register"])
    assay = document(selected["assay"])
    acquisitions = []
    for value in _array(selected["acquisitions"]):
        row = _fields(value, "acquisition", "genealogy")
        acquisitions.append(f"⟨{document(row['acquisition'])}, {document(row['genealogy'])}⟩")
    ancestry = document(selected["ancestry"])
    streams = [stream(references[role]) for role in ("reference", "taphonomy", "classification")]
    genealogies = document_list(references["genealogies"])
    chronology = _pin_literal(*_pin(selected["chronology"]))
    exposed = pins(exposure["sources"])
    family_list = _list(json.dumps(name) for name in families)
    emit(f"""def inputs : OriginalStudyInputs where
  selection := ⟨{_pin_literal(*_pin(selected['packet']))}, {pins(selected['evidence'])}⟩
  packet := {packet}
  evidence := {evidence}
  registerSelection := ⟨{register}.measured, {chronology}, {assay}.measured⟩
  registerOriginal := {register}
  assayOriginal := {assay}
  acquisitions := {_list(acquisitions)}
  exposure := ⟨{exposed}, {family_list}⟩
  ancestryPin := {ancestry}.measured
  ancestryOriginal := {ancestry}
  references := ⟨{', '.join(streams)}, {genealogies}⟩
def limits : GeoLean.Wire.Limits :=
  ⟨{limits.bytes}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def outcome := replaySelectedOriginalStudy inputs {_pin_literal(expected_manifest, len(manifest))} manifest limits""")
    if refusal is None:
        theorem = "accepted"
        emit("""theorem accepted : outcome.toOption.isSome = true := by decide +kernel""")
        emit(f"""#eval match outcome with
  | .ok result => IO.println ({json.dumps(REPORT_PREFIX)} ++ result.toJson.compress)
  | .error _ => (pure () : IO Unit)""")
    else:
        theorem = "refused"
        emit(f"""theorem refused : (match outcome with
  | .error ({_REFUSALS[refusal]}) => true
  | _ => false) = true := by decide +kernel""")
    name = f"{_NAMESPACE}.{theorem}"
    emit(f"end {_NAMESPACE}")
    emit(f"#print axioms {name}")
    return "\n".join(lines) + "\n", name


def _check(manifest, expected_manifest, attachments, installation, proof_source, *, budget, refusal=None):
    source, theorem = render_source(manifest, expected_manifest, attachments, budget=budget, refusal=refusal)
    evidence = check_owned_source(
        installation, (MODULE,), _METHODS, (theorem,), source, proof_source, budget,
        helpers=(Path(__file__),), source_limit=min(SOURCE_LIMIT, budget.limits.bytes),
    )
    return theorem, evidence


def _report_lines(evidence):
    return [line.removeprefix(REPORT_PREFIX).encode("utf-8")
            for line in evidence["input_diagnostics"].splitlines() if line.startswith(REPORT_PREFIX)]


def _single_report(evidence):
    reports = _report_lines(evidence)
    require(len(reports) == 1, "ASSEMBLAGE_REPORT_COUNT")
    return reports[0]


def retained_report_bytes(receipt):
    """Recover the exact emitted report from an accepted replay receipt."""
    raw = _single_report(receipt["kernel_evidence"])
    require(raw_digest(raw) == receipt.get("report_sha256"), "ASSEMBLAGE_REPORT_IDENTITY")
    return raw


def replay(manifest, expected_manifest, attachments, installation, proof_source, *, budget=None):
    """Check a selected original study and retain its exact compiler report."""
    budget = budget or Budget()
    theorem, evidence = _check(
        manifest, expected_manifest, attachments, installation, proof_source, budget=budget)
    raw_report = _single_report(evidence)
    report = decode(raw_report, budget.limits)
    require(type(report) is dict and report.get("format") == _REPORT_FORMAT, "ASSEMBLAGE_REPORT_FORMAT")
    approval = {"sha256": expected_manifest, "bytes": len(manifest)}
    require(report.get("manifest") == approval, "ASSEMBLAGE_REPORT_MANIFEST")
    require(report.get("sources") == decode(manifest, budget.limits), "ASSEMBLAGE_REPORT_SOURCE_ROLES")
    budget.tick()
    return {
        "format": "geolean-original-assemblage-study-proof/1",
        "manifest": approval, "report_sha256": raw_digest(raw_report), "report": report,
        "theorem": theorem, "kernel_evidence": evidence,
    }


def prove_refusal(manifest, expected_manifest, attachments, installation, proof_source, *, refusal, budget=None):
    """Verify an explicitly selected adverse proposition in the owned kernel."""
    require(type(refusal) is str and refusal in _REFUSALS, "ASSEMBLAGE_REFUSAL")
    budget = budget or Budget()
    theorem, evidence = _check(
        manifest, expected_manifest, attachments, installation, proof_source, budget=budget, refusal=refusal)
    require(not _report_lines(evidence), "ASSEMBLAGE_REFUSAL_REPORT")
    budget.tick()
    return {
        "format": "geolean-original-assemblage-study-refusal/1",
        "manifest": {"sha256": expected_manifest, "bytes": len(manifest)},
        "refusal": refusal, "theorem": theorem, "kernel_evidence": evidence,
    }
