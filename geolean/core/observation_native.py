"""Owned replay of the controlled study's original dating and fossil records."""

from fractions import Fraction
import json
from pathlib import Path
import re

from . import wire_document_native
from .budget import Budget
from .codec import decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Statistics.E2EObservationReplay"
FITTED_MODULE = "GeoLean.Statistics.E2EFossilPosterior"
_NAMESPACE = "ControlledObservationInput"
_SOURCE_LIMIT = 262_144
_REFUSALS = {
    "world_epoch": "EpochFrame.replay contextValue roster = none",
    "specimen_bytes": "checkSources pins protocolValue contextValue chronology fossils = none",
    "narrowed_count_bound": "¬ (∀ i : Fin requested.countBands.length, (requested.countBands.get i).Covers terms)",
    "unregistered_uncertainty": "checkUncertainty protocolValue = none",
}


def publication_literal(publication, limits):
    """Render the exact published summary, temporal identities and count bounds."""
    expected = decode(publication, limits)
    require(type(expected) is dict and set(expected) == {"dates", "temporal_targets", "count_bands"},
            "OBSERVATION_PUBLICATION")

    def entries(key, fields):
        rows = expected[key]
        require(type(rows) is list and 0 < len(rows) <= 1024, "OBSERVATION_PUBLICATION", key)
        require(all(type(row) is dict and set(row) == set(fields) for row in rows),
                "OBSERVATION_PUBLICATION", key)
        return rows

    def quote(value):
        require(type(value) is str and 0 < len(value) <= 128, "OBSERVATION_PUBLICATION_TEXT")
        return json.dumps(value)

    def rational(value):
        require(type(value) is str and len(value) <= 154 and re.fullmatch(r"-?[0-9]+/[1-9][0-9]*", value),
                "OBSERVATION_PUBLICATION_RATIONAL")
        amount = Fraction(value)
        require(value == f"{amount.numerator}/{amount.denominator}", "OBSERVATION_PUBLICATION_RATIONAL")
        width = max(amount.numerator.bit_length(), amount.denominator.bit_length())
        require(width <= min(256, limits.input_integer_bits), "OBSERVATION_PUBLICATION_RATIONAL")
        return f"(({amount.numerator} : ℚ) / {amount.denominator})"

    date_fields = ("group", "size", "mass", "mean_bp", "mean_ce", "variance")
    dates = []
    for row in entries("dates", date_fields):
        size = row["size"]
        require(type(size) is int and 0 < size <= 10_000_001, "OBSERVATION_DATE_SIZE")
        fields = [quote(row["group"]), str(size), *(rational(row[key]) for key in date_fields[2:])]
        dates.append("⟨" + ", ".join(fields) + "⟩")
    temporal = [
        f"({quote(row['date'])}, {quote(row['identity'])})"
        for row in entries("temporal_targets", ("date", "identity"))
    ]
    bands = [
        f"⟨{quote(row['observation'])}, {quote(row['history'])}, {rational(row['lower'])}, {rational(row['upper'])}⟩"
        for row in entries("count_bands", ("observation", "history", "lower", "upper"))
    ]
    return f"⟨[{', '.join(dates)}], [{', '.join(temporal)}], [{', '.join(bands)}]⟩"


def render_source(protocol, context, chronology, fossils, publication, *, budget, refusal=None, fitted=False):
    """Check the supplied table against reconstructed source quantities in Lean."""
    limits = budget.limits
    source_limit = min(_SOURCE_LIMIT, limits.bytes)
    requested = publication_literal(publication, limits)

    def csv_literal(raw):
        require(type(raw) is bytes and 0 < len(raw) <= min(16_384, limits.bytes),
                "OBSERVATION_CSV_BYTES")
        require(all(32 <= byte <= 126 or byte == 10 for byte in raw), "OBSERVATION_CSV_ASCII")
        return json.dumps(raw.decode("ascii"))

    csv_inputs = (csv_literal(chronology), csv_literal(fossils))
    pins = ", ".join(json.dumps(raw_digest(value)) for value in (protocol, chronology, fossils))
    require(refusal is None or (type(refusal) is str and refusal in _REFUSALS), "OBSERVATION_PROFILE")
    require(not fitted or refusal is None, "OBSERVATION_PROFILE")
    parts = [
        f"import {MODULE}\nimport {wire_document_native.MODULE}\n",
        f"import {FITTED_MODULE}\n" if fitted else "",
        f"namespace {_NAMESPACE}\n",
        wire_document_native.render_document("protocol", protocol, limits=limits, source_limit=source_limit),
        wire_document_native.render_document("context", context, limits=limits, source_limit=source_limit),
        f"""
open GeoLean.Wire GeoLean.Statistics.E2EObservationReplay
open GeoLean.Statistics.E2EChronologyObservations GeoLean.Statistics.E2EFossilCounts
set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

def chronology : List UInt8 := Canonical.toBytes {csv_inputs[0]}.toList
def fossils : List UInt8 := Canonical.toBytes {csv_inputs[1]}.toList
def pins : SourcePins := ⟨{pins}⟩
def requested : Publication := {requested}

def decodedDates := GeoLean.Statistics.E2EChronologyObservations.reconstruct protocolValue chronology
def decodedFossils := readOriginalRoster fossils
def decodedTerms := reconstructValues protocolValue fossils
theorem datesPresent : decodedDates.isSome := by decide +kernel
theorem fossilsPresent : decodedFossils.isSome := by decide +kernel
theorem termsPresent : decodedTerms.isSome := by decide +kernel
def roster := decodedDates.get datesPresent
def observations := decodedFossils.get fossilsPresent
def terms := decodedTerms.get termsPresent
""",
    ]
    if refusal is not None:
        parts.append(f"\ntheorem refused : {_REFUSALS[refusal]} := by decide +kernel\n")
    else:
        parts.append("""
theorem checked : Checks pins protocolValue contextValue chronology fossils roster observations terms requested where
  sources := by decide +kernel
  uncertainty := by decide +kernel
  dateRoster := Option.eq_some_of_isSome datesPresent
  fossilRoster := Option.eq_some_of_isSome fossilsPresent
  joined := by decide +kernel
  temporalFrame := by decide +kernel
  dateSummaries := by decide +kernel
  countTerms := Option.eq_some_of_isSome termsPresent
  completeBands := by decide +kernel
  validTerms := by decide +kernel
  covers := by decide +kernel

theorem certified : FromOriginal pins protocolBytes contextBytes chronology fossils requested :=
  original_observations protocolValid contextValid checked

theorem fossilSourceCertified : FossilCountCorrespondence protocolBytes chronology fossils requested :=
  certified.fossil_count_correspondence

#print axioms fossilSourceCertified
""")
    theorem = "certified" if refusal is None else "refused"
    if fitted:
        parts.append("""
open GeoLean.Statistics.E2EFossilPosterior
open GeoLean.UQ.CalibratedPosteriorBounds (MassBound)

theorem fitChecks : FitChecks requested terms where
  complete := by decide +kernel
  partition := by decide +kernel

theorem fittedCertified : FromOriginal pins protocolBytes contextBytes chronology fossils requested ∧
    Grammar.ByteDocument protocolBytes protocolValue ∧ reconstructValues protocolValue fossils = some terms ∧
    ∀ history, MassBound (fittedHistoryBand requested terms history) (originalCountProduct terms history) :=
  original_fitted_counts protocolValid contextValid checked fitChecks
""")
        theorem = "fittedCertified"
    parts.append(f"""
#print axioms protocolValid
#print axioms contextValid
#print axioms {theorem}
end {_NAMESPACE}
""")
    source = "".join(parts)
    require(len(source.encode("utf-8")) <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source


def _replay(protocol, context, chronology, fossils, publication, installation, proof_source, *, budget, refusal, fitted=False):
    source = render_source(protocol, context, chronology, fossils, publication,
                           budget=budget, refusal=refusal, fitted=fitted)
    final = "certified" if refusal is None else "refused"
    modules = [MODULE, wire_document_native.MODULE]
    method_audits = [MODULE + ".original_observations", wire_document_native.MODULE + ".Doc.bytes_sound"]
    input_audits = ["protocolValid", "contextValid"]
    if refusal is None:
        method_audits.append(MODULE + ".FromOriginal.fossil_count_correspondence")
        input_audits.append("fossilSourceCertified")
    if fitted:
        final = "fittedCertified"
        modules.append(FITTED_MODULE)
        method_audits.append(FITTED_MODULE + ".original_fitted_counts")
    audits = [f"{_NAMESPACE}.{name}" for name in (*input_audits, final)]
    return check_owned_source(
        installation, modules, method_audits, audits, source, proof_source, budget,
        helpers=(Path(__file__), Path(wire_document_native.__file__)),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )


def replay(protocol, context, chronology, fossils, publication, installation, proof_source, *, budget=None, fitted=False):
    """Check the observation publication and optionally its exact fitted count products."""
    budget = budget or Budget()
    evidence = _replay(protocol, context, chronology, fossils, publication, installation, proof_source,
                       budget=budget, refusal=None, fitted=fitted)
    return {
        "format": "geolean-controlled-fitted-count-replay/1" if fitted else "geolean-controlled-observation-replay/1",
        "protocol_sha256": raw_digest(protocol),
        "context_sha256": raw_digest(context),
        "chronology_sha256": raw_digest(chronology),
        "fossil_counts_sha256": raw_digest(fossils),
        "publication_sha256": raw_digest(publication),
        "publication": decode(publication, budget.limits),
        "theorem": _NAMESPACE + (".fittedCertified" if fitted else ".certified"),
        "kernel_evidence": evidence,
    }


def prove_refusal(protocol, context, chronology, fossils, publication, installation, proof_source, *,
                  refusal, budget=None):
    """Prove the fixed adverse proposition with an independent successful kernel replay."""
    require(type(refusal) is str and refusal in _REFUSALS, "OBSERVATION_PROFILE")
    evidence = _replay(protocol, context, chronology, fossils, publication, installation, proof_source,
                       budget=budget or Budget(), refusal=refusal)
    return {"theorem": f"{_NAMESPACE}.refused", "proposition": _REFUSALS[refusal], "kernel_evidence": evidence}
