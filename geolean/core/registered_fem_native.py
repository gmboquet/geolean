"""Owned proof of the registered FEM forcing and published staged trajectory."""

import json
from pathlib import Path

from . import mixed_square_native, wire_document_native
from .budget import Budget
from .codec import canonical, decode, raw_digest
from .errors import require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.Dynamics.RegisteredFEMPublication"
_NAMESPACE = "RegisteredCouplingInput"
_DOCUMENTS = ("registration", "affineSource", "history", "publication")
_SOURCE_LIMIT = 4_194_304
_RESULT_BITS = 16_384
_SCICERT_DOMAIN = b"scicert-core/0.2\0"
_INPUT_AUDITS = (
    *mixed_square_native._INPUT_AUDITS,
    *(f"{_NAMESPACE}.{name}Valid" for name in _DOCUMENTS),
    f"{_NAMESPACE}.certified",
)


def producer_source_digest(source, limits=None):
    identity = {"format": "scicert-e2e-producer-source/0.1", "source": source}
    return raw_digest(_SCICERT_DOMAIN + canonical(identity, limits))


def _verify_custody(numerical, request, registration, affine, history, limits):
    report, request_doc, source, original = (decode(raw, limits) for raw in (numerical, request, affine, history))
    require(all(type(d) is dict for d in (report, request_doc, source, original)), "REGISTERED_SOURCE_DOCUMENTS")
    adapter, identities = report.get("adapter"), report.get("identities")
    producer = original.get("producer_output")
    require(all(type(d) is dict for d in (adapter, identities, producer)), "REGISTERED_SOURCE_IDENTITIES")
    packet_pin = raw_digest(canonical(report.get("packet"), limits))
    registration_pin = raw_digest(registration)
    require(adapter.get("registration_sha256") == identities.get("source_input_sha256") == registration_pin
            and identities.get("affine_source_sha256") == raw_digest(affine)
            and adapter.get("packet_sha256") == identities.get("packet_sha256") == packet_pin
            and identities.get("adapter_sha256") == raw_digest(canonical(adapter, limits))
            and identities.get("request_sha256") == raw_digest(canonical(request_doc, limits))
            and identities.get("solver_witness_sha256") == raw_digest(canonical(report.get("solver_witness"), limits)),
            "REGISTERED_FEM_RECORD_CUSTODY")
    history_identity = {"format": "scicert-forced-multirate-history-identity/0.1",
                        "history": {key: value for key, value in original.items() if key != "history_digest"}}
    require(producer.get("source_digest") == producer_source_digest(source, limits),
            "REGISTERED_PRODUCER_SOURCE_CUSTODY")
    require(original.get("history_digest") == raw_digest(_SCICERT_DOMAIN + canonical(history_identity, limits)),
            "REGISTERED_TRAJECTORY_CUSTODY")


def render_source(numerical, request, registration, affine, history, publication, *,
                  coordinate_radius, discrete_output, lower, upper, budget):
    """Generate a checked claim from the six original documents and the requested FEM bounds."""
    limits = budget.limits
    source_limit = min(_SOURCE_LIMIT, limits.bytes)
    result_bits = min(_RESULT_BITS, limits.arithmetic_bits)
    report = decode(publication, limits)
    require(type(report) is dict and report.get("status") in ("OPEN", "BOUND_VERIFIED"),
            "REGISTERED_PUBLICATION_STATUS")
    useful = report["status"] == "BOUND_VERIFIED"
    _verify_custody(numerical, request, registration, affine, history, limits)

    parts = [
        f"import {MODULE}\n",
        mixed_square_native.render_source(
            numerical, request, coordinate_radius=coordinate_radius, discrete_output=discrete_output,
            lower=lower, upper=upper, budget=budget,
        ),
        f"namespace {_NAMESPACE}\n",
    ]
    for name, original in zip(_DOCUMENTS, (registration, affine, history, publication), strict=True):
        parts.append(wire_document_native.render_document(
            name, original, limits=limits, source_limit=source_limit,
            piece_length=512, noncomputable=True,
        ))
    model = "MixedSquareInput"
    parts.append(f"""
open GeoLean.Dynamics.RegisteredFEMPublication
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

def registrationDigest := {json.dumps(raw_digest(registration))}
def affineDigest := {json.dumps(raw_digest(affine))}
def checked := replay {model}.bits {result_bits} registrationDigest affineDigest
  {model}.originalReportValue registrationValue affineSourceValue historyValue publicationValue
  {model}.packet {model}.expected

theorem publicationAccepted :
    checked.map (fun r => r.result.useful r.input.history.tolerance) = some {str(useful).lower()} :=
  by decide +kernel

theorem certified : FromOriginal {model}.bits {result_bits} registrationDigest affineDigest
    {model}.originalReportBytes {model}.originalRequestBytes registrationBytes affineSourceBytes
    historyBytes publicationBytes {model}.expected {str(useful).lower()} := by
  obtain ⟨r, accepted, useful⟩ := Option.map_eq_some_iff.mp publicationAccepted
  exact original_publication {model}.originalReportValid {model}.originalRequestValid
    registrationValid affineSourceValid historyValid publicationValid {model}.checked accepted useful
""")
    parts.extend(f"#print axioms {name}Valid\n" for name in _DOCUMENTS)
    parts.append(f"#print axioms certified\nend\nend {_NAMESPACE}\n")
    source = "".join(parts)
    require(len(source.encode("utf-8")) <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source, useful


def replay(numerical, request, registration, affine, history, publication, installation, proof_source, *,
           coordinate_radius, discrete_output, lower, upper, budget=None):
    budget = budget or Budget()
    source, useful = render_source(
        numerical, request, registration, affine, history, publication, coordinate_radius=coordinate_radius,
        discrete_output=discrete_output, lower=lower, upper=upper, budget=budget,
    )
    evidence = check_owned_source(
        installation, [MODULE, wire_document_native.MODULE],
        [MODULE + ".original_publication", mixed_square_native.MODULE + ".original_enclosures",
         *mixed_square_native._METHOD_AUDITS,
         wire_document_native.MODULE + ".Doc.bytes_sound"],
        _INPUT_AUDITS, source, proof_source, budget,
        helpers=(Path(__file__), Path(mixed_square_native.__file__), Path(wire_document_native.__file__)),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    inputs = dict(zip(("numerical", "request", "registration", "affine_source", "history", "publication"),
                      map(raw_digest, (numerical, request, registration, affine, history, publication)), strict=True))
    return {
        "format": "geolean-registered-fem-publication/1",
        "inputs": inputs,
        "theorem": _NAMESPACE + ".certified",
        "useful": useful,
        "coordinate_radius": str(coordinate_radius),
        "exact_discrete_output": str(discrete_output),
        "continuum_qoi": {"lower": str(lower), "upper": str(upper)},
        "kernel_evidence": evidence,
    }
