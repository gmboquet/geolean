"""Owned source for the selected two-cell FEM continuum enclosure."""

from fractions import Fraction
from pathlib import Path

from . import wire_document_native
from .budget import Budget
from .codec import raw_digest
from .errors import require
from .owned_kernel import check_owned_source

MODULE = "GeoLean.FEM.MixedSquareReplay"
_NAMESPACE = "MixedSquareInput"
_INPUT_AUDITS = tuple(f"{_NAMESPACE}.{name}" for name in
                      ("originalReportValid", "originalRequestValid", "resolved", "certified"))
_METHOD_AUDITS = (MODULE + ".resolved_original_enclosures", MODULE + ".ResolvedFromOriginal.source_enclosures")
_SOURCE_LIMIT = 262_144


def render_source(report, request, *, coordinate_radius, discrete_output, lower, upper, budget):
    """Bind the original report and request to exact caller-selected bounds."""
    limits = budget.limits
    bits = min(4096, limits.input_integer_bits)
    source_limit = min(_SOURCE_LIMIT, limits.bytes)

    def rational(value):
        require(type(value) is Fraction, "EXACT_FEM_CLAIM_REQUIRED")
        require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= bits,
                "FEM_CLAIM_RATIONAL_LIMIT")
        return f"(({value.numerator} : ℚ) / {value.denominator})"

    bounds = ", ".join(map(rational, (coordinate_radius, discrete_output, lower, upper)))
    parts = [
        f"import {MODULE}\nimport {wire_document_native.MODULE}\n",
        f"namespace {_NAMESPACE}\n",
        wire_document_native.render_document("originalReport", report, limits=limits, source_limit=source_limit),
        wire_document_native.render_document("originalRequest", request, limits=limits, source_limit=source_limit),
        f"""
open GeoLean.Wire.Fields
open GeoLean.FEM.AnisotropicSource GeoLean.FEM.E2ETwoCellReplay GeoLean.FEM.MixedSquareReplay
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def bits : Nat := {bits}
def reportFields : List (String × GeoLean.Wire.Value) :=
  match originalReportValue with
  | .object fields => fields
  | _ => []
theorem reportShape : originalReportValue = .object reportFields := rfl
def decodedPacket := (field? reportFields "packet").bind (Wire.decodePacket bits)
theorem hasPacket : decodedPacket.isSome := by decide +kernel
def packet : Packet := decodedPacket.get hasPacket
def decodedRequest := Wire.decodeRequest bits originalRequestValue
theorem hasRequest : decodedRequest.isSome := by decide +kernel
def requested : Request := decodedRequest.get hasRequest
theorem hasRow : (deriveRow packet).isSome := by decide +kernel
def row : ReducedRow := (deriveRow packet).get hasRow
def expected : Claim := ⟨requested, row, {bounds}⟩

theorem header :
    (field? reportFields "format").bind (literal? "scicert-e2e-two-cell-numerics-result/0.1") = some () :=
  by decide +kernel
theorem embeddedRequest :
    (field? reportFields "request").bind (Wire.decodeRequest bits) = some requested := by
  first
  | decide +kernel
  | have rejected : (field? reportFields "request").bind (Wire.decodeRequest bits) ≠ some requested :=
      by decide +kernel
    fail "decodeRequest: kernel confirmed request substitution"
theorem acceptedAdapter :
    (field? reportFields "adapter").bind (checkAdapter bits packet) = some () :=
  by decide +kernel
theorem solverWitness :
    (field? reportFields "solver_witness").bind (GeoLean.General.SolverSource.decodePacket bits) =
      some row.solver :=
  by decide +kernel

theorem checked : Checks bits originalReportValue originalRequestValue packet expected where
  decodedReport := by
    rw [reportShape]
    exact decodeNumerics_of_fields header (Option.eq_some_of_isSome hasPacket) embeddedRequest
      acceptedAdapter solverWitness
  decodedRequest := Option.eq_some_of_isSome hasRequest
  sameModel := by decide +kernel
  sameOutput := by decide +kernel
  requestedRadius := by decide +kernel
  assembled := Option.eq_some_of_isSome hasRow
  published := by
    first
    | decide +kernel
    | have rejected : checkPublished bits packet expected.row expected.coordinateRadius originalReportValue = none :=
        by decide +kernel
      fail "checkPublished: kernel confirmed published-bound substitution"
  positiveDiagonal := by decide +kernel
  solverValid := by decide +kernel
  discreteOutput := by decide +kernel
  discreteEnclosed := by decide +kernel
  finite := by decide +kernel
  physical := by decide +kernel
  gradient := by decide +kernel
  sameMoment := by decide +kernel
  output := by decide +kernel

theorem resolved : ResolvedFromOriginal bits originalReportBytes originalRequestBytes expected :=
  resolved_original_enclosures originalReportValid originalRequestValid checked

theorem certified : FromOriginal bits originalReportBytes originalRequestBytes expected :=
  resolved.source_enclosures

#print axioms originalReportValid
#print axioms originalRequestValid
#print axioms resolved
#print axioms certified
end {_NAMESPACE}
""",
    ]
    source = "".join(parts)
    require(len(source.encode("utf-8")) <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    budget.tick()
    return source


def replay(report, request, installation, proof_source, *, coordinate_radius, discrete_output, lower, upper,
           budget=None):
    budget = budget or Budget()
    source = render_source(report, request, coordinate_radius=coordinate_radius, discrete_output=discrete_output,
                           lower=lower, upper=upper, budget=budget)
    evidence = check_owned_source(
        installation, [MODULE, wire_document_native.MODULE],
        [*_METHOD_AUDITS, wire_document_native.MODULE + ".Doc.bytes_sound"],
        _INPUT_AUDITS, source, proof_source, budget,
        helpers=(Path(__file__), Path(wire_document_native.__file__)),
        source_limit=min(_SOURCE_LIMIT, budget.limits.bytes),
    )
    return {
        "format": "geolean-mixed-square-fem-replay/1",
        "report_sha256": raw_digest(report),
        "request_sha256": raw_digest(request),
        "coordinate_radius": str(coordinate_radius),
        "exact_discrete_output": str(discrete_output),
        "continuum_qoi": {"lower": str(lower), "upper": str(upper)},
        "theorem": _NAMESPACE + ".certified",
        "kernel_evidence": evidence,
    }
