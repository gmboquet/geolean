import GeoLean.Wire.Scientific.Claims.CoreAtoms
import GeoLean.Semantics

namespace GeoLean.Scientific.Claims
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates
open GeoLean.MatrixBounds
open MeasureTheory

/- An arbitrary physical world indexed by COMPLETE nominal references. A
   description/identifier is not a coercion between targets or evidence of truth. -/
abbrev World := Graph.Ref → GeoLean.Bernoulli.Parameter → ℝ

noncomputable def coreMeaning {entries Γ raw} (unique : Graph.UniqueEntries entries)
    (world : World) (ρ : Env realModel Γ) : CoreAtom entries Γ raw → Prop
  | .matrixStable _ matrix bound =>
    0 < quantityDenote ρ bound ∧ ∀ x,
      (quantityDenote ρ bound : ℝ)^2 * squareNorm x ≤ squareNorm (applyMatrix (realMatrix matrix) x)
  | .vectorError _ model candidate rhs error =>
    (∃! u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs) ∧
    ∀ u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs →
      Real.sqrt (squareNorm (fun i => u i - realCandidate unique candidate i)) ≤ quantityDenote ρ error
  | .qoiError _ model candidate rhs coordinate error =>
    (∃! u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs) ∧
    ∀ u,applyMatrix (realMatrix model.matrix) u = realCandidate unique rhs →
      |u (coordinateDenote ρ coordinate) - realCandidate unique candidate (coordinateDenote ρ coordinate)| ≤ quantityDenote ρ error
  | .pointwise _ m candidate error =>
    (∀ bit : Bool,∀ u,applyMatrix (realMatrix m.model.matrix) u =
      (fun i => (if bit then (1 : ℝ) else 0) * realRhs unique m.model i) →
      u (modelCoordinate m.model) = GeoLean.Bernoulli.output (modelCoefficient unique m.model m.stable) bit) ∧
    (((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ 0 ∧
      0 ≤ ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
    (((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤ modelCoefficient unique m.model m.stable ∧
      modelCoefficient unique m.model m.stable ≤ ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)) ∧
    ∀ bit,GeoLean.Procedure.bitLower ((m.model.object.payload.value.outputRange.lower.value : Rat) : ℝ)
      (realCandidate unique candidate (modelCoordinate m.model)) (quantityDenote ρ error) bit ≤
        GeoLean.Bernoulli.output (modelCoefficient unique m.model m.stable) bit ∧
      GeoLean.Bernoulli.output (modelCoefficient unique m.model m.stable) bit ≤
        GeoLean.Procedure.bitUpper ((m.model.object.payload.value.outputRange.upper.value : Rat) : ℝ)
          (realCandidate unique candidate (modelCoordinate m.model)) (quantityDenote ρ error) bit
  | .expLower argument lower => (quantityDenote ρ lower : ℝ) ≤ Real.exp (quantityDenote ρ argument)
  | .meanCoverage _ p => MeanCoverage unique p.procedure p.stable
  | .physicalCoverage _ p targetRef _ _ discrepancy =>
    GeoLean.Semantics.physicalCoverage p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (world targetRef.raw) (quantityDenote ρ discrepancy) (procedureFailure p.procedure)
  | .discrepancy _ m targetRef _ _ discrepancy =>
    GeoLean.Semantics.discrepancy (modelCoefficient unique m.model m.stable) (world targetRef.raw) (quantityDenote ρ discrepancy)
  | .parameterNonempty _ _ => ∃ θ : ℝ,0 ≤ θ ∧ θ ≤ 1
  | .parameterInClass _ _ parameter => (0 : ℝ) ≤ quantityDenote ρ parameter ∧ quantityDenote ρ parameter ≤ (1 : ℝ)
  | .coverageMembership _ p parameter observations =>
    GeoLean.Semantics.membership p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (quantityDenote ρ parameter) (denote ρ observations.term)

private theorem resolvedTerm_eq_original {fuel Γ τ input} {checked : CheckedTerm Γ τ}
    (read : readTerm fuel Γ τ (.term input) = some checked)
    (original : Term Γ τ) (wire : WireTerm input (erase original)) : checked.term = original := by
  have sameInput : input = checked.input := Argument.term.inj (readTerm_source read)
  have checkedWire : WireTerm input (erase checked.term) := sameInput.symm ▸ checked.source
  exact eq_of_heq (Sigma.mk.inj (typedTerm_source_unique checked.term original checkedWire wire)).2

/-- The built exponential atom compares the two original real-valued terms. -/
theorem buildExpLower_meaning_exact {fuel entries Γ argumentInput lowerInput}
    (unique : Graph.UniqueEntries entries) (world : World) (environment : Env realModel Γ)
    (argument lower : Term Γ (.quantity dimensionless))
    (argumentSource : WireTerm argumentInput (erase argument))
    (lowerSource : WireTerm lowerInput (erase lower))
    {result : (input : Json) × CoreAtom entries Γ input}
    (built : buildCoreAtom fuel entries Γ
      (.atom .expLower [.term argumentInput, .term lowerInput]) = some result) :
    coreMeaning unique world environment result.2 ↔
      Real.exp (denote environment argument) ≥ denote environment lower := by
  cases first : readTerm fuel Γ (.quantity dimensionless) (.term argumentInput) with
  | none => simp [buildCoreAtom, first] at built
  | some argumentChecked =>
    cases second : readTerm fuel Γ (.quantity dimensionless) (.term lowerInput) with
    | none => simp [buildCoreAtom, first, second] at built
    | some lowerChecked =>
      simp [buildCoreAtom, first, second] at built
      cases built
      have checkedArgument := resolvedTerm_eq_original first argument argumentSource
      have checkedLower := resolvedTerm_eq_original second lower lowerSource
      simp [coreMeaning, quantityDenote, checkedArgument, checkedLower]

theorem meanCoverage_same_shared_meaning {entries reference} (unique : Graph.UniqueEntries entries)
    (p : MeanProcedure entries reference) :
    MeanCoverage unique p.procedure p.stable ↔
    GeoLean.Semantics.meanCoverage p.procedure.experiment.object.payload.value.count.val
      (modelCoefficient unique p.procedure.experiment.model p.stable)
      (procedureLower p.procedure) (procedureUpper p.procedure) (procedureNumerical p.procedure)
      (procedureRadius p.procedure) (procedureFailure p.procedure) := Iff.rfl

theorem meanCoverage_witness_independent {entries reference} (unique : Graph.UniqueEntries entries)
    (p : ProcedureView entries reference) (first second : MatrixStability p.experiment.model.matrix) :
    MeanCoverage unique p first ↔ MeanCoverage unique p second := by
  exact Iff.of_eq (congrArg (fun q : ℝ => GeoLean.Semantics.meanCoverage
    p.experiment.object.payload.value.count.val q (procedureLower p) (procedureUpper p)
    (procedureNumerical p) (procedureRadius p) (procedureFailure p))
      (modelCoefficient_witness_independent unique p.experiment.model first second))

#print axioms buildExpLower_meaning_exact
#print axioms meanCoverage_same_shared_meaning
#print axioms meanCoverage_witness_independent
end GeoLean.Scientific.Claims
