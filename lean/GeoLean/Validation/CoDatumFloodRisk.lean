import GeoLean.Validation.CoDatumFloodMethod

/-! The adopted conditional risk covers the signed residual interval
family under one exact law. It never replaces an independent calibration
interpretation of the registered event or its spatial applicability. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource
open SharedSystematicConsistency (realBand)
open RegisteredAllowanceCriteria (Warrant)
open MeasureTheory

def Calibration.BandPremise {Ω : Type*} (row : Calibration)
    (event : SourceIndex → Set Ω) (residual : Ω → ℝ) : Prop :=
  match row.warrant with
  | .deterministic _ => ∀ world, residual world ∈ realBand row.residual
  | .probabilistic _ failure _ => ∀ world ∉ event failure, residual world ∈ realBand row.residual

private theorem Calibration.on_success {Ω : Type*} (row : Calibration)
    (event : SourceIndex → Set Ω) (residual : Ω → ℝ) (premise : row.BandPremise event residual)
    {world : Ω} (outside : world ∉ eventUnion event row.warrant.failureEvents) :
    residual world ∈ realBand row.residual := by
  cases exact : row.warrant with
  | deterministic _ =>
    rw [Calibration.BandPremise, exact] at premise
    exact premise world
  | probabilistic _ failure _ =>
    rw [Calibration.BandPremise, exact] at premise
    exact premise world fun failed => outside ⟨failure, by simp [exact, Warrant.failureEvents], failed⟩

theorem joint_residual_coverage {Ω : Type*} [MeasurableSpace Ω] {calibrations : List Calibration}
    {declared : Declaration} (matched : RiskMatches calibrations (some declared))
    (law : Interpretation (Ω := Ω) declared) (residual : Calibration → Ω → ℝ)
    (premises : ∀ row ∈ calibrations, row.BandPremise law.event (residual row)) :
    let success := (eventUnion law.event declared.uses)ᶜ
    1 - (declared.total : ℝ) ≤ law.law.real success ∧
      ∀ world ∈ success, ∀ row ∈ calibrations, residual row world ∈ realBand row.residual := by
  refine ⟨declared.dependent_success matched.1 law, ?_⟩
  intro world safe row present
  change world ∉ eventUnion law.event declared.uses at safe
  apply row.on_success law.event (residual row) (premises row present)
  rintro ⟨event, used, failed⟩
  exact safe ⟨event, matched.2.1 ▸ List.mem_flatMap.mpr ⟨row, present, used⟩, failed⟩

theorem deterministic_residual_coverage {Ω : Type*} {calibrations : List Calibration}
    (matched : RiskMatches calibrations none) (event : SourceIndex → Set Ω) (residual : Calibration → Ω → ℝ)
    (premises : ∀ row ∈ calibrations, row.BandPremise event (residual row)) :
    ∀ world, ∀ row ∈ calibrations, residual row world ∈ realBand row.residual := by
  intro world row present
  apply row.on_success event (residual row) (premises row present)
  rintro ⟨original, used, _⟩
  have enlisted : original ∈ conditionalEvents calibrations := List.mem_flatMap.mpr ⟨row, present, used⟩
  change conditionalEvents calibrations = [] at matched
  rw [matched] at enlisted
  exact List.not_mem_nil enlisted

#print axioms joint_residual_coverage
#print axioms deterministic_residual_coverage

end GeoLean.Validation.CoDatumFloodObservation
