import GeoLean.Statistics.CheckpointCampaign
import GeoLean.Statistics.Risk
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Per-opportunity risk from the exact prior-history conditional warrant. -/
namespace GeoLean.Statistics.CheckpointCampaign

open GeoLean.General (SourceIndex)
open MeasureTheory
open scoped MeasureTheory

structure HistoryEvidence {Ω : Type} [space : MeasurableSpace Ω] (law : Measure Ω)
    (warrantOriginal : SourceIndex) (risk : ℚ) where
  exactWarrant : SourceIndex
  same_warrant : exactWarrant = warrantOriginal
  prior : MeasurableSpace Ω
  prior_le : prior ≤ space
  falsePromotion : Set Ω
  measured : MeasurableSet[space] falsePromotion
  conditional : ∀ᵐ ω ∂law, law[falsePromotion.indicator (1 : Ω → ℝ)|prior] ω ≤ (risk : ℝ)

theorem HistoryEvidence.bound {Ω : Type} [MeasurableSpace Ω] {law : Measure Ω}
    [IsProbabilityMeasure law] {warrantOriginal : SourceIndex} {risk : ℚ}
    (witness : HistoryEvidence law warrantOriginal risk) :
    Risk.Bound law witness.falsePromotion (risk : ℝ) := by
  refine ⟨?_⟩
  calc
    law.real witness.falsePromotion = ∫ ω, witness.falsePromotion.indicator (1 : Ω → ℝ) ω ∂law :=
      (integral_indicator_one (μ := law) witness.measured).symm
    _ = ∫ ω, law[witness.falsePromotion.indicator (1 : Ω → ℝ)|witness.prior] ω ∂law :=
      (integral_condExp witness.prior_le).symm
    _ ≤ ∫ _ : Ω, (risk : ℝ) ∂law :=
      integral_mono_ae integrable_condExp (integrable_const _) witness.conditional
    _ = (risk : ℝ) := by simp

#print axioms HistoryEvidence.bound

end GeoLean.Statistics.CheckpointCampaign
