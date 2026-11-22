import GeoLean.Statistics.CheckpointCampaign
import GeoLean.Statistics.JointCalibration
import GeoLean.Statistics.SequentialPredictable
import Mathlib.Data.List.OfFn
import Mathlib.Data.Rat.BigOperators
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Per-opportunity risk from the exact prior-history conditional warrant. -/
namespace GeoLean.Statistics.CheckpointCampaign

open GeoLean.General (SourceIndex)
open MeasureTheory
open scoped MeasureTheory BigOperators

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

abbrev CampaignIndex (selected : Declaration) := Fin selected.campaigns.length

def Declaration.campaignAt (selected : Declaration) (index : CampaignIndex selected) : Campaign :=
  selected.campaigns[index]

abbrev OrdinalIndex (campaign : Campaign) := Fin campaign.reservations.length

def Campaign.atOrdinal (campaign : Campaign) (index : OrdinalIndex campaign) : Reservation :=
  campaign.reservations[index]

theorem Campaign.ordinal_at {campaign : Campaign} {roster : Roster} {familyRisk : ℚ}
    (valid : campaign.Valid roster familyRisk) (index : OrdinalIndex campaign) :
    (campaign.atOrdinal index).ordinal = index.val := by
  have same := congrArg (fun items : List ℕ => items[index.val]?) valid.2.1
  simpa only [List.getElem?_map, List.getElem?_eq_getElem index.isLt, Option.map_some,
    List.getElem?_range index.isLt, Option.some.injEq, Campaign.atOrdinal] using same

theorem allocation_cast (risk : ℚ) (ordinal : ℕ) :
    (allocation risk ordinal : ℝ) = (risk : ℝ) / (((ordinal : ℝ) + 1) * ((ordinal : ℝ) + 2)) := by
  simp only [allocation, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

/-- One shared filtration includes prior activity across all campaigns. A
witness uses the information available at that original reservation. -/
structure Interpretation (Ω : Type) [MeasurableSpace Ω] (selected : Declaration) where
  originalLaw : SourceIndex
  exact_law : originalLaw = selected.law
  law : JointCalibration.Law Ω
  history : Filtration ℕ ‹MeasurableSpace Ω›
  attempt : ∀ campaign : CampaignIndex selected, ∀ index : OrdinalIndex (selected.campaignAt campaign),
    let row := (selected.campaignAt campaign).atOrdinal index
    HistoryEvidence law.measure row.comparison.priorHistoryValidity row.reservedRisk
  exact_prior : ∀ campaign index,
    (attempt campaign index).prior = history ((selected.campaignAt campaign).atOrdinal index).reservedAt

def Interpretation.ordinalFailure {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (campaign : CampaignIndex selected) (ordinal : ℕ) : Set Ω :=
  if eligible : ordinal < (selected.campaignAt campaign).reservations.length then
    (meaning.attempt campaign ⟨ordinal, eligible⟩).falsePromotion else ∅

def Interpretation.familyFailure {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) : Set Ω :=
  ⋃ campaign, ⋃ ordinal, meaning.ordinalFailure campaign ordinal

theorem Interpretation.campaign_bound {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) (index : CampaignIndex selected) :
    Risk.Bound meaning.law.measure (⋃ ordinal, meaning.ordinalFailure index ordinal)
      ((selected.maximumRisk * (selected.campaignAt index).weight : ℚ) : ℝ) := by
  letI := meaning.law.isProbability
  let campaign := selected.campaignAt index
  have enrolled : campaign ∈ selected.campaigns := List.getElem_mem _
  have checked : campaign.Valid selected.roster selected.maximumRisk :=
    valid.2.2.2.2.2.2.2 campaign enrolled
  let cap := selected.maximumRisk * campaign.weight
  have cap_nonneg : 0 ≤ cap := mul_nonneg valid.2.2.2.2.1 checked.1
  have real_cap_nonneg : 0 ≤ (cap : ℝ) := by exact_mod_cast cap_nonneg
  have sum := SequentialPredictable.telescoping_risk (cap : ℝ) real_cap_nonneg
  have marginal (ordinal : ℕ) :
      meaning.law.measure.real (meaning.ordinalFailure index ordinal) ≤
        (cap : ℝ) / (((ordinal : ℝ) + 1) * ((ordinal : ℝ) + 2)) := by
    by_cases inside : ordinal < campaign.reservations.length
    · let position : OrdinalIndex campaign := ⟨ordinal, inside⟩
      have retained : campaign.atOrdinal position ∈ campaign.reservations := List.getElem_mem _
      have charged := Campaign.reservation_risk_exact checked retained
      have position_exact := Campaign.ordinal_at checked position
      have bound := (meaning.attempt index position).bound.bound
      have same_event : meaning.ordinalFailure index ordinal = (meaning.attempt index position).falsePromotion := by
        exact dif_pos inside
      have spent : ((campaign.atOrdinal position).reservedRisk : ℝ) =
          (cap : ℝ) / (((ordinal : ℝ) + 1) * ((ordinal : ℝ) + 2)) := by
        rw [charged, position_exact, allocation_cast]
      rw [same_event]
      exact bound.trans_eq spent
    · have same_event : meaning.ordinalFailure index ordinal = ∅ := dif_neg inside
      rw [same_event, measureReal_empty]
      positivity
  refine ⟨?_⟩
  have bound := Sequential.countable_risk_bound meaning.law.measure
    (meaning.ordinalFailure index) _ (fun _ => by positivity) sum.1 marginal
  exact bound.trans_eq sum.2

theorem Interpretation.family_bound {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) :
    Risk.Bound meaning.law.measure meaning.familyFailure (selected.maximumRisk : ℝ) := by
  letI := meaning.law.isProbability
  have charged := Risk.finite_union meaning.law.measure
    (fun index => ⋃ ordinal, meaning.ordinalFailure index ordinal)
    (fun index => ((selected.maximumRisk * (selected.campaignAt index).weight : ℚ) : ℝ))
    (meaning.campaign_bound valid)
  have weight_sum : (∑ index : CampaignIndex selected, (selected.campaignAt index).weight) = selected.weights.sum := by
    rw [Declaration.weights, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  have nonnegative : 0 ≤ (selected.maximumRisk : ℝ) := by exact_mod_cast valid.2.2.2.2.1
  have weight_bound : ((selected.weights.sum : ℚ) : ℝ) ≤ 1 := by exact_mod_cast valid.2.2.2.2.2.2.1
  refine ⟨charged.bound.trans ((min_le_right _ _).trans ?_)⟩
  simp only [Rat.cast_mul, ← Finset.mul_sum, ← Rat.cast_sum, weight_sum]
  exact mul_le_of_le_one_right nonnegative weight_bound

abbrev IssuedComparison (selected : Declaration) :=
  Σ campaign : CampaignIndex selected, OrdinalIndex (selected.campaignAt campaign)

theorem Interpretation.issued_bound {Ω : Type} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid)
    (select : Ω → Option (IssuedComparison selected)) :
    meaning.law.measure.real {ω | ∃ chosen, select ω = some chosen ∧
      ω ∈ meaning.ordinalFailure chosen.1 chosen.2.val} ≤ (selected.maximumRisk : ℝ) := by
  letI := meaning.law.isProbability
  refine (measureReal_mono ?_).trans (meaning.family_bound valid).bound
  rintro ω ⟨chosen, _, failed⟩
  exact Set.mem_iUnion.mpr ⟨chosen.1, Set.mem_iUnion.mpr ⟨chosen.2.val, failed⟩⟩

#print axioms HistoryEvidence.bound
#print axioms Campaign.ordinal_at
#print axioms allocation_cast
#print axioms Interpretation.campaign_bound
#print axioms Interpretation.family_bound
#print axioms Interpretation.issued_bound

end GeoLean.Statistics.CheckpointCampaign
