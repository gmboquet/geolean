import GeoLean.Numerics.VolumeFractionProjection
import Mathlib.Tactic

/-!
# Exact balance and enclosures for a sample-held scalar inventory

A slab releases at the constant rate obtained by multiplying its opening
inventory by a nonnegative gain. The incoming amount need only be bounded
cumulatively on the slab. This permits certified interior bounds without
choosing an arrival-time profile. The model's sample-held law is a premise
for applications with a physically controlled outlet.
-/

namespace GeoLean.Numerics.SampleHeldInventory

open scoped BigOperators

noncomputable def retention (gain elapsed : ℝ) : ℝ :=
  1 - gain * elapsed

noncomputable def heldOutflow (gain opening : ℝ) : ℝ :=
  gain * opening

noncomputable def inventoryAt (gain opening elapsed cumulative : ℝ) : ℝ :=
  retention gain elapsed * opening + cumulative

noncomputable def slabStep (gain duration opening incoming : ℝ) : ℝ :=
  inventoryAt gain opening duration incoming

theorem retention_nonnegative {gain duration : ℝ} (stable : gain * duration ≤ 1) :
    0 ≤ retention gain duration :=
  sub_nonneg.mpr stable

theorem retention_le_one {gain elapsed : ℝ} (gainNonnegative : 0 ≤ gain)
    (elapsedNonnegative : 0 ≤ elapsed) :
    retention gain elapsed ≤ 1 := by
  unfold retention
  exact sub_le_self _ (mul_nonneg gainNonnegative elapsedNonnegative)

theorem retention_antitone_elapsed {gain : ℝ} (gainNonnegative : 0 ≤ gain) :
    Antitone (retention gain) := by
  intro first last ordered
  unfold retention
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ordered gainNonnegative) 1

/-- The update is monotone jointly in opening inventory and incoming amount
    when the declared duration leaves a nonnegative retention factor. -/
theorem slab_step_monotone {gain duration opening₁ opening₂ incoming₁ incoming₂ : ℝ}
    (stable : gain * duration ≤ 1) (opening : opening₁ ≤ opening₂)
    (incoming : incoming₁ ≤ incoming₂) :
    slabStep gain duration opening₁ incoming₁ ≤ slabStep gain duration opening₂ incoming₂ := by
  unfold slabStep inventoryAt
  exact add_le_add (mul_le_mul_of_nonneg_left opening (retention_nonnegative stable)) incoming

theorem slab_step_interval {gain duration opening incoming openLo openHi inputLo inputHi : ℝ}
    (stable : gain * duration ≤ 1)
    (opening : openLo ≤ opening ∧ opening ≤ openHi)
    (incoming : inputLo ≤ incoming ∧ incoming ≤ inputHi) :
    slabStep gain duration openLo inputLo ≤ slabStep gain duration opening incoming ∧
      slabStep gain duration opening incoming ≤ slabStep gain duration openHi inputHi :=
  ⟨slab_step_monotone stable opening.1 incoming.1,
    slab_step_monotone stable opening.2 incoming.2⟩

private theorem interpolation_bound {lower upper portion : ℝ} (ordering : lower ≤ upper)
    (nonnegative : 0 ≤ portion) (atMostOne : portion ≤ 1) :
    lower ≤ lower + portion * (upper - lower) ∧
      lower + portion * (upper - lower) ≤ upper := by
  have width : 0 ≤ upper - lower := sub_nonneg.mpr ordering
  refine ⟨le_add_of_nonneg_right (mul_nonneg nonnegative width), ?_⟩
  calc
    lower + portion * (upper - lower) ≤ lower + 1 * (upper - lower) :=
      add_le_add_left (mul_le_mul_of_nonneg_right atMostOne width) _
    _ = upper := by ring

/-- Every value in the reported interval is realized by a jointly allowed
    pair of inputs when the two input ranges are supplied as a Cartesian box. -/
theorem slab_step_interval_complete {gain duration openLo openHi inputLo inputHi value : ℝ}
    (stable : gain * duration ≤ 1) (opening : openLo ≤ openHi) (incoming : inputLo ≤ inputHi)
    (target : slabStep gain duration openLo inputLo ≤ value ∧
      value ≤ slabStep gain duration openHi inputHi) :
    ∃ opening incoming,
      (openLo ≤ opening ∧ opening ≤ openHi) ∧ (inputLo ≤ incoming ∧ incoming ≤ inputHi) ∧
        slabStep gain duration opening incoming = value := by
  let lower := slabStep gain duration openLo inputLo
  let upper := slabStep gain duration openHi inputHi
  change lower ≤ value ∧ value ≤ upper at target
  have ordered : lower ≤ upper := slab_step_monotone stable opening incoming
  by_cases equal : lower = upper
  · refine ⟨openLo, inputLo, ⟨le_rfl, opening⟩, ⟨le_rfl, incoming⟩, ?_⟩
    change lower = value
    exact le_antisymm target.1 (target.2.trans_eq equal.symm)
  · have width : 0 < upper - lower := sub_pos.mpr (lt_of_le_of_ne ordered equal)
    let portion := (value - lower) / (upper - lower)
    have portionNonnegative : 0 ≤ portion := div_nonneg (sub_nonneg.mpr target.1) width.le
    have portionAtMostOne : portion ≤ 1 := by
      dsimp [portion]
      exact (div_le_iff₀ width).mpr (by linarith only [target.2])
    have scaled : portion * (upper - lower) = value - lower := by
      dsimp [portion]
      exact div_mul_cancel₀ _ (ne_of_gt width)
    refine ⟨openLo + portion * (openHi - openLo), inputLo + portion * (inputHi - inputLo),
      interpolation_bound opening portionNonnegative portionAtMostOne,
      interpolation_bound incoming portionNonnegative portionAtMostOne, ?_⟩
    calc
      slabStep gain duration (openLo + portion * (openHi - openLo))
            (inputLo + portion * (inputHi - inputLo)) = lower + portion * (upper - lower) := by
        dsimp only [lower, upper, slabStep, inventoryAt]
        ring
      _ = value := by
        rw [scaled]
        ring

/-- Elapsed outflow is the constant held rate times elapsed time. The same
    opening inventory appears in the retained and withdrawn amounts. -/
theorem inventory_conservation (gain opening elapsed cumulative : ℝ) :
    inventoryAt gain opening elapsed cumulative + elapsed * heldOutflow gain opening =
      opening + cumulative := by
  unfold inventoryAt retention heldOutflow
  ring

theorem slab_conservation (gain duration opening incoming : ℝ) :
    slabStep gain duration opening incoming + duration * heldOutflow gain opening =
      opening + incoming :=
  inventory_conservation gain opening duration incoming

/-- The inventory at any elapsed time lies between final retained opening
    volume and full opening volume plus all possible incoming volume. The
    cumulative amount requires a bound, with no within-slab rate assumption. -/
theorem interior_interval {gain duration opening elapsed cumulative openLo openHi inputHi : ℝ}
    (gainNonnegative : 0 ≤ gain) (stable : gain * duration ≤ 1)
    (clock : 0 ≤ elapsed ∧ elapsed ≤ duration) (openingNonnegative : 0 ≤ openLo)
    (opening : openLo ≤ opening ∧ opening ≤ openHi)
    (delivery : 0 ≤ cumulative ∧ cumulative ≤ inputHi) :
    retention gain duration * openLo ≤ inventoryAt gain opening elapsed cumulative ∧
      inventoryAt gain opening elapsed cumulative ≤ openHi + inputHi := by
  have longer : retention gain duration ≤ retention gain elapsed :=
    retention_antitone_elapsed gainNonnegative clock.2
  have positive : 0 ≤ retention gain elapsed := (retention_nonnegative stable).trans longer
  have bounded : retention gain elapsed ≤ 1 := retention_le_one gainNonnegative clock.1
  have upperOpening : retention gain elapsed * opening ≤ opening := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right bounded (openingNonnegative.trans opening.1)
  unfold inventoryAt
  constructor
  · calc
      retention gain duration * openLo ≤ retention gain elapsed * openLo :=
        mul_le_mul_of_nonneg_right longer openingNonnegative
      _ ≤ retention gain elapsed * opening := mul_le_mul_of_nonneg_left opening.1 positive
      _ ≤ retention gain elapsed * opening + cumulative := le_add_of_nonneg_right delivery.1
  · exact add_le_add (upperOpening.trans opening.2) delivery.2

/-- The numerical gate checks a conservative envelope against both physical
    capacity bounds, pointwise over every allowed cumulative history. -/
theorem interior_in_capacity {gain duration opening elapsed cumulative openLo openHi inputHi capacityLo capacityHi : ℝ}
    (gainNonnegative : 0 ≤ gain) (stable : gain * duration ≤ 1)
    (clock : 0 ≤ elapsed ∧ elapsed ≤ duration) (openingNonnegative : 0 ≤ openLo)
    (opening : openLo ≤ opening ∧ opening ≤ openHi) (delivery : 0 ≤ cumulative ∧ cumulative ≤ inputHi)
    (capacity : capacityLo ≤ retention gain duration * openLo ∧ openHi + inputHi ≤ capacityHi) :
    capacityLo ≤ inventoryAt gain opening elapsed cumulative ∧
      inventoryAt gain opening elapsed cumulative ≤ capacityHi := by
  have enclosure := interior_interval gainNonnegative stable clock openingNonnegative opening delivery
  exact ⟨capacity.1.trans enclosure.1, enclosure.2.trans capacity.2⟩

noncomputable def forecastInventory (gain duration incoming : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | n + 1 => slabStep (gain n) (duration n) (forecastInventory gain duration incoming initial n) (incoming n)

/-- Propagate a pair of endpoint trajectories through any finite roster
    with complete input enclosures and stable declared slabs. -/
theorem forecast_inventory_interval
    (gain duration incoming lowerInput upperInput : ℕ → ℝ)
    {initial lowerInitial upperInitial : ℝ}
    (initialBand : lowerInitial ≤ initial ∧ initial ≤ upperInitial)
    (stable : ∀ i, gain i * duration i ≤ 1)
    (inputBand : ∀ i, lowerInput i ≤ incoming i ∧ incoming i ≤ upperInput i) (n : ℕ) :
    forecastInventory gain duration lowerInput lowerInitial n ≤ forecastInventory gain duration incoming initial n ∧
      forecastInventory gain duration incoming initial n ≤ forecastInventory gain duration upperInput upperInitial n := by
  induction n with
  | zero => exact initialBand
  | succ i enclosure =>
    exact slab_step_interval (stable i) enclosure (inputBand i)

/-- The positive-area normalization lemma also applies to overlap durations
    and a positive target duration. Partitioning the target is a source-side premise. -/
theorem overlap_weighted_outflow_interval {ι : Type*}
    (slabs : Finset ι) (duration : ℝ) (overlap gain opening openLo openHi : ι → ℝ)
    (positiveDuration : 0 < duration)
    (overlapNonnegative : ∀ i ∈ slabs, 0 ≤ overlap i)
    (gainNonnegative : ∀ i ∈ slabs, 0 ≤ gain i)
    (openingBand : ∀ i ∈ slabs, openLo i ≤ opening i ∧ opening i ≤ openHi i) :
    (∑ i ∈ slabs, overlap i * heldOutflow (gain i) (openLo i)) / duration ≤
      (∑ i ∈ slabs, overlap i * heldOutflow (gain i) (opening i)) / duration ∧
    (∑ i ∈ slabs, overlap i * heldOutflow (gain i) (opening i)) / duration ≤
      (∑ i ∈ slabs, overlap i * heldOutflow (gain i) (openHi i)) / duration := by
  refine GeoLean.Numerics.VolumeFractionProjection.area_normalized_inventory_band
    slabs duration overlap (fun i => heldOutflow (gain i) (opening i))
    (fun i => heldOutflow (gain i) (openLo i)) (fun i => heldOutflow (gain i) (openHi i))
    positiveDuration overlapNonnegative ?_
  intro i member
  exact ⟨mul_le_mul_of_nonneg_left (openingBand i member).1 (gainNonnegative i member),
    mul_le_mul_of_nonneg_left (openingBand i member).2 (gainNonnegative i member)⟩

/-- A common registered area and positive density transport the areal-mass
    bounds to physical incoming volume, with no timing assumption. -/
theorem areal_mass_volume_interval {area density mass lower upper : ℝ}
    (areaNonnegative : 0 ≤ area) (densityPositive : 0 < density)
    (amount : lower ≤ mass ∧ mass ≤ upper) :
    lower * area / density ≤ mass * area / density ∧
      mass * area / density ≤ upper * area / density :=
  ⟨div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right amount.1 areaNonnegative) densityPositive.le,
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right amount.2 areaNonnegative) densityPositive.le⟩

end GeoLean.Numerics.SampleHeldInventory
