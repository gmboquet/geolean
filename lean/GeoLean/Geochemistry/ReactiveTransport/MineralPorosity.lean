import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Mineral volumes and porosity on a fixed bulk support -/

namespace GeoLean.Geochemistry.ReactiveReservoirBalance

/-- Pore fraction in a fixed bulk volume, using solid volume on that same
    support. Fluid saturation and fluid composition are separate quantities. -/
def poreFraction (bulk solid : ℚ) : ℚ :=
  1 - solid / bulk

/-- At fixed bulk volume and molar volumes, the balance of dissolved calcite
    and precipitated anhydrite determines the sign of the pore change. -/
theorem pore_loss_iff_cement_exceeds_dissolution
    (bulk initialSolid calciteVolume anhydriteVolume dissolved precipitated : ℚ)
    (positiveBulk : 0 < bulk) :
    poreFraction bulk (initialSolid - calciteVolume * dissolved + anhydriteVolume * precipitated) <
        poreFraction bulk initialSolid ↔
      calciteVolume * dissolved < anhydriteVolume * precipitated := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right positiveBulk]
  constructor <;> intro h <;> linarith

#print axioms pore_loss_iff_cement_exceeds_dissolution

end GeoLean.Geochemistry.ReactiveReservoirBalance

namespace GeoLean.Geochemistry.XiaoTransportChecks

open GeoLean.Geochemistry.ReactiveReservoirBalance (poreFraction)

/-- At fixed bulk volume, replacement pore gain compares the combined
volume of two consumed calcites with one produced dolomite. -/
theorem replacement_opens_pores_iff {bulk calciteVolume dolomiteVolume extent solid : ℚ}
    (bulkPositive : 0 < bulk) (extentPositive : 0 < extent) :
    poreFraction bulk solid <
      poreFraction bulk (solid - 2 * calciteVolume * extent + dolomiteVolume * extent) ↔
      dolomiteVolume < 2 * calciteVolume := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right bulkPositive]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ extentPositive.le
    linarith
  · intro h
    have scaled := mul_lt_mul_of_pos_right h extentPositive
    linarith

/-- The accreted sediment increment and the original layer contribute
their pore volumes on the same bulk-volume basis. -/
theorem deposition_mixes_pore_volume {oldVolume newVolume oldPorosity newPorosity lower upper : ℝ}
    (oldNonnegative : 0 ≤ oldVolume) (newNonnegative : 0 ≤ newVolume)
    (totalPositive : 0 < oldVolume + newVolume)
    (oldRange : lower ≤ oldPorosity ∧ oldPorosity ≤ upper)
    (newRange : lower ≤ newPorosity ∧ newPorosity ≤ upper) :
    let joined := (oldVolume * oldPorosity + newVolume * newPorosity) / (oldVolume + newVolume)
    lower ≤ joined ∧ joined ≤ upper := by
  dsimp only
  constructor
  · apply (le_div_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.1 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.1 newNonnegative]
  · apply (div_le_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.2 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.2 newNonnegative]

/-- Use the chapter's fixed-support mineral-volume relation to propagate
a solid-volume approximation error to porosity. -/
theorem mineral_volume_error_bounds_porosity {bulk solid computed radius : ℚ}
    (bulkPositive : 0 < bulk) (solidBound : |solid - computed| ≤ radius) :
    |poreFraction bulk computed - poreFraction bulk solid| ≤ radius / bulk := by
  have difference : poreFraction bulk computed - poreFraction bulk solid =
      (solid - computed) / bulk := by
    unfold poreFraction
    rw [sub_div]
    ring
  rw [difference, abs_div, abs_of_pos bulkPositive]
  exact div_le_div_of_nonneg_right solidBound bulkPositive.le

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

/-- Chapters 3 and 4. Telescoping accretion, dissolution and cementation
on a growing support. Each step changes bulk and solid phase volumes
separately. Interfacial exchanges between subvolumes must already cancel.
The sign of the *porosity* change depends on both stocks. -/
theorem accreting_porosity_sign (bulk solid deposited porosity dissolved cement : ℕ → ℝ)
    (n : ℕ) (first : 0 < bulk 0) (last : 0 < bulk n)
    (volume : ∀ t < n, bulk (t+1) = bulk t + deposited t)
    (phase : ∀ t < n, solid (t+1) = solid t +
      deposited t * (1-porosity t) - dissolved t + cement t) :
    1 - solid 0 / bulk 0 < 1 - solid n / bulk n ↔
      0 < ∑ t ∈ Finset.range n, (solid 0 * deposited t -
        bulk 0 * (deposited t * (1-porosity t) - dissolved t + cement t)) := by
  let f := fun t => solid 0 * bulk t - bulk 0 * solid t
  have total : (∑ t ∈ Finset.range n, (solid 0 * deposited t -
      bulk 0 * (deposited t * (1-porosity t) - dissolved t + cement t))) = f n - f 0 := by
    rw [← Finset.sum_range_sub f n]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [f]
    rw [volume t (Finset.mem_range.mp ht), phase t (Finset.mem_range.mp ht)]
    ring
  rw [total, sub_lt_sub_iff_left, div_lt_div_iff₀ last first]
  dsimp [f]
  constructor <;> intro h <;> linarith

/-- Chapter 3, p. 118. If local pore-fraction changes vary by 0.05
percentage points around the quoted 10 kyr values, opening is robust
above one half fracture support and loss is robust below 7/18. -/
theorem bypass_porosity_sign (f gain loss : ℝ) (hf : 0 ≤ f) (hm : f ≤ 1)
    (hg : |gain - 0.5| ≤ 0.05) (hl : |loss - 0.4| ≤ 0.05) :
    (1/2 < f → 0 < f*gain - (1-f)*loss) ∧
    (f < 7/18 → f*gain - (1-f)*loss < 0) := by
  rcases abs_le.mp hg with ⟨a,b⟩
  rcases abs_le.mp hl with ⟨c,d⟩
  have p := mul_le_mul_of_nonneg_left a hf
  have q := mul_le_mul_of_nonneg_left b hf
  have r := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hm)
  have s := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hm)
  constructor <;> intro h <;> linarith

#print axioms accreting_porosity_sign
#print axioms bypass_porosity_sign

end GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

namespace GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

/-- Eq. 4, Whitaker and Xiao (2010), p. 895. Use porosity in percent
and the same permeability unit before and after alteration. -/
def permeabilityUpdate (k initial final : ℚ) : ℚ :=
  k * ((100 - initial) / (100 - final)) ^ 2 * (final / initial) ^ 3

/-- Increasing connected porosity cannot reduce permeability under this
closure. No fluid-flow or mineral-kinetic parameters enter this implication. -/
theorem rising_porosity (k initial final : ℚ)
    (hk : 0 ≤ k) (hi : 0 < initial) (hp : initial ≤ final)
    (hf : final < 100) : k ≤ permeabilityUpdate k initial final := by
  have a : 1 ≤ (100 - initial) / (100 - final) := by
    apply (le_div_iff₀ (by linarith : 0 < 100 - final)).mpr
    linarith
  have b : 1 ≤ final / initial := by rw [le_div_iff₀ hi]; linarith
  calc
    _ = k * (1 : ℚ)^2 * 1^3 := by ring
    _ ≤ _ := by unfold permeabilityUpdate; gcongr

/-- Porażyn-2A CO₂-brine exposure, Szuflita (2016), Table 6. Even with
half a percentage point on each porosity and one mD on each permeability,
the CS2 post-exposure prediction exceeds the observation by >1.56 mD. -/
theorem cs2_permeability_gap (ki kf initial final : ℚ)
    (before : |ki - 5.187| ≤ 1) (after : |kf - 1.620| ≤ 1)
    (p : |initial - 8.23| ≤ 0.50) (q : |final - 9.38| ≤ 0.50) :
    1.56 < permeabilityUpdate ki initial final - kf := by
  rcases abs_le.mp before with ⟨_, _⟩
  rcases abs_le.mp after with ⟨_, _⟩
  rcases abs_le.mp p with ⟨_, _⟩
  rcases abs_le.mp q with ⟨_, _⟩
  linarith [rising_porosity ki initial final (by linarith) (by linarith)
    (by linarith) (by linarith)]

/-- The B75 dolomite exposure in Table 9 instead decreases porosity while
permeability rises. The errors allowed per reading are 0.1 percentage
point and 0.25 mD, as a deterministic sensitivity calculation. -/
theorem b75_permeability_gap (ki kf initial final : ℚ)
    (before : |ki - 19.21| ≤ 0.25) (after : |kf - 19.96| ≤ 0.25)
    (p : |initial - 22.45| ≤ 0.10) (q : |final - 22.16| ≤ 0.10) :
    0.25 ≤ kf - permeabilityUpdate ki initial final := by
  rcases abs_le.mp before with ⟨_, _⟩
  rcases abs_le.mp after with ⟨_, _⟩
  rcases abs_le.mp p with ⟨_, _⟩
  rcases abs_le.mp q with ⟨_, _⟩
  have a : (100 - initial) / (100 - final) ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < 100 - final)).mpr
    linarith
  have b : final / initial ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < initial)).mpr
    linarith
  have hk : 0 < ki := by linarith
  have hi : 0 < initial := by linarith
  have hf : 0 < final := by linarith
  have ha : 0 < (100 - initial) / (100 - final) := div_pos (by linarith) (by linarith)
  have m : permeabilityUpdate ki initial final ≤ ki * (1 : ℚ)^2 * 1^3 := by
    unfold permeabilityUpdate
    gcongr
  linarith

end GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

namespace GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

/-- At fixed volume, x moles of aragonite become x moles of calcite.
Assume the extent is feasible and the supplied molar volumes are fixed. -/
theorem aragonite_stabilization (bulk solid x va vc : ℝ) (hb : 0 < bulk)
    (hx : 0 < x) (hv : va < vc) :
    let old := 1 - solid / bulk
    let updated := 1 - (solid - x * va + x * vc) / bulk
    updated = old - x * (vc - va) / bulk ∧ updated < old := by
  dsimp only
  constructor
  · ring
  · rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right hb]
    linarith [mul_lt_mul_of_pos_left hv hx]

/-- Capping cement at the pore fraction leaves nonnegative pores, keeps
the cement nonnegative and conserves total volume on a fixed support. -/
theorem capped_marine_cement (φ k t : ℝ) (hp : 0 ≤ φ) (hk : 0 ≤ k) (ht : 0 ≤ t) :
    0 ≤ min φ (k*t) ∧ 0 ≤ max (φ - k*t) 0 ∧
    min φ (k*t) + max (φ - k*t) 0 = φ := by
  refine ⟨le_min hp (mul_nonneg hk ht), le_max_right _ _, ?_⟩
  rcases le_total φ (k*t) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Continuous accretion at a constant, nonnegative bulk supply rate q.
Bracketing the integrated pore volume by each order of the two split
updates gives the exact gap, even when pores close within an age bin. -/
theorem marine_cohort_bounds (φ k q h : ℝ) (n : ℕ) (hp : 0 ≤ φ)
    (hk : 0 ≤ k) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    let g := fun a : ℝ => max (φ - k*a) 0
    let a := fun i : ℕ => (i : ℝ)*h
    let lo := q * h * ∑ i ∈ Finset.range n, g (a (i+1))
    let hi := q * h * ∑ i ∈ Finset.range n, g (a i)
    let exactPore := q * ∫ x in (0 : ℝ)..a n, g x
    lo ≤ exactPore ∧ exactPore ≤ hi ∧ hi - lo = q*h*min φ (k*a n) := by
  intro g a lo hi exactPore
  have cont : Continuous g := by unfold g; fun_prop
  have mono : Antitone g := by
    intro x y hxy
    exact max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hk) φ) le_rfl
  have decomp := intervalIntegral.sum_integral_adjacent_intervals
    (μ := MeasureTheory.volume) (f := g) (a := a) (n := n)
    (fun i _ => cont.intervalIntegrable _ _)
  have zero : a 0 = 0 := by simp [a]
  rw [zero] at decomp
  have width (i : ℕ) : a (i+1) - a i = h := by simp [a, add_mul]
  have order (i : ℕ) : a i ≤ a (i+1) := sub_nonneg.mp ((width i).symm ▸ hh)
  refine ⟨?_, ?_, ?_⟩
  · unfold lo exactPore
    rw [← decomp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have bound := intervalIntegral.integral_mono_on (order i)
      (continuous_const (y := g (a (i+1))) |>.intervalIntegrable _ _)
      (cont.intervalIntegrable _ _) (fun x hx => mono hx.2)
      (μ := MeasureTheory.volume)
    rwa [intervalIntegral.integral_const, smul_eq_mul, width] at bound
  · unfold hi exactPore
    rw [← decomp, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have bound := intervalIntegral.integral_mono_on (order i)
      (cont.intervalIntegrable _ _)
      (continuous_const (y := g (a i)) |>.intervalIntegrable _ _)
      (fun x hx => mono hx.1) (μ := MeasureTheory.volume)
    rwa [intervalIntegral.integral_const, smul_eq_mul, width] at bound
  · unfold hi lo
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub' (fun i => g (a i)), zero]
    have eq := (capped_marine_cement φ k (a n) hp hk (by unfold a; positivity)).2.2
    have init : g 0 = φ := by simp [g, hp]
    rw [init]
    congr 1
    unfold g
    linarith


/-- Closed form for the continuous age integral used in the discrete
bound above. The fraction of each cohort stops falling at zero. -/
theorem marine_cohort_integral (φ k T : ℝ) (hp : 0 ≤ φ) (hk : 0 < k) (ht : 0 ≤ T) :
    let A := min T (φ/k)
    (∫ x in (0 : ℝ)..T, max (φ - k*x) 0) = φ*A - k*A^2/2 := by
  intro A
  have ha : 0 ≤ A := le_min ht (div_nonneg hp hk.le)
  have hab : A ≤ T := min_le_left _ _
  have cont : Continuous (fun x : ℝ => max (φ - k*x) 0) := by fun_prop
  have low : (∫ x in (0 : ℝ)..A, max (φ - k*x) 0) = ∫ x in (0 : ℝ)..A, φ - k*x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le ha] at hx
    have hxk := (le_div_iff₀ hk).mp (le_trans hx.2 (min_le_right T (φ/k)))
    exact max_eq_left (by linarith)
  have high : (∫ x in A..T, max (φ - k*x) 0) = 0 := by
    by_cases h : T ≤ φ/k
    · rw [show A = T from min_eq_left h, intervalIntegral.integral_same]
    have heq : (∫ x in A..T, max (φ - k*x) 0) = ∫ _ in A..T, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have he : A = φ/k := min_eq_right (le_of_not_ge h)
      have hxk := (div_le_iff₀ hk).mp (he ▸ hx.1 : φ/k ≤ x)
      exact max_eq_right (by linarith)
    rw [heq, intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (cont.intervalIntegrable 0 A) (cont.intervalIntegrable A T), low, high,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id').intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id]
  ring

end GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

namespace GeoLean.Geochemistry.ReactiveTransport.MineralPorosity

alias replacement_opens_pores_iff :=
  GeoLean.Geochemistry.XiaoTransportChecks.replacement_opens_pores_iff
alias deposition_mixes_pore_volume :=
  GeoLean.Geochemistry.XiaoTransportChecks.deposition_mixes_pore_volume
alias mineral_volume_error_bounds_porosity :=
  GeoLean.Geochemistry.XiaoTransportChecks.mineral_volume_error_bounds_porosity

end GeoLean.Geochemistry.ReactiveTransport.MineralPorosity
