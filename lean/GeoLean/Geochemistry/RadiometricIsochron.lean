import GeoLean.Statistics.PairedLeastSquares
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed parent–daughter radiometric clock

The fields are macroscopic amounts, or amounts divided by the same conserved
stable reference isotope in each sample. A constant first-order decay rate
and one retained stable daughter per disappearing parent give the two local
rate laws. Time is elapsed time since closure, in the reciprocal unit of the
decay rate. These are continuum abundance laws, not individual nuclear
event times. The decay constant and closure conditions are physical inputs.

The isochron observation equation is Eq. (10) of P. Vermeesch, *IsoplotR:
a free and open toolbox for geochronology* (2018), following Eq. (9).
For a coeval group with common initial daughter ratio, its right hand side
is affine in the current parent ratio. The slope has a unique age when the
parent ratios vary. The exact result below applies to noise-free ratios.
https://pieter-vermeesch.es.ucl.ac.uk/papers/VermeeschGSF2018/
-/

namespace GeoLean.Geochemistry.RadiometricIsochron

open Set
open GeoLean.Statistics

structure ClosedDecay (rate elapsed : ℝ) (parent daughter : ℝ → ℝ) : Prop where
  elapsed_nonnegative : 0 ≤ elapsed
  rate_positive : 0 < rate
  parent_rate : ∀ s ∈ Icc 0 elapsed,
    HasDerivWithinAt parent (-rate * parent s) (Icc 0 elapsed) s
  daughter_rate : ∀ s ∈ Icc 0 elapsed,
    HasDerivWithinAt daughter (rate * parent s) (Icc 0 elapsed) s

private theorem constant_at_endpoint {elapsed : ℝ} (ht : 0 ≤ elapsed)
    {f : ℝ → ℝ} (stationary : ∀ s ∈ Icc 0 elapsed,
      HasDerivWithinAt f 0 (Icc 0 elapsed) s) : f elapsed = f 0 := by
  apply constant_of_has_deriv_right_zero (fun s hs => (stationary s hs).continuousWithinAt)
    _ elapsed (right_mem_Icc.mpr ht)
  intro s hs
  exact (stationary s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem hs)

/-- A stationary survival fraction governs every forward time increment.
Its right derivative at zero is the negative decay rate. Together with
continuity of the macroscopic inventory this fixes the entire parent
trajectory on the observed interval. One retained daughter per lost
parent then supplies both local rate laws used by the clock. -/
theorem closedDecay_of_survival {rate elapsed : ℝ} {parent daughter survival : ℝ → ℝ}
    (ratePositive : 0 < rate) (elapsedNonnegative : 0 ≤ elapsed)
    (parentContinuous : ContinuousOn parent (Icc 0 elapsed))
    (hazard : HasDerivWithinAt survival (-rate) (Ici 0) 0)
    (stationary : ∀ s ∈ Icc 0 elapsed, ∀ h, 0 ≤ h → s + h ≤ elapsed →
      parent (s + h) = parent s * survival h)
    (retention : ∀ s ∈ Icc 0 elapsed, daughter s = daughter 0 + (parent 0 - parent s)) :
    ClosedDecay rate elapsed parent daughter := by
  have factor (s : ℝ) : HasDerivAt (fun y => Real.exp (rate * y))
      (Real.exp (rate * s) * rate) s := by
    simpa using ((hasDerivAt_id s).const_mul rate).exp
  have parentRight (s : ℝ) (hs : s ∈ Ico 0 elapsed) :
      HasDerivWithinAt parent (-rate * parent s) (Ici s) s := by
    have shift : HasDerivWithinAt (fun y : ℝ => y - s) 1 (Icc s elapsed) s :=
      ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
    have base : HasDerivWithinAt (fun h => parent s * survival h)
        (parent s * -rate) (Ici 0) (s - s) := by
      simpa only [sub_self] using hazard.const_mul (parent s)
    have shifted := base.comp (h := fun y => y - s) s shift (fun y hy => sub_nonneg.mpr hy.1)
    have same (y : ℝ) (hy : y ∈ Icc s elapsed) :
        parent y = parent s * survival (y - s) := by
      simpa only [add_sub_cancel] using stationary s (mem_Icc_of_Ico hs) (y - s)
        (sub_nonneg.mpr hy.1) (by simpa only [add_sub_cancel] using hy.2)
    have atPoint := same s (left_mem_Icc.mpr hs.2.le)
    have h := shifted.congr same atPoint
    simpa only [mul_one, mul_comm (parent s) (-rate)] using
      h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hs.2⟩)
  have constant : ∀ s ∈ Icc 0 elapsed,
      parent s * Real.exp (rate * s) = parent 0 := by
    intro s hs
    have derivZero : ∀ y ∈ Ico 0 elapsed, HasDerivWithinAt
        (fun z => parent z * Real.exp (rate * z)) 0 (Ici y) y := by
      intro y hy
      convert (parentRight y hy).mul (factor y).hasDerivWithinAt using 1
      ring
    have cont := parentContinuous.mul (fun y _ => (factor y).continuousAt.continuousWithinAt)
    simpa using constant_of_has_deriv_right_zero cont derivZero s hs
  have actual (s : ℝ) (hs : s ∈ Icc 0 elapsed) :
      parent s = parent 0 * Real.exp (-rate * s) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
    exact (eq_div_iff (Real.exp_ne_zero _)).2 (constant s hs)
  have parentDerivative (s : ℝ) (hs : s ∈ Icc 0 elapsed) :
      HasDerivWithinAt parent (-rate * parent s) (Icc 0 elapsed) s := by
    have d : HasDerivAt (fun y => parent 0 * Real.exp (-rate * y))
        (-rate * (parent 0 * Real.exp (-rate * s))) s := by
      convert (((hasDerivAt_id s).const_mul (-rate)).exp.const_mul (parent 0)) using 1
      simp
      ring
    rw [actual s hs]
    exact d.hasDerivWithinAt.congr actual (actual s hs)
  refine ⟨elapsedNonnegative, ratePositive, parentDerivative, ?_⟩
  intro s hs
  have d := ((parentDerivative s hs).const_sub (parent 0)).const_add (daughter 0)
  simpa only [neg_mul, neg_neg] using d.congr retention (retention s hs)

/-- Integrating the local loss and gain equations conserves the sum of
nuclide amounts. The integrating factor determines the initial parent. -/
theorem ClosedDecay.inventory {rate elapsed : ℝ} {parent daughter : ℝ → ℝ}
    (law : ClosedDecay rate elapsed parent daughter) :
    parent elapsed * Real.exp (rate * elapsed) = parent 0 ∧
    parent elapsed + daughter elapsed = parent 0 + daughter 0 := by
  constructor
  · have initial := constant_at_endpoint law.elapsed_nonnegative
      (f := fun s => parent s * Real.exp (rate * s)) (by
        intro s hs
        have ef : HasDerivWithinAt (fun y => Real.exp (rate * y))
            (Real.exp (rate * s) * rate) (Icc 0 elapsed) s := by
          simpa using ((hasDerivWithinAt_id s (Icc 0 elapsed)).const_mul rate).exp
        convert (law.parent_rate s hs).mul ef using 1
        ring)
    simpa using initial
  · exact constant_at_endpoint law.elapsed_nonnegative (f := fun s => parent s + daughter s)
      (fun s hs => by convert (law.parent_rate s hs).add (law.daughter_rate s hs) using 1
                      ring)

/-- The present daughter is its inherited amount plus the radiogenic
increment. The same identity holds in each sample's stable-isotope units. -/
theorem ClosedDecay.daughter_eq {rate elapsed : ℝ} {parent daughter : ℝ → ℝ}
    (law : ClosedDecay rate elapsed parent daughter) :
    daughter elapsed = daughter 0 + (Real.exp (rate * elapsed) - 1) * parent elapsed := by
  obtain ⟨initial, total⟩ := law.inventory
  linarith only [initial,total]

/-- Single-sample age when the inherited daughter and nonzero parent are known. -/
theorem ClosedDecay.age_of_initial_daughter {rate elapsed : ℝ} {parent daughter : ℝ → ℝ}
    (law : ClosedDecay rate elapsed parent daughter) (positiveParent : 0 < parent elapsed) :
    Real.log (1 + (daughter elapsed - daughter 0) / parent elapsed) / rate = elapsed := by
  have ratio : 1 + (daughter elapsed - daughter 0) / parent elapsed = Real.exp (rate * elapsed) := by
    rw [law.daughter_eq]
    field_simp [positiveParent.ne']
    ring
  rw [ratio, Real.log_exp]
  exact (div_eq_iff law.rate_positive.ne').2 (by ring)

/-- The slope computed by GeoLean's paired least-squares estimator for
an exact affine relation with identifiable predictor. -/
private theorem gradient_affine {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (initial gain : ℝ) (line : ∀ i, y i = initial + gain * x i)
    (spread : CenteredLinearTrend.timeSquareSum (PairedLeastSquares.centered x) ≠ 0) :
    PairedLeastSquares.gradient x y = gain := by
  unfold PairedLeastSquares.gradient CenteredLinearTrend.slope
  apply (div_eq_iff spread).2
  let c := PairedLeastSquares.centered x
  have point (i : ι) : c i * y i =
      (initial + gain * ForecastEfficiency.mean x) * c i + gain * (c i)^2 := by
    rw [line]
    dsimp [c, PairedLeastSquares.centered]
    ring
  change (∑ i, c i * y i) = gain * ∑ i, (c i)^2
  simp_rw [point]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    PairedLeastSquares.sum_centered_predictor x, mul_zero, zero_add]

/-- Two or more coeval aliquots identify the age via the fitted slope if
their parent ratios have positive spread. The shared initial daughter
ratio cancels even when its value is unknown. -/
theorem isochron_age {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate elapsed inherited : ℝ} (parent daughter : ι → ℝ → ℝ)
    (laws : ∀ i, ClosedDecay rate elapsed (parent i) (daughter i))
    (common : ∀ i, daughter i 0 = inherited)
    (spread : CenteredLinearTrend.timeSquareSum
      (PairedLeastSquares.centered (fun i => parent i elapsed)) ≠ 0) :
    Real.log (1 + PairedLeastSquares.gradient
      (fun i => parent i elapsed) (fun i => daughter i elapsed)) / rate = elapsed := by
  have slope := gradient_affine (fun i => parent i elapsed) (fun i => daughter i elapsed)
    inherited (Real.exp (rate * elapsed) - 1)
    (fun i => by simpa only [common] using (laws i).daughter_eq) spread
  rw [slope, add_sub_cancel, Real.log_exp]
  exact (div_eq_iff (laws (Classical.choice ‹Nonempty ι›)).rate_positive.ne').2 (by ring)

/-- Histories ending at fixed present amounts: the parent at earlier times
equals the present amount multiplied by the backward exponential factor. -/
noncomputable def endingParent (rate elapsed current : ℝ) (s : ℝ) : ℝ :=
  current * Real.exp (rate * (elapsed - s))

noncomputable def endingDaughter (rate elapsed currentParent currentDaughter : ℝ) (s : ℝ) : ℝ :=
  currentParent + currentDaughter - endingParent rate elapsed currentParent s

theorem ending_history (rate elapsed currentParent currentDaughter : ℝ)
    (hr : 0 < rate) (ht : 0 ≤ elapsed) :
    ClosedDecay rate elapsed (endingParent rate elapsed currentParent)
      (endingDaughter rate elapsed currentParent currentDaughter) := by
  have derivative (s : ℝ) : HasDerivAt (endingParent rate elapsed currentParent)
      (-rate * endingParent rate elapsed currentParent s) s := by
    unfold endingParent
    have inner : HasDerivAt (fun y : ℝ => rate * (elapsed - y)) (-rate) s := by
      simpa only [id_eq, mul_neg, mul_one] using
        (((hasDerivAt_id s).const_sub elapsed).const_mul rate)
    convert inner.exp.const_mul currentParent using 1
    ring
  exact ⟨ht, hr, fun s _ => (derivative s).hasDerivWithinAt,
    fun s _ => by
      simpa [endingDaughter] using
        ((derivative s).const_sub (currentParent + currentDaughter)).hasDerivWithinAt⟩

/-- For any chosen age whose implied initial daughter is nonnegative,
a physical history realizes the same terminal measurements at that age. -/
theorem compatible_age {rate elapsed currentParent currentDaughter : ℝ}
    (hr : 0 < rate) (ht : 0 ≤ elapsed) (hp : 0 < currentParent)
    (initialAdmissible : currentParent * Real.exp (rate * elapsed) ≤ currentParent + currentDaughter) :
    ∃ parent daughter, ClosedDecay rate elapsed parent daughter ∧
      parent elapsed = currentParent ∧ daughter elapsed = currentDaughter ∧
      (∀ s ∈ Icc 0 elapsed, 0 < parent s ∧ 0 ≤ daughter s) := by
  refine ⟨_, _, ending_history rate elapsed currentParent currentDaughter hr ht,
    ?_, ?_, ?_⟩
  · simp [endingParent]
  · simp [endingParent, endingDaughter]
  · intro s hs
    refine ⟨mul_pos hp (Real.exp_pos _), ?_⟩
    apply sub_nonneg.mpr
    apply le_trans _ initialAdmissible
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hr.le

/-- One pair of exact, positive observations is consistent with distinct,
strictly positive ages even with a known decay rate. The two closed systems
have different inherited inventories and nonnegative abundances throughout. -/
theorem single_sample_nonidentifiability :
    ∃ t₁ t₂ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ ∀ t ∈ [t₁, t₂],
      ∃ p d, ClosedDecay 1 t p d ∧ p t = 1 ∧ d t = 3 ∧
        (∀ s ∈ Icc 0 t, 0 < p s ∧ 0 ≤ d s) := by
  refine ⟨Real.log 2, Real.log 3, Real.log_pos (by norm_num),
    Real.log_lt_log (by norm_num) (by norm_num), ?_⟩
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;>
    apply compatible_age (by norm_num) (Real.log_nonneg (by norm_num)) (by norm_num) <;>
    norm_num [Real.exp_log]

#print axioms closedDecay_of_survival
#print axioms ClosedDecay.inventory
#print axioms ClosedDecay.daughter_eq
#print axioms ClosedDecay.age_of_initial_daughter
#print axioms isochron_age
#print axioms ending_history
#print axioms compatible_age
#print axioms single_sample_nonidentifiability

end GeoLean.Geochemistry.RadiometricIsochron
