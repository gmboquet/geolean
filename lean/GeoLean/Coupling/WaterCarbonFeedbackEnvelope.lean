import GeoLean.Coupling.WaterCarbonFeedbackComparison
import GeoLean.Nonlinear.RationalGronwall
import Mathlib.Data.Rat.Floor

/-! The exact rounded recurrence for the original Water–Carbon comparison.
The terminal enclosure advances the state and the tube encloses the full step. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackEnvelope

open GeoLean.Coupling.WaterCarbonFeedbackComparison (comparison comparison_zero)
open GeoLean.Nonlinear (rationalExpUpper rationalExpUpper_cast exp_le_expUpper)
open Set

private def roundingScale : ℚ := 2 ^ (96 : Nat)

def outward (value : ℚ) : ℚ := (↑(⌈value * roundingScale⌉ : ℤ) : ℚ) / roundingScale

theorem outward_ge (value : ℚ) : value ≤ outward value := by
  unfold outward
  exact (le_div_iff₀ (show 0 < roundingScale by norm_num [roundingScale])).mpr (Int.le_ceil _)

theorem outward_lt (value : ℚ) : outward value < value + 1 / 2 ^ (96 : Nat) := by
  change outward value < value + 1 / roundingScale
  unfold outward
  have positive : 0 < roundingScale := by norm_num [roundingScale]
  apply (div_lt_iff₀ positive).mpr
  rw [add_mul, div_mul_cancel₀ _ positive.ne']
  exact Int.ceil_lt_add_one _

structure Envelope where
  endpoint : ℚ
  tube : ℚ
  deriving DecidableEq

private def dissipativeEndpoint (damping duration incoming defect : ℚ) : ℚ :=
  let equilibrium := defect / damping
  outward (if equilibrium ≤ incoming then
    equilibrium + (incoming - equilibrium) / (1 + damping * duration)
  else min equilibrium (incoming + duration * (defect - damping * incoming)))

private def growthEndpoint (rate duration incoming defect : ℚ) : ℚ :=
  let growth := rationalExpUpper 16 (rate * duration)
  outward (incoming * growth + defect * (growth - 1) / rate)

private def step (rate duration incoming defect : ℚ) : Option Envelope :=
  if rate < 0 then
    let endpoint := dissipativeEndpoint (-rate) duration incoming defect
    some ⟨endpoint, max incoming endpoint⟩
  else if incoming = 0 ∧ defect = 0 then some ⟨0, 0⟩
  else if rate = 0 then
    let endpoint := outward (incoming + duration * defect)
    some ⟨endpoint, endpoint⟩
  else if rate * duration < 18 then
    let endpoint := growthEndpoint rate duration incoming defect
    some ⟨endpoint, endpoint⟩
  else none

def step? (rate duration incoming defect : ℚ) : Option Envelope := do
  guard (0 ≤ duration ∧ 0 ≤ incoming ∧ 0 ≤ defect)
  step rate duration incoming defect

theorem growth_on_refusal {rate duration incoming defect : ℚ}
    (valid : 0 ≤ duration ∧ 0 ≤ incoming ∧ 0 ≤ defect) (refused : step? rate duration incoming defect = none) :
    0 < rate ∧ 18 ≤ rate * duration ∧ ¬ (incoming = 0 ∧ defect = 0) := by
  have stopped : step rate duration incoming defect = none := by
    simpa [step?, guard, valid] using refused
  by_cases negative : rate < 0
  · simp [step, negative] at stopped
  by_cases exactZero : incoming = 0 ∧ defect = 0
  · simp [step, negative, exactZero] at stopped
  by_cases zero : rate = 0
  · simp [step, exactZero, zero] at stopped
  by_cases bounded : rate * duration < 18
  · simp [step, negative, exactZero, zero, bounded] at stopped
  exact ⟨lt_of_le_of_ne (le_of_not_gt negative) (Ne.symm zero), le_of_not_gt bounded, exactZero⟩

noncomputable section

private theorem outward_ge_real (value : ℚ) : (value : ℝ) ≤ (outward value : ℝ) :=
  Rat.cast_le.mpr (outward_ge value)

def Sound (rate duration incoming defect : ℚ) (bound : Envelope) : Prop :=
  comparison rate defect incoming duration ≤ (bound.endpoint : ℝ) ∧
    ∀ t ∈ Icc (0 : ℝ) duration, comparison rate defect incoming t ≤ (bound.tube : ℝ)

private theorem exact_zero_comparison (rate time : ℝ) : comparison rate 0 0 time = 0 := by
  by_cases zero : rate = 0 <;> simp [comparison, zero]

private theorem dissipative_comparison {damping : ℝ} (defect incoming time : ℝ) (positive : 0 < damping) :
    comparison (-damping) defect incoming time =
      defect / damping + (incoming - defect / damping) * Real.exp (-(damping * time)) := by
  simp only [comparison, if_neg (neg_ne_zero.mpr positive.ne'), div_neg, neg_mul]
  ring

private theorem comparison_nonnegative (rate defect incoming time : ℝ)
    (localDefect : 0 ≤ defect) (initial : 0 ≤ incoming) (elapsed : 0 ≤ time) :
    0 ≤ comparison rate defect incoming time := by
  by_cases zero : rate = 0
  · simpa only [comparison, if_pos zero] using add_nonneg initial (mul_nonneg localDefect elapsed)
  by_cases negative : rate < 0
  · have positive : 0 < -rate := neg_pos.mpr negative
    have decay : Real.exp (-((-rate) * time)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg positive.le elapsed))
    rw [show rate = -(-rate) from (neg_neg rate).symm, dissipative_comparison defect incoming time positive]
    have rewrite : defect / -rate + (incoming - defect / -rate) * Real.exp (-((-rate) * time)) =
      defect / -rate * (1 - Real.exp (-((-rate) * time))) + incoming * Real.exp (-((-rate) * time)) := by ring
    rw [rewrite]
    exact add_nonneg (mul_nonneg (div_nonneg localDefect positive.le) (sub_nonneg.mpr decay))
      (mul_nonneg initial (Real.exp_pos _).le)
  · have positive : 0 < rate := lt_of_le_of_ne (le_of_not_gt negative) (Ne.symm zero)
    have amplification : 1 ≤ Real.exp (rate * time) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (mul_nonneg positive.le elapsed)
    rw [show comparison rate defect incoming time =
      incoming * Real.exp (rate * time) + defect / rate * (Real.exp (rate * time) - 1) by
        simp only [comparison, if_neg zero]
        ring]
    exact add_nonneg (mul_nonneg initial (Real.exp_pos _).le)
      (mul_nonneg (div_nonneg localDefect positive.le) (sub_nonneg.mpr amplification))

private theorem dissipative_sound (damping duration incoming defect : ℚ)
    (positive : 0 < damping) (elapsed : 0 ≤ duration) :
    let endpoint := dissipativeEndpoint damping duration incoming defect
    Sound (-damping) duration incoming defect ⟨endpoint, max incoming endpoint⟩ := by
  let δ : ℝ := damping
  let h : ℝ := duration
  let e : ℝ := incoming
  let d : ℝ := defect
  let equilibrium := d / δ
  let endpoint := dissipativeEndpoint damping duration incoming defect
  have δpos : 0 < δ := Rat.cast_pos.mpr positive
  have hnonnegative : 0 ≤ h := Rat.cast_nonneg.mpr elapsed
  have exactComparison (t : ℝ) : comparison (↑(-damping) : ℝ) d e t =
      equilibrium + (e - equilibrium) * Real.exp (-(δ * t)) := by
    simpa only [Rat.cast_neg] using dissipative_comparison d e t δpos
  change comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) ∧
    ∀ t ∈ Icc 0 h, comparison (↑(-damping) : ℝ) d e t ≤ (↑(max incoming endpoint) : ℝ)
  by_cases decreasing : defect / damping ≤ incoming
  · have initial : equilibrium ≤ e := by
      simpa only [Rat.cast_div] using (Rat.cast_le.mpr decreasing : ((defect / damping : ℚ) : ℝ) ≤ (incoming : ℝ))
    have denominator : 0 < 1 + δ * h := by linarith only [mul_nonneg δpos.le hnonnegative]
    have tangent : 1 + δ * h ≤ Real.exp (δ * h) := by linarith only [Real.add_one_le_exp (δ * h)]
    have decay : Real.exp (-(δ * h)) ≤ 1 / (1 + δ * h) := by
      simpa only [Real.exp_neg, one_div] using one_div_le_one_div_of_le denominator tangent
    have beforeRound : comparison (↑(-damping) : ℝ) d e h ≤ equilibrium + (e - equilibrium) / (1 + δ * h) := by
      rw [exactComparison]
      simpa only [mul_one_div] using add_le_add_left (mul_le_mul_of_nonneg_left decay (sub_nonneg.mpr initial)) equilibrium
    have endBound : comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) := by
      apply beforeRound.trans
      simpa only [endpoint, dissipativeEndpoint, if_pos decreasing, equilibrium, δ, h, e, d,
        Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one] using
          (outward_ge_real (defect / damping + (incoming - defect / damping) / (1 + damping * duration)))
    refine ⟨endBound, ?_⟩
    intro t inside
    have expAtMost : Real.exp (-(δ * t)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg δpos.le inside.1))
    rw [exactComparison, Rat.cast_max]
    apply le_trans _ (le_max_left e (endpoint : ℝ))
    have bounded := mul_le_mul_of_nonneg_left expAtMost (sub_nonneg.mpr initial)
    nlinarith only [bounded]
  · have initialQ : incoming ≤ defect / damping := le_of_not_ge decreasing
    have initial : e ≤ equilibrium := by
      simpa only [Rat.cast_div] using (Rat.cast_le.mpr initialQ : (incoming : ℝ) ≤ ((defect / damping : ℚ) : ℝ))
    have factor : e - equilibrium ≤ 0 := sub_nonpos.mpr initial
    have plateau : comparison (↑(-damping) : ℝ) d e h ≤ equilibrium := by
      rw [exactComparison]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg factor (Real.exp_pos _).le)
    have tangent : comparison (↑(-damping) : ℝ) d e h ≤ e + h * (d - δ * e) := by
      rw [exactComparison]
      have exponential : 1 - δ * h ≤ Real.exp (-(δ * h)) := by linarith only [Real.add_one_le_exp (-(δ * h))]
      calc
        _ ≤ equilibrium + (e - equilibrium) * (1 - δ * h) :=
          add_le_add_left (mul_le_mul_of_nonpos_left exponential factor) _
        _ = _ := by
          dsimp [equilibrium]
          field_simp [δpos.ne']
          ring
    have endBound : comparison (↑(-damping) : ℝ) d e h ≤ (endpoint : ℝ) := by
      apply (le_min plateau tangent).trans
      simpa only [endpoint, dissipativeEndpoint, if_neg decreasing, equilibrium, δ, h, e, d,
        Rat.cast_min, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] using
          (outward_ge_real (min (defect / damping) (incoming + duration * (defect - damping * incoming))))
    refine ⟨endBound, ?_⟩
    intro t inside
    have ordered : Real.exp (-(δ * h)) ≤ Real.exp (-(δ * t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left inside.2 δpos.le))
    have monotone : comparison (↑(-damping) : ℝ) d e t ≤ comparison (↑(-damping) : ℝ) d e h := by
      rw [exactComparison t, exactComparison h]
      exact add_le_add_left (mul_le_mul_of_nonpos_left ordered factor) _
    rw [Rat.cast_max]
    exact (monotone.trans endBound).trans (le_max_right _ _)

private theorem growth_sound (rate duration incoming defect : ℚ)
    (positive : 0 < rate) (elapsed : 0 ≤ duration) (initial : 0 ≤ incoming) (localDefect : 0 ≤ defect)
    (tail : rate * duration < 18) :
    let endpoint := growthEndpoint rate duration incoming defect
    Sound rate duration incoming defect ⟨endpoint, endpoint⟩ := by
  let μ : ℝ := rate
  let h : ℝ := duration
  let e : ℝ := incoming
  let d : ℝ := defect
  let growth := rationalExpUpper 16 (rate * duration)
  let endpoint := growthEndpoint rate duration incoming defect
  have μpos : 0 < μ := Rat.cast_pos.mpr positive
  have initialReal : 0 ≤ e := Rat.cast_nonneg.mpr initial
  have defectReal : 0 ≤ d := Rat.cast_nonneg.mpr localDefect
  have full : Real.exp (μ * h) ≤ (growth : ℝ) := by
    have castProduct : μ * h = (↑(rate * duration) : ℝ) := by simp [μ, h, Rat.cast_mul]
    change Real.exp (μ * h) ≤ (rationalExpUpper 16 (rate * duration) : ℝ)
    rw [castProduct, rationalExpUpper_cast]
    apply exp_le_expUpper
    · exact_mod_cast mul_nonneg positive.le elapsed
    · have ratio : rate * duration / (18 : ℚ) < 1 := (div_lt_iff₀ (by norm_num)).mpr (by simpa using tail)
      exact_mod_cast ratio
  have bounded (t : ℝ) (within : t ≤ h) : comparison μ d e t ≤ (endpoint : ℝ) := by
    have upper := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left within μpos.le)).trans full
    have coefficient : 0 ≤ e + d / μ := add_nonneg initialReal (div_nonneg defectReal μpos.le)
    calc
      _ = (e + d / μ) * Real.exp (μ * t) - d / μ := by simp [comparison, μpos.ne']
      _ ≤ (e + d / μ) * (growth : ℝ) - d / μ := sub_le_sub_right (mul_le_mul_of_nonneg_left upper coefficient) _
      _ = e * (growth : ℝ) + d * ((growth : ℝ) - 1) / μ := by ring
      _ ≤ _ := by
        simpa only [endpoint, growthEndpoint, growth, μ, e, d, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
          Rat.cast_div, Rat.cast_one] using (outward_ge_real (incoming * growth + defect * (growth - 1) / rate))
  exact ⟨bounded h le_rfl, fun t inside => bounded t inside.2⟩

theorem step_sound {rate duration incoming defect : ℚ} {bound : Envelope}
    (accepted : step? rate duration incoming defect = some bound) : Sound rate duration incoming defect bound := by
  unfold step? at accepted
  obtain ⟨_, admitted, stepped⟩ := Option.bind_eq_some_iff.mp accepted
  clear accepted
  obtain ⟨elapsed, initial, localDefect⟩ := (Option.guard_eq_some' ()).mp admitted
  unfold step at stepped
  split at stepped
  · rename_i dissipative
    rw [← Option.some.inj stepped]
    simpa only [neg_neg] using dissipative_sound (-rate) duration incoming defect (neg_pos.mpr dissipative) elapsed
  · rename_i notDissipative
    split at stepped
    · rename_i zero
      obtain ⟨rfl, rfl⟩ := zero
      rw [← Option.some.inj stepped]
      simp [Sound, exact_zero_comparison]
    · split at stepped
      · rename_i zeroRate
        subst rate
        rw [← Option.some.inj stepped]
        have endBound : (incoming : ℝ) + (duration : ℝ) * (defect : ℝ) ≤ (outward (incoming + duration * defect) : ℝ) := by
          exact_mod_cast outward_ge (incoming + duration * defect)
        have sign : (0 : ℝ) ≤ defect := by exact_mod_cast localDefect
        refine ⟨by simpa [comparison, mul_comm] using endBound, ?_⟩
        intro t within
        have stepBound := add_le_add_left (mul_le_mul_of_nonneg_right within.2 sign) (incoming : ℝ)
        simpa [comparison, mul_comm] using stepBound.trans endBound
      · rename_i nonzero
        split at stepped
        · rename_i tail
          rw [← Option.some.inj stepped]
          exact growth_sound rate duration incoming defect
            (lt_of_le_of_ne (le_of_not_gt notDissipative) (Ne.symm nonzero)) elapsed initial localDefect tail
        · contradiction

theorem step_nonnegative {rate duration incoming defect : ℚ} {bound : Envelope}
    (accepted : step? rate duration incoming defect = some bound) : 0 ≤ bound.endpoint ∧ 0 ≤ bound.tube := by
  have sound := step_sound accepted
  unfold step? at accepted
  obtain ⟨_, admitted, _⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨elapsed, initial, localDefect⟩ := (Option.guard_eq_some' ()).mp admitted
  have endpoint : (0 : ℝ) ≤ (bound.endpoint : ℝ) :=
    (comparison_nonnegative _ _ _ _ (Rat.cast_nonneg.mpr localDefect) (Rat.cast_nonneg.mpr initial)
      (Rat.cast_nonneg.mpr elapsed)).trans sound.1
  have start : (0 : ℝ) ≤ (bound.tube : ℝ) := by
    have opening := sound.2 0 ⟨le_rfl, Rat.cast_nonneg.mpr elapsed⟩
    rw [comparison_zero] at opening
    exact (Rat.cast_nonneg.mpr initial).trans opening
  exact ⟨Rat.cast_nonneg.mp endpoint, Rat.cast_nonneg.mp start⟩

end
end GeoLean.Coupling.WaterCarbonFeedbackEnvelope
