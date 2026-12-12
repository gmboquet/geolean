import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Reusable affine and exponential/logarithmic inverse bridges

These are purely mathematical results over `ℝ`.  Positivity hypotheses make
the domains used by empirical geochemical calibration equations explicit;
they do not supply a statistical fit, uncertainty model, or scientific
validity claim.
-/

namespace GeoLean.Analysis.PositiveDomainInverse

noncomputable section

/-- Affine response `y = slope * x + intercept`. -/
def affineForward (slope intercept x : ℝ) : ℝ := slope * x + intercept

/-- Exact affine inverse for a nonzero slope. -/
def affineInverse (slope intercept y : ℝ) : ℝ := (y - intercept) / slope

/-- Forward-then-inverse affine composition. -/
theorem affineInverse_forward {slope intercept x : ℝ} (slopeNonzero : slope ≠ 0) :
    affineInverse slope intercept (affineForward slope intercept x) = x := by
  simp only [affineForward, affineInverse]
  field_simp [slopeNonzero]
  ring

/-- Inverse-then-forward affine composition. -/
theorem affineForward_inverse {slope intercept y : ℝ} (slopeNonzero : slope ≠ 0) :
    affineForward slope intercept (affineInverse slope intercept y) = y := by
  simp only [affineForward, affineInverse]
  field_simp [slopeNonzero]
  ring

/-- Positive-domain forward-then-inverse affine composition. -/
theorem affineInverse_forward_positive {slope intercept x : ℝ}
    (slopePositive : 0 < slope) (_inputPositive : 0 < x) :
    affineInverse slope intercept (affineForward slope intercept x) = x :=
  affineInverse_forward (ne_of_gt slopePositive)

/-- Positive-domain inverse-then-forward affine composition. -/
theorem affineForward_inverse_positive {slope intercept y : ℝ}
    (slopePositive : 0 < slope) (_outputPositive : 0 < y) :
    affineForward slope intercept (affineInverse slope intercept y) = y :=
  affineForward_inverse (ne_of_gt slopePositive)

/-- Exponential response `y = prefactor * exp (rate * x)`. -/
def exponentialForward (prefactor rate x : ℝ) : ℝ :=
  prefactor * Real.exp (rate * x)

/-- Logarithmic inverse of the exponential response for a nonzero rate. -/
def logarithmicInverse (prefactor rate y : ℝ) : ℝ :=
  Real.log (y / prefactor) / rate

/-- The exponential response is positive whenever its prefactor is positive. -/
theorem exponentialForward_pos {prefactor rate x : ℝ}
    (prefactorPositive : 0 < prefactor) :
    0 < exponentialForward prefactor rate x := by
  exact mul_pos prefactorPositive (Real.exp_pos _)

/-- Forward-then-inverse exponential/logarithmic composition. -/
theorem logarithmicInverse_exponentialForward {prefactor rate x : ℝ}
    (prefactorPositive : 0 < prefactor) (rateNonzero : rate ≠ 0) :
    logarithmicInverse prefactor rate (exponentialForward prefactor rate x) = x := by
  unfold logarithmicInverse exponentialForward
  have hdiv : prefactor * Real.exp (rate * x) / prefactor = Real.exp (rate * x) := by
    field_simp [ne_of_gt prefactorPositive]
  rw [hdiv, Real.log_exp]
  field_simp [rateNonzero]

/-- Positive-domain inverse-then-forward logarithmic/exponential composition. -/
theorem exponentialForward_logarithmicInverse {prefactor rate y : ℝ}
    (prefactorPositive : 0 < prefactor) (rateNonzero : rate ≠ 0)
    (outputPositive : 0 < y) :
    exponentialForward prefactor rate (logarithmicInverse prefactor rate y) = y := by
  simp only [exponentialForward, logarithmicInverse]
  have hrate : rate * (Real.log (y / prefactor) / rate) = Real.log (y / prefactor) := by
    field_simp [rateNonzero]
  rw [hrate, Real.exp_log (div_pos outputPositive prefactorPositive)]
  field_simp [ne_of_gt prefactorPositive]

/-- Concrete positive affine data show that the bridge hypotheses are not
vacuous and recover the original input exactly. -/
theorem affine_positive_domain_nonvacuous :
    0 < (2 : ℝ) ∧ 0 < (4 : ℝ) ∧
      affineInverse 2 (-3) (affineForward 2 (-3) 4) = 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  exact affineInverse_forward_positive (by norm_num) (by norm_num)

/-- Concrete positive exponential data show that both coefficient and output
positivity hypotheses are satisfiable and recover the original input. -/
theorem exponential_positive_domain_nonvacuous :
    0 < (2 : ℝ) ∧ 0 < (3 : ℝ) ∧ 0 < (4 : ℝ) ∧
      0 < exponentialForward 2 3 4 ∧
      logarithmicInverse 2 3 (exponentialForward 2 3 4) = 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num,
    exponentialForward_pos (by norm_num), ?_⟩
  exact logarithmicInverse_exponentialForward (by norm_num) (by norm_num)

end

end GeoLean.Analysis.PositiveDomainInverse
