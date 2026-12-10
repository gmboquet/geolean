import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Population moments of a signal with affine error

The error has zero expectation and is uncorrelated with the signal.
The proofs use second moments on a probability space. A joint Gaussian
model is one way to supply these assumptions and is a separate obligation.
-/

namespace GeoLean.Statistics.AffineErrorMoments

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def received (gain bias : ℝ) (signal residual : Ω → ℝ) : Ω → ℝ :=
  ((fun ω => gain * signal ω) + residual) + fun _ => bias

/-- For square-integrable variables, mean squared error consists of
the residual variance and the square of the difference in means. -/
theorem mse_eq_variance_add_mean_sq
    {x y : Ω → ℝ} (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    (∫ ω, (x ω - y ω)^2 ∂μ) =
      variance (x - y) μ + ((∫ ω, x ω ∂μ) - ∫ ω, y ω ∂μ)^2 := by
  have h := variance_eq_sub (hx.sub hy)
  simp only [Pi.pow_apply, Pi.sub_apply] at h
  rw [integral_sub (hx.integrable (by norm_num)) (hy.integrable (by norm_num))] at h
  exact (eq_sub_iff_add_eq.mp h).symm

/-- The received expectation is the scaled signal expectation plus the
systematic offset. -/
theorem mean_received {signal residual : Ω → ℝ} (gain bias : ℝ)
    (hs : MemLp signal 2 μ) (he : MemLp residual 2 μ)
    (hmean : (∫ ω, residual ω ∂μ) = 0) :
    (∫ ω, received gain bias signal residual ω ∂μ) =
      gain * (∫ ω, signal ω ∂μ) + bias := by
  have hg := (hs.const_mul gain).integrable (by norm_num)
  have her := he.integrable (by norm_num)
  unfold received
  change (∫ ω, (((fun w => gain * signal w) + residual) ω + bias) ∂μ) = _
  rw [integral_add (hg.add her) (integrable_const _),
    integral_add' hg her, integral_const_mul, hmean, add_zero]
  simp

/-- Variance additivity for the scaled signal and an uncorrelated error. -/
theorem variance_received {signal residual : Ω → ℝ} (gain bias : ℝ)
    (hs : MemLp signal 2 μ) (he : MemLp residual 2 μ)
    (huncorrelated : covariance signal residual μ = 0) :
    variance (received gain bias signal residual) μ =
      gain^2 * variance signal μ + variance residual μ := by
  have hg := hs.const_mul gain
  unfold received
  change variance (fun ω => ((fun w => gain * signal w) + residual) ω + bias) μ = _
  rw [variance_add_const (hg.add he).aestronglyMeasurable,
    variance_add hg he, variance_mul, covariance_mul_left, huncorrelated]
  ring

/-- Mixed-model covariance is gain times the signal variance. -/
theorem covariance_received {signal residual : Ω → ℝ} (gain bias : ℝ)
    (hs : MemLp signal 2 μ) (he : MemLp residual 2 μ)
    (huncorrelated : covariance signal residual μ = 0) :
    covariance (received gain bias signal residual) signal μ =
      gain * variance signal μ := by
  have hg := hs.const_mul gain
  have hgi := hg.integrable (by norm_num)
  have hei := he.integrable (by norm_num)
  unfold received
  change covariance (fun ω => ((fun w => gain * signal w) + residual) ω + bias) signal μ = _
  rw [covariance_add_const_left (hgi.add hei)]
  rw [covariance_add_left hg he hs, covariance_mul_left, covariance_self hs.aemeasurable,
    covariance_comm residual signal, huncorrelated, add_zero]

/-- The usual squared error depends on the gain discrepancy and the
observation mean, in addition to the variance and systematic offset. -/
theorem mse_received {signal residual : Ω → ℝ} (gain bias : ℝ)
    (hs : MemLp signal 2 μ) (he : MemLp residual 2 μ)
    (hmean : (∫ ω, residual ω ∂μ) = 0)
    (huncorrelated : covariance signal residual μ = 0) :
    (∫ ω, (received gain bias signal residual ω - signal ω)^2 ∂μ) =
      (gain - 1)^2 * variance signal μ + variance residual μ +
        ((gain - 1) * (∫ ω, signal ω ∂μ) + bias)^2 := by
  have hresidual :
      received gain bias signal residual - signal = received (gain - 1) bias signal residual := by
    ext ω
    simp only [Pi.sub_apply, received, Pi.add_apply]
    ring
  change (∫ ω, ((received gain bias signal residual - signal) ω)^2 ∂μ) = _
  rw [hresidual]
  let error := received (gain - 1) bias signal residual
  have herror : MemLp error 2 μ := ((hs.const_mul (gain - 1)).add he).add (memLp_const bias)
  have hid := variance_eq_sub herror
  change variance error μ = (∫ ω, (error ω)^2 ∂μ) - (∫ ω, error ω ∂μ)^2 at hid
  have hsum := (eq_sub_iff_add_eq.mp hid).symm
  change (∫ ω, (error ω)^2 ∂μ) = _
  rw [hsum]
  dsimp only [error]
  rw [variance_received (gain - 1) bias hs he huncorrelated,
    mean_received (gain - 1) bias hs he hmean]

#print axioms mse_eq_variance_add_mean_sq
#print axioms mean_received
#print axioms variance_received
#print axioms covariance_received
#print axioms mse_received

end GeoLean.Statistics.AffineErrorMoments
