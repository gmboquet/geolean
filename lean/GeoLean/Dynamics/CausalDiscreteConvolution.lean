import Mathlib

/-!
# Causal finite-time impulse response

A linear map from a finite forcing history to a finite output history is
determined by its impulse responses. If the response to an impulse at time
`k` is a causal shift of one shared kernel, the output is a discrete causal
convolution. The linearity, causality, and time-translation premise is an
explicit model regime, not a theorem about a particular physical simulator.
This is a reusable finite-time counterpart of continuous response-function
models used in geoscience.
-/

namespace GeoLean.Dynamics.CausalDiscreteConvolution

/-- A unit forcing at one time index. -/
def impulse {n : ℕ} (k : Fin n) : Fin n → ℝ :=
  fun j => if j = k then 1 else 0

/-- Every finite forcing history is the sum of its scaled impulses. -/
theorem input_eq_sum_impulses {n : ℕ} (input : Fin n → ℝ) :
    input = ∑ k : Fin n, input k • impulse k := by
  funext j
  simp [impulse, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The physically causal discrete convolution, without modular wraparound
at the beginning of the time window. -/
def causalConvolution {n : ℕ} (input : Fin n → ℝ)
    (response : ℕ → ℝ) (t : Fin n) : ℝ :=
  ∑ k : Fin n,
    if k.val ≤ t.val then input k * response (t.val - k.val) else 0

/-- A finite linear time-translation-invariant causal response operator is
exactly convolution with its unit-impulse response. No numerical quadrature
or continuum limit is asserted. -/
theorem output_eq_causal_convolution {n : ℕ}
    (output : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (response : ℕ → ℝ)
    (impulseResponse : ∀ k t : Fin n,
      output (impulse k) t =
        if k.val ≤ t.val then response (t.val - k.val) else 0)
    (input : Fin n → ℝ) (t : Fin n) :
    output input t = causalConvolution input response t := by
  conv_lhs => rw [input_eq_sum_impulses input]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, impulseResponse]
  simp [causalConvolution, mul_ite]

/-- A one-sample delayed causal convolution. This matches source programs
whose accumulation loop is `for k in range(0,t)` and therefore omits the
current forcing sample even when the kernel's zero-lag value is nonzero. -/
def strictCausalConvolution {n : ℕ} (input : Fin n → ℝ)
    (response : ℕ → ℝ) (t : Fin n) : ℝ :=
  ∑ k : Fin n,
    if k.val < t.val then input k * response (t.val - k.val) else 0

theorem output_eq_strict_causal_convolution {n : ℕ}
    (output : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
    (response : ℕ → ℝ)
    (impulseResponse : ∀ k t : Fin n,
      output (impulse k) t =
        if k.val < t.val then response (t.val - k.val) else 0)
    (input : Fin n → ℝ) (t : Fin n) :
    output input t = strictCausalConvolution input response t := by
  conv_lhs => rw [input_eq_sum_impulses input]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, impulseResponse]
  simp [strictCausalConvolution, mul_ite]

#print axioms input_eq_sum_impulses
#print axioms output_eq_causal_convolution
#print axioms output_eq_strict_causal_convolution

end GeoLean.Dynamics.CausalDiscreteConvolution
