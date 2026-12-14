import GeoLean.Geochemistry.ReactiveTransport.ReactionUpscaling

/-! Pointwise and finite-sum steps for a split-feed reactive channel.
The steady PDE, positive solution, spectral representation, boundary
fluxes and identification of physical coefficients remain premises. -/

namespace GeoLean.Geochemistry.ReactiveTransport.ReactiveChannel

/-- Equal inlet scales and transport leave two conservative combinations.
On the half with minority reactant B, M = B+C, f = B and A = f+1-2M. -/
theorem minority_product {A B C M : ℝ} (left : A+C = 1-M) (right : B+C = M) :
    A*B = B*(B+1-2*M) ∧ C = M-B := by
  constructor
  · have h : A = B+1-2*M := by linarith
    rw [h, mul_comm]
  · linarith

theorem small_weight {M f z : ℝ} (half : M ≤ 1/2) (hm : 0 ≤ M)
    (capacity : f ≤ M) (hz : 0 ≤ z) (small : z ≤ 1) :
    f ≤ z*f*(f+1-2*M) + M*(1-z/2) := by
  have h : 0 ≤ (1-z)*(M-f) + z*((f-M)^2+M*(1/2-M)) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr capacity))
      (mul_nonneg hz (add_nonneg (sq_nonneg _) (mul_nonneg hm (sub_nonneg.mpr half))))
  linarith only [h]

theorem large_weight {M f z : ℝ} (half : M ≤ 1/2) (hm : 0 ≤ M)
    (hf : 0 ≤ f) (large : 1 ≤ z) :
    f ≤ z*f*(f+1-2*M) + M/(2*z) := by
  have hz : 0 < z := by linarith
  have pos : 0 ≤ 1-2*M := by linarith
  have h : 0 ≤ 2*M*(1-2*z*f)^2 + (1-2*M)*(4*z^2*f^2+4*z*f*(z-1)) := by
    have hz1 := sub_nonneg.mpr large
    positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : 0 < 2*z)]
  linarith only [h]

/-- Oppositely ordered weights and cross-section means. -/
theorem opposite_means {I : Type} [Fintype I] (a b : I → ℝ)
    (order : ∀ i j, (a i - a j)*(b i - b j) ≤ 0) :
    (Fintype.card I : ℝ) * ∑ i, a i*b i ≤ (∑ i, a i)*(∑ i, b i) := by
  have h : (∑ i, ∑ j, (a i-a j)*(b i-b j)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => order i j
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul] at h
  linarith

/-- Reusing the endpoint impulse gives a one-step covariance term
that persists in the long-time slope. Noise variance is σ². -/
theorem displacement_slope {r h γ σ v c₂ : ℝ}
    (dt : 0 < h) (drag : 0 < γ)
    (ratio : r = (2-h*γ)/(2+h*γ)) (noise : c₂ = σ^2*h/(2+h*γ)^2)
    (variance : v = 2*c₂/(1-r)) :
    h*(v+2*(r*v+c₂)/(1-r)) = σ^2/γ^2 := by
  have h₁ : 0 < 2+h*γ := by positivity
  have h₂ : 0 < 1-r := by
    rw [ratio,sub_pos,div_lt_iff₀ h₁]
    linarith [mul_pos dt drag]
  rw [variance,noise]
  field_simp
  rw [ratio]
  field_simp
  ring


end GeoLean.Geochemistry.ReactiveTransport.ReactiveChannel
