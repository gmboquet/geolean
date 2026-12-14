import GeoLean.Hydrogeology.GroundwaterFlow

/-! Closed gypsum dissolution in sodium chloride brine at fixed temperature. -/
namespace GeoLean.Geochemistry.BrineEquilibrium

/-- A gypsum extent moves one mole each of calcium and sulfate, with two
waters of hydration. With no other solvent reaction these determine the
initial salt inventory required for specified final molalities. -/
theorem hydrated_feed {initial final salt extent c n waterMolarMass : ℝ}
    (w : final = initial + 2 * waterMolarMass * extent)
    (ca : extent = c * final) (na : salt = n * final)
    (dilute : 2 * waterMolarMass * c < 1) :
    salt = n * initial / (1 - 2 * waterMolarMass * c) := by
  apply (eq_div_iff (by linarith : 1 - 2 * waterMolarMass * c ≠ 0)).mpr
  rw [ca] at w
  rw [na]
  linear_combination n * w

/-- Factor the saturation equation into total solubility, free fractions,
activity coefficients, and the water activity term. -/
theorem gypsum_product {c ca so fc fs gc gs aw K : ℝ}
    (caFree : ca = fc * c) (sFree : so = fs * c)
    (equilibrium : (ca * gc) * (so * gs) * aw^2 = K) :
    c^2 * (fc * fs) * (gc * gs) * aw^2 = K := by
  rw [caFree, sFree] at equilibrium
  rw [← equilibrium]
  ring

/-- The true saturation residual can deviate from each computed endpoint
by at most tol. A continuous branch must cross zero inside the bracket. -/
theorem saturation_bracket {r : ℝ → ℝ} {estimate radius left right tol : ℝ}
    (width : 0 ≤ radius)
    (path : ContinuousOn r (Set.Icc (estimate - radius) (estimate + radius)))
    (leftError : |r (estimate - radius) - left| ≤ tol)
    (rightError : |r (estimate + radius) - right| ≤ tol)
    (lo : left < -tol) (hi : tol < right) :
    ∃ root, r root = 0 ∧ |root - estimate| ≤ radius := by
  have hl : r (estimate - radius) ≤ 0 := by linarith [(abs_le.mp leftError).2]
  have hr : 0 ≤ r (estimate + radius) := by linarith [(abs_le.mp rightError).1]
  obtain ⟨x, hx, eq⟩ := intermediate_value_Icc
    (show estimate - radius ≤ estimate + radius by linarith) path
    (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hl, hr⟩)
  exact ⟨x, eq, abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩

/-- A strict ordering over every observation and both prediction boxes
when the upper observation is below the nearest possible midpoint. -/
theorem robust_order {p b y pLo pHi bLo yHi : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hb : bLo ≤ b) (hy : y ≤ yHi)
    (gap : pHi < bLo) (midpoint : 2 * yHi < pLo + bLo) :
    |p - y| < |b - y| := by
  rw [abs_of_pos (show 0 < b - y by linarith [hp.1, hp.2])]
  exact abs_lt.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- Lower resistance to ionic activity does not alone order solubilities.
For equal stoichiometry the complete product divided by K is decisive. -/
theorem product_orders_solubility {a b fa fb : ℝ}
    (positive : 0 < a) (other : 0 < b) (f : 0 < fa)
    (satA : a^2 * fa = 1) (satB : b^2 * fb = 1)
    (higher : fa < fb) : b < a := by
  by_contra! h
  have sq : a^2 ≤ b^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right sq f.le,
    mul_lt_mul_of_pos_left higher (sq_pos_of_pos other)]

end GeoLean.Geochemistry.BrineEquilibrium
