import GeoLean.Geochemistry.XiaoReservoirInitialData

/-! # Consequences of source inputs in *Reactive Transport Modeling* (2018)

Chapter and page numbers refer to printed pagination. Numerical observations
are used at their printed precision. Every flow law and support restriction
used to obtain a conditional result is explicit.
-/

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Songliao, §1.3.2.3 and Table 1.8, p. 26. The amounts sum to the printed
total, whereas the percentage row leaves five percentage points unassigned. -/
theorem songliao_printed_partition :
    (0.29 + 0.16 + 0.19 : ℚ) = 0.64 ∧
    (100 - (41.02 + 25.06 + 28.92) : ℚ) = 5 ∧
    (100 * 0.29 / 0.64 : ℚ) = 45.3125 := by norm_num

/-- Even the upper rounding endpoints of all three published shares cannot
account for an exhaustive gas/aqueous/solid inventory. -/
theorem songliao_shares_exclude_closure (gas aqueous solid : ℚ)
    (hg : gas ≤ 41.025) (ha : aqueous ≤ 25.065) (hs : solid ≤ 28.925) :
    gas + aqueous + solid < 100 := by linarith

/-- Chapter 2, Table 2.1, p. 67. Each accessible primary-mineral volume is
in m³ and each reaction fraction is in [0,1]. Carbon that can be fixed in
this anorthite/illite assemblage cannot exceed its tabulated potential in kg. -/
theorem two_mineral_trapping_capacity (anorthite illite reactedA reactedI : ℚ)
    (hA : 0 ≤ anorthite) (hI : 0 ≤ illite)
    (rA : 0 ≤ reactedA ∧ reactedA ≤ 1) (rI : 0 ≤ reactedI ∧ reactedI ≤ 1) :
    let carbon := 436.4 * anorthite * reactedA + 78.42 * illite * reactedI
    0 ≤ carbon ∧ carbon ≤ 436.4 * anorthite + 78.42 * illite := by
  dsimp
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) rA.1) (mul_nonneg (by positivity) rI.1)
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr rA.2), mul_nonneg hI (sub_nonneg.mpr rI.2)]

/-- Fig. 3.4 and §3.3.3, p. 118, give nominal pore-fraction changes
+0.005 in fractures and -0.004 in the matrix per 10 kyr. Treat the printed
approximations as nominal inputs to a two-support calculation at fixed
positive bulk volume. An areal fraction alone need not be a volume weight. -/
theorem fracture_matrix_net_opening (fractureBulk matrixBulk : ℚ)
    (f : 0 ≤ fractureBulk) (m : 0 < matrixBulk) :
    0 < 0.005 * fractureBulk - 0.004 * matrixBulk ↔
      (4 / 9 : ℚ) < fractureBulk / (fractureBulk + matrixBulk) := by
  rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos f m)]
  constructor <;> intro h <;> linarith

/-- Chapter 5 §5.3.7, Eq. (5.6), pp. 248–249. Bulk inventory, not
concentration, is the conserved extensive quantity. Net boundary flux is
positive into the control volume. An unchanged concentration yields the
printed rate equality at fixed water inventory. -/
theorem sulfate_stationary_rate (water concentration duration netMineral netIn reduced : ℚ)
    (dt : 0 < duration)
    (balance : water * concentration = water * concentration +
      duration * (netMineral + netIn - reduced)) :
    reduced = netMineral + netIn := by
  have h : duration * (netMineral + netIn - reduced) = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt dt)
  linarith

/-- Ch. 6, Eqs. (6.13)–(6.18), pp. 325–326. The physical right boundary is
fixed at x=L. If s is the accumulated displacement in (6.14), the moving
coordinate of that boundary is L-s, and imposing data there reproduces the
physical boundary value. At s>0, the point ξ=L lies outside the interval. -/
theorem sagd_fixed_boundary_pullback (temperature : ℝ → ℝ) (L s reservoir : ℝ)
    (advancing : 0 < s) (inside : s < L) (far : temperature L = reservoir) :
    let moving := fun ξ => temperature (ξ+s)
    moving (L-s) = reservoir ∧ 0 < L-s ∧ L-s < L ∧ L < L+s := by
  dsimp
  rw [sub_add_cancel]
  exact ⟨far, sub_pos.mpr inside, by linarith, by linarith⟩

/-- At t=0 the initial condition and hot boundary in (6.13) cannot both be
imposed pointwise at their common corner for distinct temperatures. A model
can prescribe the boundary for t>0 and the initial data on the interior. -/
theorem sagd_incompatible_closed_corner (T : ℝ → ℝ → ℝ) (left steam reservoir : ℝ)
    (hot : reservoir < steam) (initial : ∀ x, T x 0 = reservoir) :
    T left 0 ≠ steam := by rw [initial]; exact ne_of_lt hot

/-- Chapter 7, Table 7.2, p. 358. Conservative mixing with mass fraction f
of leaking brine (on water-solvent mass), before sorption or reaction.
The endmembers have identical H₃AsO₃ molality but different Pb²⁺ molality. -/
theorem groundwater_conservative_mixing (f : ℚ) (brinePresent : 0 < f) (bounded : f ≤ 1) :
    let mix := fun (ground brine : ℚ) => (1-f)*ground + f*brine
    mix 0.0000000233 0.0000000233 = 0.0000000233 ∧
    0.00000000157 < mix 0.00000000157 0.000000178 ∧
    mix 0.00000000157 0.000000178 ≤ 0.000000178 := by
  dsimp
  constructor
  · ring
  · constructor <;> linarith

/-- Chapter 8, Eq. (8.4), p. 419. Steady one-dimensional layered barrier
with piecewise constant effective diffusivities, fixed end concentrations,
no internal sources, shared interfacial concentration and flux. Eliminating
the unknown interface value gives the resistance-in-series flux. -/
theorem barrier_steady_flux (left face right dA dB widthA widthB flux : ℝ)
    (hA : 0 < dA) (hB : 0 < dB) (wA : 0 < widthA) (wB : 0 < widthB)
    (fickA : flux * widthA = dA * (left - face))
    (fickB : flux * widthB = dB * (face - right)) :
    flux = (left - right) / (widthA / dA + widthB / dB) := by
  apply (eq_div_iff (ne_of_gt (add_pos (div_pos wA hA) (div_pos wB hB)))).2
  calc
    _ = (flux * widthA) / dA + (flux * widthB) / dB := by ring
    _ = left - right := by
      rw [fickA, fickB]
      field_simp [ne_of_gt hA, ne_of_gt hB]
      ring

/-- Table 9.18, p. 473, lists medians, in mg N/L, for two specified sand
gradings. Signed errors here are simulation minus measured effluent. -/
theorem wetland_effluent_median_errors :
    ((0.01 - 0.15 : ℚ) = -0.14 ∧ (41.1 - 38.5 : ℚ) = 2.6) ∧
    ((0.16 - 1.20 : ℚ) = -1.04 ∧ (63.0 - 50.0 : ℚ) = 13) := by norm_num

/-- Chapter 10, §10.3.1 and §10.5. Two equal-volume subcells, same maximum
and half-saturation parameter. Cross-multiplying the local and mean-field
Monod laws yields an exact positive bias proportional to squared heterogeneity. -/
theorem monod_upscaling_defect (v k x y : ℝ) (hv : 0 < v) (hk : 0 < k)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (heterogeneous : x ≠ y) :
    let coarse := v*(x+y)/(2*k+x+y)
    let exactMean := (v*x/(k+x) + v*y/(k+y))/2
    coarse - exactMean = v*k*(x-y)^2 / (2*(2*k+x+y)*(k+x)*(k+y)) ∧
      exactMean < coarse := by
  dsimp
  have sumPos : 0 < 2*k+x+y := by linarith
  have xPos := add_pos_of_pos_of_nonneg hk hx
  have yPos := add_pos_of_pos_of_nonneg hk hy
  have identity :
      v*(x+y)/(2*k+x+y) - (v*x/(k+x) + v*y/(k+y))/2 =
        v*k*(x-y)^2 / (2*(2*k+x+y)*(k+x)*(k+y)) := by
    field_simp [ne_of_gt sumPos, ne_of_gt xPos, ne_of_gt yPos]
    ring
  refine ⟨identity, sub_pos.mp ?_⟩
  rw [identity]
  exact div_pos (mul_pos (mul_pos hv hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr heterogeneous)))
    (by positivity)

#print axioms songliao_printed_partition
#print axioms songliao_shares_exclude_closure
#print axioms two_mineral_trapping_capacity
#print axioms fracture_matrix_net_opening
#print axioms sulfate_stationary_rate
#print axioms sagd_fixed_boundary_pullback
#print axioms sagd_incompatible_closed_corner
#print axioms groundwater_conservative_mixing
#print axioms barrier_steady_flux
#print axioms wetland_effluent_median_errors
#print axioms monod_upscaling_defect

end GeoLean.Geochemistry.XiaoTransportChapters
