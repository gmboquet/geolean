import GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-! # Continuous beds and static freshwater interfaces

The Darcy tests use a unit-thickness rectangular cross-section, one imposed
pressure drop in each experiment, sealed transverse faces and common viscosity.
The freshwater calculation is hydrostatic, without pumping or mixing.
-/

namespace GeoLean.Geochemistry.ReactiveTransport.LayeredFlow

open GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-- In the parallel experiment the two beds share a gradient. In the
series experiment the velocity is continuous at their interface and
the two pressure drops add. The pressure and viscosity scale cancels.
Zero-thickness limits are included. -/
theorem darcy_layers {f a force grainX mudX vel dropG dropM kx kz : ℚ}
    (drive : 0 < force) (grain : 1 ≤ a ∧ a ≤ 1000) (mud : 0 ≤ f ∧ f ≤ 1)
    (hgrain : grainX = (1-f) * force)
    (hmud : mudX = f * force / 100000)
    (xout : kx * force = grainX + mudX)
    (vgrain : dropG = (1-f) * a * vel)
    (vmud : dropM = f * 100000 * vel)
    (series : dropG + dropM = force)
    (zout : vel = kz * force) :
    kx = 1-f + f/100000 ∧ 1/kz = (1-f)*a + 100000*f ∧ kx/kz ≤ 26000 := by
  have x : kx = 1-f + f/100000 := by
    apply mul_right_cancel₀ drive.ne'
    linarith
  have u : 1 = ((1-f)*a + 100000*f)*kz := by
    apply mul_right_cancel₀ drive.ne'
    rw [vgrain, vmud, zout] at series
    linarith
  have ne : kz ≠ 0 := by intro e; rw [e, mul_zero] at u; norm_num at u
  have z := (div_eq_iff ne).mpr u
  exact ⟨x,z,tengiz_layer_bound mud grain x z⟩

/-- All four Tengiz Fig. 18B continuous-bed endpoints are at least
90,740 before a one-point allowance on the log axis. Even a factor
1.09 exceeds the pixel factor. Preserve an additional additive error
budget for a numerical solution approximating the exact layer ratio. -/
theorem endpoint_gap {exactRatio computed reading : ℚ}
    (bound : exactRatio ≤ 26000) (error : |computed - exactRatio| ≤ 100)
    (axis : 90740 ≤ 1.09 * reading) :
    57000 < reading - computed := by
  linarith [(abs_le.mp error).2]

/-- Test freshwater and marine columns against a depth bracket rather than
a central digitized isochlor. Surface pressure and gravity are common. -/
theorem bracketed_head {p₀ p g salt head depth lo hi : ℚ}
    (gravity : 0 < g) (range : 1025 ≤ salt ∧ salt ≤ 1026)
    (bracket : 0 ≤ lo ∧ lo ≤ depth ∧ depth ≤ hi)
    (fresh : p = p₀ + 1000*g*(head+depth))
    (marine : p = p₀ + salt*g*depth) :
    0.025 * lo ≤ head ∧ head ≤ 0.026 * hi := by
  have h : 1000*head = (salt - 1000)*depth := by
    apply mul_left_cancel₀ gravity.ne'
    linarith
  have d := bracket.1.trans bracket.2.1
  constructor
  · linarith [mul_le_mul_of_nonneg_right range.1 d, bracket.2.1]
  · linarith [mul_le_mul_of_nonneg_right range.2 d, bracket.2.2]

end GeoLean.Geochemistry.ReactiveTransport.LayeredFlow
