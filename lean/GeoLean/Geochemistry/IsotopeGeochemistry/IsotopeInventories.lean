import GeoLean.Geochemistry.IsotopeGeochemistry.ExchangeEquilibrium
import GeoLean.Dynamics.FirstOrderBalance

/-!
Carbon and sulfur isotope inventories under first-order kinetics or two-species exchange
equilibrium.
-/

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

open Set

/-- In a closed isothermal pool, generation of each product carbon isotope is
fed solely by first-order loss of the corresponding precursor isotope. Integrated
product inventories start at zero. This is the Rayleigh-model calculation on
pp. 414–415 (Fig. 17) of Xiao (2001), on a one-carbon retained-product basis. -/
theorem petroleum_cumulative_isotope_ratio
    (light heavy : ℝ → ℝ) {initialL initialH kL kH T t : ℝ}
    (lightPos : 0 < initialL) (heavyPos : 0 < initialH)
    (lk : 0 < kL) (hk : 0 < kH) (timePos : 0 < t) (timeIn : t ≤ T)
    (l0 : light 0 = 0) (h0 : heavy 0 = 0)
    (lc : ContinuousOn light (Icc 0 T)) (hc : ContinuousOn heavy (Icc 0 T))
    (lgen : ∀ u ∈ Ico 0 T, HasDerivWithinAt light
      (kL * (initialL - light u)) (Ici u) u)
    (hgen : ∀ u ∈ Ico 0 T, HasDerivWithinAt heavy
      (kH * (initialH - heavy u)) (Ici u) u) :
    0 < light t ∧ heavy t / light t =
      (initialH / initialL) * ((1 - Real.exp (-(kH * t))) /
        (1 - Real.exp (-(kL * t)))) := by
  have integrated (p : ℝ → ℝ) (initial k : ℝ) (kp : 0 < k)
      (p0 : p 0 = 0) (pc : ContinuousOn p (Icc 0 T))
      (production : ∀ u ∈ Ico 0 T, HasDerivWithinAt p (k * (initial - p u)) (Ici u) u) :
      p t = initial * (1 - Real.exp (-(k * t))) := by
    have differential (u : ℝ) (hu : u ∈ Ico 0 T) :
        HasDerivWithinAt p (-k * p u + k * initial) (Ici u) u := by
      convert production u hu using 1
      ring
    have solved := GeoLean.Dynamics.FirstOrderBalance.affine_solution p k (k * initial) T
      kp.ne' p0 pc differential t ⟨timePos.le, timeIn⟩
    simpa [mul_div_cancel_left₀, kp.ne'] using solved
  have lconverted : 0 < 1 - Real.exp (-(kL * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos lk timePos)))
  rw [integrated light initialL kL lk l0 lc lgen, integrated heavy initialH kH hk h0 hc hgen]
  constructor
  · exact mul_pos lightPos lconverted
  · field_simp [lightPos.ne', lconverted.ne']

/-- Transient extension of Tanaka et al., Eqs. 8–9. In a spatially mixed,
initially empty atmospheric aerosol box with constant light and heavy production,
common nonfractionating linear removal makes the entire time-dependent loading
factor cancel in the isotope ratio at every positive observation time. -/
theorem sulfur_empty_box_source_ratio
    (aerosolL aerosolH : ℝ → ℝ) {sourceL sourceH removal T t : ℝ}
    (positiveL : 0 < sourceL) (positiveH : 0 < sourceH) (rem : 0 < removal)
    (timePos : 0 < t) (timeIn : t ≤ T)
    (l0 : aerosolL 0 = 0) (h0 : aerosolH 0 = 0)
    (lc : ContinuousOn aerosolL (Icc 0 T)) (hc : ContinuousOn aerosolH (Icc 0 T))
    (lbal : ∀ u ∈ Ico 0 T, HasDerivWithinAt aerosolL
      (-removal * aerosolL u + sourceL) (Ici u) u)
    (hbal : ∀ u ∈ Ico 0 T, HasDerivWithinAt aerosolH
      (-removal * aerosolH u + sourceH) (Ici u) u) :
    0 < aerosolL t ∧ aerosolH t / aerosolL t = sourceH / sourceL := by
  have times : t ∈ Icc 0 T := ⟨timePos.le, timeIn⟩
  rw [GeoLean.Dynamics.FirstOrderBalance.affine_solution aerosolL removal sourceL T
      rem.ne' l0 lc lbal t times,
    GeoLean.Dynamics.FirstOrderBalance.affine_solution aerosolH removal sourceH T
      rem.ne' h0 hc hbal t times]
  have loaded : 0 < 1 - Real.exp (-(removal * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos rem timePos)))
  constructor
  · exact mul_pos (div_pos positiveL rem) loaded
  · field_simp [positiveL.ne', rem.ne', loaded.ne']

/-- Thiagarajan et al. (2020), ideal two-species exchange at one temperature.
On a closed carbon inventory the conserved total ¹³C and each species' retained
¹²C determine both heavy inventories once the exchange equilibrium is specified.
The partition functions and light inventories must use matched standards. -/
theorem gas_equilibrium_heavy_inventories {hA hB lA lB total qA qB thermal : ℝ}
    (la : 0 < lA) (lb : 0 < lB) (ha : 0 < hA) (hb : 0 < hB)
    (qa : 0 < qA) (qb : 0 < qB) (temp : 0 < thermal)
    (inventory : hA + hB = total)
    (exchange : thermal * Real.log ((hA / lA) / qA) =
      thermal * Real.log ((hB / lB) / qB)) :
    hA = total * (qA * lA) / (qA * lA + qB * lB) ∧
    hB = total * (qB * lB) / (qA * lA + qB * lB) := by
  have partition := GeoLean.Geochemistry.StableIsotopeFractionation.exchange_fractionation
    temp (div_pos ha la) (div_pos hb lb) qa qb exchange
  have cross : hA * (qB * lB) = hB * (qA * lA) := by
    field_simp [la.ne', lb.ne', hb.ne', qb.ne'] at partition
    linear_combination partition
  have denom := add_pos (mul_pos qa la) (mul_pos qb lb)
  constructor
  · apply (eq_div_iff denom.ne').mpr
    linear_combination cross + qA * lA * inventory
  · apply (eq_div_iff denom.ne').mpr
    linear_combination -cross + qB * lB * inventory

#print axioms petroleum_cumulative_isotope_ratio

#print axioms sulfur_empty_box_source_ratio
#print axioms gas_equilibrium_heavy_inventories

end GeoLean.Geochemistry.XiaoMolecularDerivations

namespace GeoLean.Geochemistry.IsotopeGeochemistry.IsotopeInventories

alias petroleum_cumulative_isotope_ratio :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.petroleum_cumulative_isotope_ratio
alias sulfur_empty_box_source_ratio :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.sulfur_empty_box_source_ratio
alias gas_equilibrium_heavy_inventories :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.gas_equilibrium_heavy_inventories

end GeoLean.Geochemistry.IsotopeGeochemistry.IsotopeInventories
