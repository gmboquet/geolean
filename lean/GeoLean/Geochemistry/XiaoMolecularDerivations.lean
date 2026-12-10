import GeoLean.Geochemistry.MolecularKinetics
import GeoLean.Geochemistry.StableIsotopeFractionation
import GeoLean.General.E2EReservoirProjection

/-! Conditional molecular results for the Xiao publication corpus. Each balance is on
a specified inventory basis. Electronic energies, molecular partition functions and
instrument readings enter only at the points indicated in the individual statements. -/

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

open Set
open GeoLean.Geochemistry.MolecularKinetics.Xiao (pentacoordinateWavenumbers)

/-- Kubicki et al., Table 1. On internal mass-weighted normal coordinates, a stationary
Taylor expansion with an independently bounded remainder implies strict increase away
from the origin. The lower stiffness bound uses the smallest printed mode, 154 cm⁻¹.
The caller supplies the region, mode identification and bound on its anharmonic error. -/
theorem pentacoordinate_energy_rises
    (energy : (Fin pentacoordinateWavenumbers.length → ℝ) → ℝ)
    (displacement : Fin pentacoordinateWavenumbers.length → ℝ)
    (conversion : ℝ) (hc : 0 < conversion) (nonzero : displacement ≠ 0)
    (remainder : ℝ)
    (taylor : energy displacement = energy 0 +
      (∑ i, (conversion * (pentacoordinateWavenumbers.get i : ℝ))^2 * displacement i^2) / 2 +
        remainder)
    (bound : |remainder| ≤ (conversion * 154)^2 * (∑ i, displacement i^2) / 4) :
    energy 0 < energy displacement := by
  have minMode : ∀ i : Fin pentacoordinateWavenumbers.length,
      154 ≤ pentacoordinateWavenumbers.get i := by decide
  have modeBound (i : Fin pentacoordinateWavenumbers.length) :
      (conversion * 154)^2 ≤ (conversion * (pentacoordinateWavenumbers.get i : ℝ))^2 := by
    have hi : (154 : ℝ) ≤ (pentacoordinateWavenumbers.get i : ℝ) := by
      exact_mod_cast minMode i
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi hc.le) 2
  have sumBound : (conversion * 154)^2 * (∑ i, displacement i^2) ≤
      ∑ i, (conversion * (pentacoordinateWavenumbers.get i : ℝ))^2 * displacement i^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (modeBound i) (sq_nonneg _)
  have witness : ∃ i, displacement i ≠ 0 := by
    by_contra! h
    exact nonzero (funext h)
  obtain ⟨i, hi⟩ := witness
  have positiveSum : 0 < ∑ j, displacement j^2 :=
    (sq_pos_of_ne_zero hi).trans_le
      (Finset.single_le_sum (fun j _ => sq_nonneg (displacement j)) (Finset.mem_univ i))
  have stiffness : 0 < (conversion * 154)^2 := by positivity
  linarith [(abs_le.mp bound).1, mul_pos stiffness positiveSum]

/-- Felipe et al., pp. 487–488, Eqs. 4–11. Rate is passage across a nonrecrossing
dividing surface. Partition densities have the same volume normalization as the
concentrations. The translational-mode flux is Eq. 10. No initial-value problem is
needed to infer this bimolecular rate coefficient at fixed positive temperature. -/
theorem orbital_rate_from_transition_flux
    {x z complex rate flux frequency qX qZ qStable qTrans thermal planck barrier : ℝ}
    (hx : 0 < x) (hz : 0 < z) (_qXpos : 0 < qX) (_qZpos : 0 < qZ)
    (_thermalPos : 0 < thermal) (_planckPos : 0 < planck)
    (massAction : flux = rate * (x * z))
    (crossing : flux = frequency * complex)
    (equilibrium : complex = (x * z) * ((qStable * qTrans) / (qX * qZ)) *
      Real.exp (-barrier / thermal))
    (translationalFlux : frequency * qTrans = thermal / planck) :
    rate = (thermal / planck) * (qStable / (qX * qZ)) * Real.exp (-barrier / thermal) := by
  apply mul_right_cancel₀ (mul_pos hx hz).ne'
  calc
    rate * (x * z) = frequency * complex := massAction.symm.trans crossing
    _ = (frequency * qTrans) * (qStable / (qX * qZ)) * Real.exp (-barrier / thermal) *
        (x * z) := by rw [equilibrium]; ring
    _ = _ := by rw [translationalFlux]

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
    have solved := GeoLean.E2EReservoirProjection.affine_solution p k (k * initial) T
      kp.ne' p0 pc differential t ⟨timePos.le, timeIn⟩
    simpa [mul_div_cancel_left₀, kp.ne'] using solved
  have lconverted : 0 < 1 - Real.exp (-(kL * t)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos lk timePos)))
  rw [integrated light initialL kL lk l0 lc lgen, integrated heavy initialH kH hk h0 hc hgen]
  constructor
  · exact mul_pos lightPos lconverted
  · field_simp [lightPos.ne', lconverted.ne']

/-- Xiao and Lasaga (1994), Table 17 (p. 5396), 20 °C column. Assuming the
two computed path ratios also hold for the path fluxes in solution, the observed
H/D ratio identifies the neutral share of the D flux by additive mass balance. -/
theorem acid_silicate_neutral_share {neutralD acidD neutralH acidH : ℝ}
    (_neutral : 0 ≤ neutralD) (_acid : 0 ≤ acidD) (total : 0 < neutralD + acidD)
    (waterRatio : neutralH = 5.81 * neutralD) (acidRatio : acidH = 0.76 * acidD)
    (observed : neutralH + acidH = 1.26 * (neutralD + acidD)) :
    neutralD / (neutralD + acidD) = 10 / 101 := by
  apply (div_eq_iff total.ne').mpr
  linarith

/-- The acid branch in Table 17 at 50, 60 and 70 °C. These simultaneous
bounds cover every displayed factor rounded to its last digit. The displayed
H/D ratios do not equal the product of the three displayed factor rows. -/
theorem acid_silicate_high_temperature_factors
    {vibrational activation tunneling reported : ℝ}
    (v : 1.065 ≤ vibrational) (a : 1.715 ≤ activation)
    (tunnel : 0.995 ≤ tunneling) (r : reported ≤ 0.785) :
    reported + 1 < vibrational * activation * tunneling := by
  have lower := mul_le_mul v a (by norm_num) (by linarith)
  have vpos : 0 ≤ vibrational := by linarith
  have apos : 0 ≤ activation := by linarith
  have bound := mul_le_mul lower tunnel (by norm_num) (mul_nonneg vpos apos)
  linarith

/-- Even allowing the additional common imaginary-frequency ratio in Eq. 14,
the two columns cannot both hold for a fixed pair of isotopologues. Low and
high products refer to 20 °C and 50 °C. All six factors and both reported KIEs
may vary by half a unit in their last printed decimal place. -/
theorem acid_table17_no_common_frequency_factor
    {v20 e20 t20 r20 v50 e50 t50 r50 : ℝ}
    (vLo : v20 ∈ Icc 1.085 1.095) (eLo : e20 ∈ Icc 0.695 0.705)
    (tLo : t20 ∈ Icc 0.995 1.005) (rLo : 0.755 ≤ r20)
    (vHi : 1.075 ≤ v50) (eHi : 1.715 ≤ e50) (tHi : 0.995 ≤ t50)
    (rHi : r50 ≤ 0.775) :
    ¬ ∃ f : ℝ, 0 < f ∧ r20 = f * v20 * e20 * t20 ∧ r50 = f * v50 * e50 * t50 := by
  rintro ⟨f, fp, h20, h50⟩
  have vloPos : 0 ≤ v20 := le_trans (by norm_num) vLo.1
  have eloPos : 0 ≤ e20 := le_trans (by norm_num) eLo.1
  have tloPos : 0 ≤ t20 := le_trans (by norm_num) tLo.1
  by_cases small : f ≤ 0.5
  · have b1 := mul_le_mul small vLo.2 vloPos (by norm_num)
    have b2 := mul_le_mul b1 eLo.2 eloPos (by norm_num)
    have b3 := mul_le_mul b2 tLo.2 tloPos (by norm_num)
    linarith
  · have vhiPos : 0 ≤ v50 := by linarith
    have ehiPos : 0 ≤ e50 := by linarith
    have b1 := mul_le_mul (le_of_lt (lt_of_not_ge small)) vHi (by norm_num) fp.le
    have b2 := mul_le_mul b1 eHi (by norm_num) (mul_nonneg fp.le vhiPos)
    have b3 := mul_le_mul b2 tHi (by norm_num) (mul_nonneg (mul_nonneg fp.le vhiPos) ehiPos)
    linarith

/-- A regenerative site undergoing two serial, irreversible first-order steps
has one unit of site inventory and equal flux through the two steps at steady
state. This gives an alternative observation model for Xiao and Lasaga (1996)
p. 2293. Its throughput depends on the absolute rates of both steps. -/
theorem quartz_serial_throughput {first second available intermediate flux : ℝ}
    (k1 : 0 < first) (k2 : 0 < second)
    (inventory : available + intermediate = 1)
    (formation : flux = first * available) (cleavage : flux = second * intermediate) :
    flux = first * second / (first + second) := by
  apply (eq_div_iff (add_pos k1 k2).ne').mpr
  linear_combination first * cleavage + second * formation +
    first * second * inventory

/-- Table 6, 20 °C: use the printed elementary H/D ratios 1.25 and 0.90
with both reference D step rates normalized to one. In this admissible example
the throughput ratio differs from the product of the elementary isotope effects. -/
theorem quartz_table6_serial_counterexample {h d readyH middleH readyD middleD : ℝ}
    (inventoryH : readyH + middleH = 1) (inventoryD : readyD + middleD = 1)
    (h1 : h = 1.25 * readyH) (h2 : h = 0.90 * middleH)
    (d1 : d = 1 * readyD) (d2 : d = 1 * middleD) :
    h / d = 45 / 43 ∧ h / d < 1.12 := by
  rw [quartz_serial_throughput (by norm_num) (by norm_num) inventoryH h1 h2,
    quartz_serial_throughput (by norm_num) (by norm_num) inventoryD d1 d2]
  norm_num

/-- Both steady inventories in the counterexample exist with positive populations,
normalized D rates and the two reported H/D ratios. -/
theorem quartz_table6_serial_witness :
    ∃ readyH middleH readyD middleD h d : ℝ,
      0 < readyH ∧ 0 < middleH ∧ 0 < readyD ∧ 0 < middleD ∧
      readyH + middleH = 1 ∧ readyD + middleD = 1 ∧
      h = 1.25 * readyH ∧ h = 0.90 * middleH ∧ d = readyD ∧ d = middleD ∧
      h / d = 45 / 43 ∧ h / d < 1.12 := by
  exact ⟨18/43, 25/43, 1/2, 1/2, 45/86, 1/2, by norm_num⟩

/-- Table 2 of Wei et al. (2012), p. 61, in printed sample order, ppm per mass
of oil. Columns are (low-volatility sum, total). Uncertain TSR designations
do not belong to either conventional comparison group. -/
private def unaltered : List (ℕ × ℕ) :=
  [(16,98), (14,71), (7,41), (22,120), (16,82), (0,0), (0,0), (2,4), (2,4),
   (0,2), (14,35), (17,49), (14,29), (27,44)]
private def altered : List (ℕ × ℕ) :=
  [(60,237), (58,241), (43,180), (296,1527), (149,739), (685,1745), (203,300),
   (166,222), (199,312)]
private def uncertain : List (ℕ × ℕ) := [(61,334), (41,195), (0,5), (83,241), (20,58)]

theorem thiadiamondoid_table2 :
    (∀ p ∈ unaltered, p.1 ≤ 27 ∧ p.2 ≤ 120) ∧
    (∀ p ∈ altered, 43 ≤ p.1 ∧ 180 ≤ p.2) ∧
    (uncertain.filter (fun p => decide (30 < p.1 ∧ 150 < p.2))).length = 3 := by
  decide

/-- Sulfur inventory for the retained proxy, in moles of sulfur atoms, on one
control mass. Converting a sulfate-S consumption extent to destruction-corrected
proxy production requires an independently calibrated sulfur yield. The amount
lost/exported and the initial non-TSR background are both explicit. -/
theorem thiadiamondoid_sulfur_budget {initial measured loss other extent : ℝ}
    (otherNonnegative : 0 ≤ other) (lossNonnegative : 0 ≤ loss)
    (sulfurBalance : initial + extent = measured + loss + other) :
    measured - initial ≤ extent := by linarith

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
  rw [GeoLean.E2EReservoirProjection.affine_solution aerosolL removal sourceL T
      rem.ne' l0 lc lbal t times,
    GeoLean.E2EReservoirProjection.affine_solution aerosolH removal sourceH T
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

#print axioms pentacoordinate_energy_rises
#print axioms orbital_rate_from_transition_flux
#print axioms petroleum_cumulative_isotope_ratio
#print axioms acid_silicate_neutral_share
#print axioms acid_silicate_high_temperature_factors
#print axioms acid_table17_no_common_frequency_factor
#print axioms quartz_serial_throughput
#print axioms quartz_table6_serial_counterexample
#print axioms quartz_table6_serial_witness
#print axioms thiadiamondoid_table2
#print axioms thiadiamondoid_sulfur_budget
#print axioms sulfur_empty_box_source_ratio
#print axioms gas_equilibrium_heavy_inventories

end GeoLean.Geochemistry.XiaoMolecularDerivations
