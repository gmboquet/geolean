import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Transition-state rates from a common saddle or a nonrecrossing dividing surface. Barrier and
thermal energy use the same units.
-/

namespace GeoLean.Geochemistry.MolecularKinetics

/-- Elementary transition-state rate at the supplied activation free energy.
    The prefactor includes the transmission coefficient when one is used. -/
noncomputable def transitionRate (prefactor thermalEnergy barrier : ℝ) : ℝ :=
  prefactor * Real.exp (-barrier / thermalEnergy)

theorem transitionRate_pos {prefactor thermalEnergy barrier : ℝ}
    (positive : 0 < prefactor) :
    0 < transitionRate prefactor thermalEnergy barrier :=
  mul_pos positive (Real.exp_pos _)

theorem transitionRate_lt_of_barrier_lt {prefactor thermalEnergy lower higher : ℝ}
    (positivePrefactor : 0 < prefactor) (positiveThermalEnergy : 0 < thermalEnergy)
    (ordered : lower < higher) :
    transitionRate prefactor thermalEnergy higher < transitionRate prefactor thermalEnergy lower := by
  unfold transitionRate
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg ordered) positiveThermalEnergy))
    positivePrefactor

/-- With a common saddle and prefactor, the reversal work is the energy
    difference between the product and reactant in the given standard state. -/
theorem common_saddle_detailed_balance (prefactor : ℝ) {thermalEnergy : ℝ}
    (nonzero : thermalEnergy ≠ 0) (reactant saddle product : ℝ) :
    transitionRate prefactor thermalEnergy (saddle - reactant) =
      transitionRate prefactor thermalEnergy (saddle - product) *
        Real.exp (-(product - reactant) / thermalEnergy) := by
  unfold transitionRate
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

#print axioms transitionRate_pos
#print axioms transitionRate_lt_of_barrier_lt
#print axioms common_saddle_detailed_balance

end GeoLean.Geochemistry.MolecularKinetics

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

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

#print axioms orbital_rate_from_transition_flux

end GeoLean.Geochemistry.XiaoMolecularDerivations

namespace GeoLean.Geochemistry.MolecularKinetics

/-- Propagate simultaneous barrier and prefactor uncertainty without assuming
independence. At a common positive thermal energy, the factor multiplying a
reference rate is a prefactor ratio times a Boltzmann factor. -/
theorem transition_rate_ratio_enclosure
    {A B thermal reference actual lower upper radius : ℝ}
    (_base : 0 < A) (temp : 0 < thermal) (positive : 0 ≤ lower)
    (small : lower ≤ B / A) (large : B / A ≤ upper)
    (error : |actual - reference| ≤ radius) :
    let factor := transitionRate B thermal actual / transitionRate A thermal reference
    lower * Real.exp (-radius / thermal) ≤ factor ∧
      factor ≤ upper * Real.exp (radius / thermal) := by
  have decompose : transitionRate B thermal actual / transitionRate A thermal reference =
      (B / A) * Real.exp ((reference - actual) / thermal) := by
    unfold transitionRate
    rw [show (reference - actual) / thermal = -actual / thermal - -reference / thermal by ring,
      Real.exp_sub, div_mul_div_comm]
  obtain ⟨e1,e2⟩ := abs_le.mp error
  dsimp only
  rw [decompose]
  constructor
  · exact mul_le_mul small (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith) temp.le)) (Real.exp_pos _).le (positive.trans small)
  · exact mul_le_mul large (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (by linarith) temp.le)) (Real.exp_pos _).le (positive.trans (small.trans large))

/-- Ch. 14, Table 3. Endpoint rounding for the MT predictions at 293 and
298 K, linear interpolation to 296 K and the Saueressig et al. two-sigma
range together give this lower bound on the discrepancy in per mille. -/
theorem methane_oh_interpolation_gap {low high laboratory : ℝ}
    (at293 : |low - 5| ≤ 0.05) (at298 : |high - 5| ≤ 0.05)
    (at296 : |laboratory - 1.0039| ≤ 0.0004) :
    0.65 ≤ ((298-296) * low + (296-293) * high) / (298-293) -
      1000 * (laboratory - 1) := by
  linarith [(abs_le.mp at293).1, (abs_le.mp at298).1, (abs_le.mp at296).2]

/-- The same two-point test gives a necessary size of the quadratic term
for a smooth interpolation with a constant second derivative. The parameter
c is half that derivative, expressed in per mille per kelvin squared. -/
theorem methane_oh_curvature_required {low high laboratory c : ℝ}
    (at293 : |low - 5| ≤ 0.05) (at298 : |high - 5| ≤ 0.05)
    (at296 : |laboratory - 1.0039| ≤ 0.0004)
    (matchAt296 : 1000 * (laboratory - 1) =
      (2 * low + 3 * high) / 5 + c * (296 - 293) * (296 - 298)) :
    13 / 120 ≤ c := by
  linarith [methane_oh_interpolation_gap at293 at298 at296]

/-- Kubicki, Xiao and Lasaga (1993), p. 3852. Apply the two displayed
definitions to the same partition-function ratio, with one common
temperature-independent prefactor (including degeneracies) and an
activation energy in kelvin. All reported K and k values permit independent
rounding in their last digit. The small observed growth bounds E₀/k_B. -/
theorem printed_silicon_rate_bound {k₃ k₅ K₃ K₅ A E : ℝ}
    (low₃ : 7.75e-8 ≤ k₃) (high₅ : k₅ ≤ 6.85e-4)
    (highK₃ : K₃ ≤ 7.85e-12) (lowK₅ : 4.05e-8 ≤ K₅)
    (positive : 0 < K₃)
    (first : k₃ = A*300*K₃*Real.exp (-E/300))
    (second : k₅ = A*500*K₅*Real.exp (-E/500)) :
    E < 21 := by
  have growth : k₃ * (500*K₅) * Real.exp (E/750) = k₅ * (300*K₃) := by
    rw [first,second]
    calc
      _ = A*300*K₃*(500*K₅)*(Real.exp (-E/300) * Real.exp (E/750)) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -E/300 + E/750 = -E/500 by ring]
        ring
  by_contra! bad
  have ratio : 1.028 ≤ Real.exp (E/750) := by linarith [Real.add_one_le_exp (E/750)]
  have lower : 7.75e-8 * (500 * 4.05e-8) * 1.028 ≤ k₃ * (500*K₅) * Real.exp (E/750) := by
    have : 0 ≤ k₃ := by linarith
    have : 0 ≤ K₅ := by linarith
    gcongr
  have upper : k₅ * (300*K₃) ≤ 6.85e-4 * (300 * 7.85e-12) := by
    apply le_trans (mul_le_mul_of_nonneg_right high₅ (by positivity : 0 ≤ 300*K₃))
    gcongr
  linarith

/-- At 300 K, even a conservative 21 K upper bound on the reduced
activation energy forces a very small frequency prefactor A in s⁻¹ K⁻¹.
In particular this excludes k_B/h times a unit degeneracy ratio. -/
theorem printed_silicon_prefactor_bound {k₃ K₃ A E : ℝ}
    (upper : k₃ ≤ 7.85e-8) (lower : 7.75e-12 ≤ K₃) (small : E < 21)
    (rate : k₃ = A*300*K₃*Real.exp (-E/300)) :
    A < 37 := by
  by_contra! bad
  have factor : 0.93 ≤ Real.exp (-E/300) := by linarith [Real.add_one_le_exp (-E/300)]
  have estimate : 37*300*7.75e-12*0.93 ≤ A*300*K₃*Real.exp (-E/300) := by
    have : 0 ≤ A := by linarith
    have : 0 ≤ K₃ := by linarith
    gcongr
  linarith

#print axioms printed_silicon_rate_bound
#print axioms printed_silicon_prefactor_bound
#print axioms transition_rate_ratio_enclosure
#print axioms methane_oh_interpolation_gap
#print axioms methane_oh_curvature_required

end GeoLean.Geochemistry.MolecularKinetics

/-! Molecular partition functions, transition paths and chamber observations. Felipe, Xiao and Kubicki, chapter 14. -/
namespace GeoLean.Geochemistry.MolecularKinetics.TransitionStateTheory

open MeasureTheory

/-- Eq. 1 for a reversible elementary reaction in one well-mixed phase.
At a stationary composition the forward and reverse fluxes balance. -/
theorem stationary_quotient {kf kb reactants products net : ℝ}
    (flux : net = kf*reactants - kb*products) (steady : net = 0)
    (rev : 0 < kb) (pos : 0 < reactants) :
    products/reactants = kf/kb := by
  rw [div_eq_div_iff pos.ne' rev.ne']
  nlinarith

/-- The one-way momentum integral for a classical quadratic kinetic energy. -/
theorem positive_gaussian_moment {b : ℝ} (hb : 0 < b) :
    (∫ p : ℝ in Set.Ioi 0, p * Real.exp (-b * p^2)) = (2*b)⁻¹ := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_ofNat]
    using (integral_mul_cexp_neg_mul_sq (b := (b : ℂ)) hb)

/-- Eq. 10. The one-way flux integral includes group velocity p/m
and one state per Planck cell. Thermal energy is k_B T. -/
noncomputable def momentumFlux (mass thermal planck : ℝ) :=
  (∫ p : ℝ in Set.Ioi 0, p * Real.exp (-(1 / (2*mass*thermal)) * p^2)) /
    (mass*planck)

theorem one_way_flux {mass thermal planck : ℝ} (m : 0 < mass)
    (t : 0 < thermal) (h : 0 < planck) :
    momentumFlux mass thermal planck = thermal / planck := by
  unfold momentumFlux
  rw [positive_gaussian_moment (by positivity)]
  field_simp

/-- Eqs. 3–11 from a one-way dividing surface and a canonical distribution,
using a common normalization of the translational state count. -/
theorem ideal_gas_bimolecular_rate
    {x z mass complex rate flux frequency qX qZ qStable qTrans thermal planck barrier : ℝ}
    (hx : 0 < x) (hz : 0 < z) (hm : 0 < mass) (qx : 0 < qX) (qz : 0 < qZ)
    (ht : 0 < thermal) (hp : 0 < planck)
    (law : flux = rate * (x*z))
    (surface : flux = frequency * complex)
    (population : complex = (x*z) * ((qStable*qTrans)/(qX*qZ)) * Real.exp (-barrier/thermal))
    (canonical : frequency * qTrans = momentumFlux mass thermal planck) :
    rate = thermal / planck * (qStable / (qX * qZ)) * Real.exp (-barrier / thermal) :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.orbital_rate_from_transition_flux
    hx hz qx qz ht hp law surface population (canonical.trans (one_way_flux hm ht hp))

/-- Eq. 18, one mode with its zero point already included in the energy
difference. At zero frequency the infinite sum would diverge. -/
theorem stable_mode {quantum thermal : ℝ} (hq : 0 < quantum) (ht : 0 < thermal) :
    HasSum (fun n : ℕ => Real.exp (-(n:ℝ) * quantum / thermal))
      (1 - Real.exp (-quantum / thermal))⁻¹ := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-quantum/thermal)).le
    (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hq) ht))
  convert h using 1
  funext n
  rw [← Real.exp_nat_mul]
  congr 1
  ring

/-- Eqs. 35–38, allowing a free energy with several maximizers. -/
theorem variational_rate_iff {S : Type} (G : S → ℝ) {A thermal : ℝ}
    (pa : 0 < A) (pt : 0 < thermal) (selected : S) :
    (∀ s, transitionRate A thermal (G selected) ≤ transitionRate A thermal (G s)) ↔
    (∀ s, G s ≤ G selected) := by
  constructor
  · intro h s
    by_contra! bad
    exact (not_lt_of_ge (h s)) (transitionRate_lt_of_barrier_lt pa pt bad)
  · intro h s
    unfold transitionRate
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (h s)) pt.le)) pa.le

/-- Eq. 39, Fig. 4 restricted to the x axis. The normalized fixed step
can form a two-cycle even on the strictly convex quadratic. -/
theorem descent_cycle {s : ℝ} (hs : 0 < s) :
    let step := fun x : ℝ => x - s*(2*x)/|2*x|
    step (s/2) = -s/2 ∧ step (-s/2) = s/2 := by
  dsimp
  rw [abs_of_pos (by positivity : 0 < 2 * (s / 2)),
    abs_of_neg (by linarith : 2 * (-s / 2) < 0)]
  constructor <;> field_simp <;> ring

/-- Eq. 46 with the printed value of γ. The alternate sign in Eq. 45
recovers the middle point, while the printed sign reflects it. -/
theorem quadratic_path {r p m f : ℝ} (h0 : 0 < f) (h1 : f < 1) :
    let line := (1-f)*r + f*p
    let gamma := (m-line)/(f*(f-1))
    line + gamma*f*(1-f) = 2*line-m ∧ line + gamma*f*(f-1) = m := by
  dsimp
  have hn : f-1 ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

/-- Eq. 54 as printed with three gradients. In one dimension take
G=2, λ=1, H=0. The shift step is two. -/
theorem trust_region_counterexample :
    let step : ℝ := 2 / (1-0)
    step^2 = 4 ∧ 2*(1-0:ℝ)⁻¹*2*(1-0:ℝ)⁻¹*2 ≠ step^2 := by norm_num

/-- Eqs. 57–58 admit this normalized augmented eigenvector. The
minus sign in Eq. 59 fails even with a scalar unit eigenbasis. -/
theorem shifted_root_counterexample :
    let b : ℝ := 0
    let g : ℝ := 1
    let root : ℝ := 1
    let step : ℝ := 1
    (b-root)*step+g = 0 ∧ g*step = root ∧ root ≠ -(g*g)/(root-b) := by norm_num

/-- Correct scalar secular identity before summation over eigenmodes. -/
theorem shifted_mode {b g root step : ℝ}
    (balance : (b-root)*step+g = 0) (regular : root ≠ b) :
    g*step = g^2/(root-b) := by
  rw [eq_div_iff (sub_ne_zero.mpr regular)]
  linear_combination -g * balance

/-- Relative-rate chamber observation operator. The integrated mass-action
losses must share OH exposure, with zero background losses. -/
theorem chamber_slope {h d h0 d0 kH kD exposure : ℝ}
    (posH : 0 < h0) (posD : 0 < d0) (kh : 0 < kH) (time : 0 < exposure)
    (lossH : h = h0 * Real.exp (-kH * exposure))
    (lossD : d = d0 * Real.exp (-kD * exposure)) :
    Real.log (d0 / d) / Real.log (h0 / h) = kD / kH := by
  rw [lossH, lossD, Real.log_div posD.ne' (by positivity),
    Real.log_div posH.ne' (by positivity),
    Real.log_mul posD.ne' (Real.exp_pos _).ne',
    Real.log_mul posH.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  simp only [sub_add_cancel_left, neg_mul, neg_neg]
  field_simp

/-- The 2019 CD₄/CH₄ relative rate misses both interpretations of Table 3,
including the whole chamber temperature range and printed point rounding. -/
theorem isotope_readings {r a b t : ℝ} (r0 : 0.1615 ≤ r) (r1 : r ≤ 0.2105)
    (a0 : 8.65 ≤ a) (a1 : a ≤ 8.75) (b0 : 8.385 ≤ b) (b1 : b ≤ 8.395)
    (l : 294 ≤ t) (u : t ≤ 298) :
    let m := ((298-t)*a + (t-293)*b)/5
    2.193 ≤ m - 1/r ∧ 3.7419 ≤ 1/r - (1+m/1000) := by
  dsimp
  have pos : 0 < r := by linarith
  have low : 4.75059 ≤ 1/r := (le_div_iff₀ pos).mpr (by linarith)
  have high : 1/r ≤ 6.19196 := (div_le_iff₀ pos).mpr (by linarith)
  have wa : 0 ≤ 298-t := by linarith
  have wb : 0 ≤ t-293 := by linarith
  constructor
  · linarith [mul_le_mul_of_nonneg_left a0 wa, mul_le_mul_of_nonneg_left b0 wb]
  · linarith [mul_le_mul_of_nonneg_left a1 wa, mul_le_mul_of_nonneg_left b1 wb]

end GeoLean.Geochemistry.MolecularKinetics.TransitionStateTheory

namespace GeoLean.Geochemistry.MolecularKinetics.TransitionStateTheory

alias orbital_rate_from_transition_flux :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.orbital_rate_from_transition_flux

end GeoLean.Geochemistry.MolecularKinetics.TransitionStateTheory
