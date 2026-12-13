import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic

/-!
Atom and charge balances, internal vibrational modes, and elementary reaction barriers for
silicate hydrolysis and quartz dissolution.
-/

namespace GeoLean.Geochemistry.MolecularKinetics

open Matrix
open scoped Matrix

namespace Xiao

/-- Silicon, aluminium, oxygen, hydrogen and charge in the explicitly shown
    cluster fragments. Atoms in unchanged surface terminations cancel. -/
structure SilicateFragment where
  silicon : ℤ
  aluminium : ℤ
  oxygen : ℤ
  hydrogen : ℤ
  charge : ℤ
  deriving DecidableEq

instance : Add SilicateFragment where
  add a b := ⟨a.silicon + b.silicon, a.aluminium + b.aluminium,
    a.oxygen + b.oxygen, a.hydrogen + b.hydrogen, a.charge + b.charge⟩

private def orthosilicicAcid : SilicateFragment := ⟨1, 0, 4, 4, 0⟩
private def hydroxide : SilicateFragment := ⟨0, 0, 1, 1, -1⟩
private def water : SilicateFragment := ⟨0, 0, 1, 2, 0⟩
private def hydronium : SilicateFragment := ⟨0, 0, 1, 3, 1⟩
private def pentacoordinateSilicate : SilicateFragment := ⟨1, 0, 5, 5, -1⟩
private def deprotonatedSilicate : SilicateFragment := ⟨1, 0, 4, 3, -1⟩

/-- Kubicki, Xiao and Lasaga (1993), abstract and reaction path. -/
theorem pentacoordinate_path_balanced :
    orthosilicicAcid + hydroxide = pentacoordinateSilicate ∧
    pentacoordinateSilicate = deprotonatedSilicate + water := by
  decide

/-- Kubicki, Xiao and Lasaga (1993), Table 1 MP2/6-31G* wavenumbers in cm⁻¹. -/
def pentacoordinateWavenumbers : List ℕ :=
  [154, 170, 263, 311, 366, 387, 404, 409, 425, 515, 585, 612, 635, 676,
    723, 819, 860, 998, 1037, 1055, 1066, 1160, 3785, 3796, 3800, 3834, 3845]

theorem pentacoordinate_reported_spectrum :
    pentacoordinateWavenumbers.length = 3 * (1 + 5 + 5) - 6 ∧
    ∀ mode : Fin pentacoordinateWavenumbers.length, 0 < pentacoordinateWavenumbers.get mode := by
  decide

/-- The reported numbers give positive curvature in every internal
    vibrational mode if the squared, converted wavenumbers are the
    eigenvalues of the mass-weighted Hessian on that subspace. -/
theorem pentacoordinate_reported_curvature {conversion : ℝ} (positive : 0 < conversion) :
    (Matrix.diagonal fun mode : Fin pentacoordinateWavenumbers.length =>
      (conversion * (pentacoordinateWavenumbers.get mode : ℝ))^2).PosDef := by
  apply Matrix.PosDef.diagonal
  intro mode
  have wavenumber : 0 < (pentacoordinateWavenumbers.get mode : ℝ) := by
    exact_mod_cast pentacoordinate_reported_spectrum.2 mode
  exact sq_pos_of_pos (mul_pos positive wavenumber)

/-- Xiao and Lasaga (1996), two net reactions in the abstract. -/
theorem quartz_alkaline_paths_balanced :
    (⟨2, 0, 7, 5, -1⟩ : SilicateFragment) + water =
      orthosilicicAcid + deprotonatedSilicate ∧
    (⟨2, 0, 7, 6, 0⟩ : SilicateFragment) + hydroxide =
      orthosilicicAcid + deprotonatedSilicate := by
  decide

/-- Xiao and Lasaga (1994), four hydrolysis reactions in the abstract.
    The two surface cation terminations persist through each reaction. -/
theorem silicate_acid_paths_balanced :
    (⟨2, 0, 1, 0, 0⟩ : SilicateFragment) + water =
      ⟨1, 0, 1, 1, 0⟩ + ⟨1, 0, 1, 1, 0⟩ ∧
    (⟨1, 1, 1, 0, 0⟩ : SilicateFragment) + water =
      ⟨1, 0, 1, 1, 0⟩ + ⟨0, 1, 1, 1, 0⟩ ∧
    (⟨2, 0, 1, 0, 0⟩ : SilicateFragment) + hydronium =
      ⟨1, 0, 1, 1, 0⟩ + ⟨1, 0, 1, 2, 1⟩ ∧
    (⟨1, 1, 1, 0, 0⟩ : SilicateFragment) + hydronium =
      ⟨1, 0, 1, 1, 0⟩ + ⟨0, 1, 1, 2, 1⟩ := by
  decide

/-- Xiao and Lasaga (1996), printed zero-point-corrected MP2 barriers in
    kcal/mol. Activation free energies and rate prefactors would require
    additional thermodynamic and kinetic inputs. -/
theorem quartz_printed_barriers_ordered :
    (449 / 100 : ℚ) < 1891 / 100 := by
  norm_num

/-- A column of a printed activation-energy table in kcal/mol. -/
structure BarrierTableEntry where
  electronic : ℚ
  zeroPointCorrection : ℚ
  corrected : ℚ

private def quartzFirstSaddle : Fin 3 → BarrierTableEntry :=
  ![⟨16.63, -0.57, 16.06⟩, ⟨21.60, -0.57, 21.03⟩, ⟨19.48, -0.57, 18.91⟩]

private def quartzSecondSaddle : Fin 3 → BarrierTableEntry :=
  ![⟨13.56, -2.00, 11.56⟩, ⟨5.68, -2.00, 3.68⟩, ⟨6.49, -2.00, 4.49⟩]

/-- Tables 4 and 5 of Xiao and Lasaga (1996). Reconstruct all six
    zero-point corrections and bound the corrected energy gap within each
    reported method. The two saddle energies use their respective precursors. -/
theorem quartz_barrier_table_arithmetic (method : Fin 3) :
    let first := quartzFirstSaddle method
    let second := quartzSecondSaddle method
    first.electronic + first.zeroPointCorrection = first.corrected ∧
      second.electronic + second.zeroPointCorrection = second.corrected ∧
      (4.50 : ℚ) ≤ first.corrected - second.corrected := by
  fin_cases method <;> norm_num [quartzFirstSaddle, quartzSecondSaddle]

end Xiao

#print axioms Xiao.pentacoordinate_path_balanced
#print axioms Xiao.pentacoordinate_reported_spectrum
#print axioms Xiao.pentacoordinate_reported_curvature
#print axioms Xiao.quartz_alkaline_paths_balanced
#print axioms Xiao.silicate_acid_paths_balanced
#print axioms Xiao.quartz_printed_barriers_ordered
#print axioms Xiao.quartz_barrier_table_arithmetic

end GeoLean.Geochemistry.MolecularKinetics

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

#print axioms pentacoordinate_energy_rises

#print axioms acid_silicate_neutral_share
#print axioms acid_silicate_high_temperature_factors
#print axioms acid_table17_no_common_frequency_factor
#print axioms quartz_serial_throughput
#print axioms quartz_table6_serial_counterexample
#print axioms quartz_table6_serial_witness

end GeoLean.Geochemistry.XiaoMolecularDerivations

namespace GeoLean.Geochemistry.XiaoMolecularDerivations

open GeoLean.Geochemistry.MolecularKinetics.Xiao (pentacoordinateWavenumbers)

/-- Kubicki et al. Table 1. In mass-weighted internal coordinates let q be the squared
displacement. Allow half a wavenumber for every printed mode and a perturbation of
the harmonic quadratic form of at most η q, including off-diagonal coupling. The
Taylor remainder is cubic in displacement when bounded by C r q. -/
theorem pentacoordinate_perturbed_energy
    (x ν : Fin pentacoordinateWavenumbers.length → ℝ)
    {c q r η C perturbation remainder energyChange : ℝ}
    (scale : 0 < c) (nonzero : 0 < q) (norm : q = ∑ i, x i ^ 2)
    (printed : ∀ i, |ν i - (pentacoordinateWavenumbers.get i : ℝ)| ≤ 0.5)
    (matrixError : |perturbation| ≤ η * q)
    (cubicError : |remainder| ≤ C * r * q)
    (margin : η + 2 * C * r < (c * 153.5)^2)
    (stationaryExpansion : energyChange =
      ((∑ i, (c * ν i)^2 * x i^2) + perturbation) / 2 + remainder) :
    0 < energyChange := by
  have minimum : ∀ i : Fin pentacoordinateWavenumbers.length,
      154 ≤ pentacoordinateWavenumbers.get i := by decide
  have bound : (c * 153.5)^2 * q ≤ ∑ i, (c * ν i)^2 * x i^2 := by
    rw [norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have floor : (154 : ℝ) ≤ (pentacoordinateWavenumbers.get i : ℝ) := by
      exact_mod_cast minimum i
    have hi : 153.5 ≤ ν i := by linarith [(abs_le.mp (printed i)).1]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hi scale.le) 2
  linarith [(abs_le.mp matrixError).1, (abs_le.mp cubicError).1,
    mul_lt_mul_of_pos_right margin nonzero]

/-- Xiao and Lasaga (1994), Table 17. For additive channels, f is the fraction
of deuterated flux following the neutral pathway. The 30 and 60 °C columns
alone require at least this much uniform extra error in the measured isotope
ratios if the share is temperature-independent. All six entries allow rounding. -/
theorem acid_fixed_share_minimum_error
    {f n30 a30 n60 a60 radius : ℝ}
    (hf : 0 ≤ f) (ha : f ≤ 1)
    (neutral30 : 5.555 ≤ n30) (acid30 : 0.755 ≤ a30)
    (neutral60 : n60 ≤ 4.935) (acid60 : a60 ≤ 0.785)
    (fit30 : f * n30 + (1 - f) * a30 ≤ 1.005 + radius)
    (fit60 : 1.275 - radius ≤ f * n60 + (1 - f) * a60) :
    2629 / 17900 ≤ radius := by
  have h30 : 4.8 * f ≤ 0.25 + radius := by
    linarith [mul_le_mul_of_nonneg_left neutral30 hf,
      mul_le_mul_of_nonneg_left acid30 (sub_nonneg.mpr ha)]
  have h60 : 0.49 - radius ≤ 4.15 * f := by
    linarith [mul_le_mul_of_nonneg_left neutral60 hf,
      mul_le_mul_of_nonneg_left acid60 (sub_nonneg.mpr ha)]
  linarith

/-- For any positive D rates the two-step serial throughput ratio is bounded
below by both steps' common lower bound. The inequality is strict if the first
step is strictly above the bound. -/
theorem quartz_serial_ratio_floor {a b x y bound : ℝ}
    (aPos : 0 < a) (bPos : 0 < b) (lo : 0 < bound)
    (first : bound < x) (second : bound ≤ y) :
    bound < ((x*a)*(y*b)/(x*a+y*b)) / (a*b/(a+b)) := by
  have xPos := lo.trans first
  have yPos := lo.trans_le second
  have ratio : ((x*a)*(y*b)/(x*a+y*b)) / (a*b/(a+b)) =
      x*y*(a+b)/(x*a+y*b) := by
    field_simp
  rw [ratio]
  apply (lt_div_iff₀ (by positivity)).2
  linarith [mul_le_mul_of_nonneg_left second (mul_pos xPos aPos).le,
    mul_lt_mul_of_pos_left first (mul_pos yPos bPos)]

/-- Table 6, 1996. Across all six rounded columns the serial site model
misses the one quoted H/D comparison by more than 0.15. Site availability
and intermediate concentration are solved independently in each solvent. -/
theorem quartz_steady_isotope_gap
    {a b x y h d freeH boundH freeD boundD observation : ℝ}
    (aPos : 0 < a) (bPos : 0 < b)
    (first : 1.195 ≤ x) (second : 0.895 ≤ y) (measured : observation ≤ 0.745)
    (sitesH : freeH + boundH = 1) (sitesD : freeD + boundD = 1)
    (h1 : h = x*a * freeH) (h2 : h = y*b * boundH)
    (d1 : d = a * freeD) (d2 : d = b * boundD) :
    observation + 0.15 < h/d := by
  rw [quartz_serial_throughput (mul_pos (by linarith) aPos) (mul_pos (by linarith) bPos)
      sitesH h1 h2, quartz_serial_throughput aPos bPos sitesD d1 d2]
  exact lt_of_le_of_lt (by linarith : observation + 0.15 ≤ 0.895)
    (quartz_serial_ratio_floor aPos bPos (by norm_num) (by linarith) second)

#print axioms pentacoordinate_perturbed_energy
#print axioms acid_fixed_share_minimum_error
#print axioms quartz_serial_ratio_floor
#print axioms quartz_steady_isotope_gap

end GeoLean.Geochemistry.XiaoMolecularDerivations

/-! Alkaline hydrolysis in Felipe, Xiao and Kubicki, chapter 14. -/
namespace GeoLean.Geochemistry.MolecularKinetics.SilicateReactions

/-- Eq. 63, last reaction as printed, with arbitrary positive
weights on hydrogen and oxygen. One H₂O inventory is missing. -/
theorem alkaline_inventory_defect {h o si : ℝ} (hh : 0 < h) (ho : 0 < o) :
    let left := (6*h+2*si+7*o) + (o+h) + (2*h+o)
    let right := (4*h+si+4*o) + (3*h+si+4*o)
    left-right = 2*h+o ∧ right < left := by
  dsimp
  constructor <;> linarith

end GeoLean.Geochemistry.MolecularKinetics.SilicateReactions

/-! Stability, barrier sensitivity and detailed balance for pentacoordinate silicon. -/
namespace GeoLean.Geochemistry.MolecularKinetics.SilicateReactions

/-- A positive computed curvature, bounded quadratic error and a cubic
remainder give a strict energy rise at every tested nonzero displacement.
For a downhill direction apply this statement to the negated energy. -/
theorem energy_rise {difference radius curvature eta C residual : ℝ}
    (r : 0 < radius)
    (local_model : |difference - curvature * radius^2 / 2| ≤
       residual * radius + eta * radius^2 / 2 + C * radius^3)
    (margin : 2 * residual + eta * radius + 2 * C * radius^2 < curvature * radius) :
    0 < difference := by
  linarith [(abs_le.mp local_model).1, mul_lt_mul_of_pos_right margin r]

/-- If the reconstructed ion and saddle energies represent the same two
states and reference as the quoted barrier, even the lower edge of the
nearest-tenth reading needs a discrepancy exceeding 0.00339 hartree in at
least one energy. This is a necessary discrepancy, not an error estimate. -/
theorem barrier_discrepancy {ion saddle factor : ℝ}
    (upper : factor ≤ 27.21139) (pos : 0 < factor)
    (printed : 0.85 ≤ factor * (saddle - ion)) :
    0.00339 < |saddle + 667.324638812| ∨ 0.00339 < |ion + 667.349091892| := by
  by_contra! h
  have gap : saddle - ion ≤ 0.03123308 := by
    linarith [(abs_le.mp h.1).2, (abs_le.mp h.2).1]
  have q := (mul_le_mul_of_nonneg_left gap pos.le).trans
    (mul_le_mul_of_nonneg_right upper (by norm_num))
  linarith

/-- On the same perturbation model, the two optimized states have an
unambiguous energy order if the individual errors are below the stated
threshold. The condition needs an external error bound for application. -/
theorem endpoint_order {ion hydrated : ℝ}
    (a : |ion + 667.349091892| ≤ 0.001088)
    (b : |hydrated + 667.346915800| ≤ 0.001088) : ion < hydrated := by
  linarith [(abs_le.mp a).2, (abs_le.mp b).1]

/-- Common transition state and thermal prefactor. The product/reactant
equilibrium ratio and activated/reactant quotient require different
numerators. Factors include the chosen energy zeros and partition weights. -/
theorem detailed_balance {thermal ts hydrated ion : ℝ}
    (a : 0 < hydrated) (b : 0 < ion) :
    thermal * (ts / hydrated) = ion / hydrated * (thermal * (ts / ion)) := by
  field_simp

/-- With detailed balance the published rounded reverse association data
constrain the dissociation rate at 300 K even without partition sums. -/
theorem dissociation_300 {K assoc diss : ℝ}
    (lo : 7.75e-12 ≤ K) (hi : K ≤ 7.85e-12)
    (a : 7.75e-8 ≤ assoc) (b : assoc ≤ 7.85e-8)
    (balance : assoc = K * diss) : 9872 < diss ∧ diss < 10130 := by
  have k : 0 < K := by linarith
  constructor
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_left h k.le]
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_left h k.le]

theorem dissociation_500 {K assoc diss : ℝ}
    (lo : 4.05e-8 ≤ K) (hi : K ≤ 4.15e-8)
    (a : 6.75e-4 ≤ assoc) (b : assoc ≤ 6.85e-4)
    (balance : assoc = K * diss) : 16265 < diss ∧ diss < 16914 := by
  have k : 0 < K := by linarith
  constructor
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_left h k.le]
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_left h k.le]

end GeoLean.Geochemistry.MolecularKinetics.SilicateReactions

namespace GeoLean.Geochemistry.MolecularKinetics.SilicateReactions.AcidHydrolysis

/-- Charge when SiH₃ is replaced by AlH₃ in an isoelectronic capped
cluster. The attacking species and departing group conserve this charge. -/
theorem cluster_electrons (al acid : ℤ) :
    (14 - al) + 14 + 2*8 + (8 + acid) - (acid - al) = 52 ∧
    (14 + 8 + 4) + ((14 - al) + 8 + (4 + acid) - (acid - al)) = 52 := by
  constructor <;> ring

/-- Each input and the reported result may independently round to the
nearest 0.01 kcal/mol. -/
theorem three_term_rounding {x y z a b c : ℚ}
    (A : |x-a| ≤ 0.005) (B : |y-b| ≤ 0.005) (C : |z-c| ≤ 0.005)
    (sum : x+y=z) : |a+b-c| ≤ 0.015 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem energy_conflicts :
    (0.015:ℚ) < |(-52.56) + 2.60 - (-49.98)| ∧
    (0.015:ℚ) < |(-36.21) + 52.56 - 16.25| ∧
    (0.015:ℚ) < |(-23.86) + 7.96 - (-16.90)| ∧
    (0.015:ℚ) < |45.90 - 1.42 - 44.53| := by
  norm_num

/-- If the three displayed factors exhaust the isotope quotient,
Table 17's neutral row fails at 20 degrees Celsius. -/
theorem isotope_product_gap {v e g k : ℚ}
    (hv : 0 ≤ v ∧ v ≤ 1.385) (he : 0 ≤ e ∧ e ≤ 3.145)
    (hg : 0 ≤ g ∧ g ≤ 1.305) (hk : 5.805 ≤ k) :
    0.12 < k - v*e*g := by
  have a := mul_le_mul hv.2 he.2 he.1 (by norm_num)
  have b := mul_le_mul a hg.2 hg.1 (by norm_num)
  linarith

/-- A nonnegative parallel flux mixture is weighted by D fluxes. -/
theorem two_path_share {nd ad n a : ℚ} (hn : 0 ≤ nd) (ha : 0 ≤ ad)
    (total : 0 < nd+ad) (ordered : a<n) :
    let k := (n*nd+a*ad)/(nd+ad)
    (k-a)/(n-a)=nd/(nd+ad) ∧ 0 ≤ nd/(nd+ad) ∧ nd/(nd+ad) ≤ 1 := by
  dsimp only
  have h : n-a ≠ 0 := sub_ne_zero.mpr ordered.ne'
  refine ⟨?_, div_nonneg hn total.le, (div_le_one total).mpr (by linarith)⟩
  field_simp
  ring

/-- Table 18 reuses the same experimental value. Even granting its
transfer to 20 °C, a neutral share below 5/8 is impossible. -/
theorem feldspar_share {v a f : ℚ}
    (low : 0 ≤ f) (high : f ≤ 1)
    (water : v ≤ 1.725) (acid : a ≤ 1.085)
    (observation : 1.485 ≤ f*v + (1-f)*a) : 0.625 ≤ f := by
  linarith [mul_le_mul_of_nonneg_left water low,
            mul_le_mul_of_nonneg_left acid (sub_nonneg.mpr high)]

/-- Four tetrahedral centers share eight bridging oxygens per formula
unit. No Al--Al links, four incident links per aluminum, composition
parameter x from zero to one. -/
theorem bridge_count {x sa ss : ℚ}
    (total : sa+ss=8) (al : sa=4*(1+x)) : ss=4*(1-x) := by
  linarith

/-- Constant reactive site density and chemical environment. Irrespective
of the relative speed advantage of Si--O--Al, the simple bridge census
can give a factor at most two across the entire ideal series. -/
def linkRate (s a x : ℚ) := 4*(1-x)*s+4*(1+x)*a

theorem composition_ratio {s a x y : ℚ}
    (pos : 0 ≤ s) (fast : s ≤ a) (low : 0 ≤ x) (high : y ≤ 1) :
    linkRate s a y ≤ 2 * linkRate s a x := by
  unfold linkRate
  linarith [mul_nonneg low (sub_nonneg.mpr fast),
            mul_nonneg (sub_nonneg.mpr high) (sub_nonneg.mpr fast)]

/-- Casey et al. (1991) Tables 2–3. Allow independent one-sigma range
sensitivities for the printed Si flux and specific area in each sample.
Any extra positive multiplier needed at Grass Valley relative to
Keystone must exceed 155 under the constant-chemistry bridge model. -/
theorem composition_floor {l h gain : ℚ}
    (lo : l ≤ (1.08+0.6)*0.49/(0.49-0.05))
    (hi : (643-40)*0.52/(0.52+0.02) ≤ h)
    (nonneg : 0 ≤ gain) (model : h ≤ gain*(2*l)) : 155 < gain := by
  have b := mul_le_mul_of_nonneg_left lo nonneg
  linarith

/-- Two states of a fixed surface. Initially the ratio of protonated to
neutral sites is u. Multiplying proton activity by f scales the ratio
to fu. No pKa, site ratio or nonnegative rate constants are fitted. -/
def turnover (n a u : ℚ) := (n+a*u)/(1+u)

theorem activity_floor {n a u f : ℚ}
    (nn : 0 ≤ n) (na : 0 ≤ a) (nu : 0 ≤ u)
    (down : 0 ≤ f) (up : f ≤ 1) :
    f * turnover n a u ≤ turnover n a (f*u) := by
  have hu := mul_nonneg down nu
  have hu' := mul_le_of_le_one_left nu up
  unfold turnover
  rw [← mul_div_assoc]
  have h : f*(n+a*u) ≤ n+a*(f*u) := by
    linarith [mul_le_of_le_one_left nn up]
  apply (div_le_div_iff₀ (by linarith : 0 < 1+u) (by linarith : 0 < 1+f*u)).mpr
  exact (mul_le_mul_of_nonneg_right h (by linarith)).trans
    (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg nn (mul_nonneg na hu)))

/-- Hellmann et al. (2010), 100 °C acid plateau and final point. For
a pH increment ≤ 0.2, use an activity ratio ≥ 0.6309. Permit the net
affinity factor to fall to 0.9999 of its initial value. -/
theorem albite_transfer {initial final ratio drive : ℚ}
    (plateau : 5.05 ≤ initial) (slow : final ≤ 2.85)
    (ph : 0.6309 ≤ ratio) (phi : 0.9999 ≤ drive) :
    final < 0.895 * (ratio * drive * initial) := by
  have h := mul_le_mul ph phi (by norm_num) (by linarith)
  have q := mul_le_mul h plateau (by norm_num) (by linarith)
  linarith

end GeoLean.Geochemistry.MolecularKinetics.SilicateReactions.AcidHydrolysis

namespace GeoLean.Geochemistry.MolecularKinetics.SilicateReactions.AlkalineQuartz

/-- Steady turnover for an occupied site cycling between a water
complex A and a pentacoordinate intermediate I. Cleavage renewal is
instantaneous, and b allows the intermediate to return to A. -/
theorem reversible_flux {a i k b c j : ℝ}
    (mass : a+i=1) (balance : k*a=(b+c)*i)
    (output : j=c*i) (s : 0 < k+b+c) :
    j = k*c/(k+b+c) := by
  apply (eq_div_iff s.ne').mpr
  rw [output]
  linear_combination k*c*mass - c*balance

/-- With equal positive fractional changes in the forward coefficients,
the larger gain comes from accelerating formation exactly when it is
slower than cleavage. No constraint on reverse flux beyond its sign. -/
theorem rate_control {k b c r : ℝ}
    (hk : 0 < k) (hb : 0 ≤ b) (hc : 0 < c) (hr : 1 < r) :
    k*(r*c)/(k+b+r*c) < (r*k)*c/(r*k+b+c) ↔ k < c := by
  have hp : 0 < r := by linarith
  rw [show k*(r*c)=r*k*c by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [mul_lt_mul_iff_right₀ (by positivity : 0 < r*k*c)]
  have hmul : (r-1)*k < (r-1)*c ↔ k < c :=
    mul_lt_mul_iff_right₀ (sub_pos.mpr hr)
  rw [← hmul]
  constructor <;> intro h <;> linarith

/-- If the ratio of prefactors is below this threshold, the step with
the larger barrier need not be slower. E is an energy, u is RT. -/
theorem rate_order_iff {p q e f u : ℝ} (hp : 0 < p) :
    p*Real.exp (-e/u) < q*Real.exp (-f/u) ↔
      Real.exp ((f-e)/u) < q/p := by
  rw [show (f-e)/u = -e/u - (-f/u) by ring, Real.exp_sub,
      div_lt_div_iff₀ (Real.exp_pos _) hp]
  rw [mul_comm p]

/-- In a reversible two-site steady model the reverse H/D rate ratio
must exceed the product of the forward ratios divided by an observed
H/D flux ratio below both forward step ratios. -/
theorem reverse_ratio_requirement {k b c r s t y : ℝ}
    (hk : 0 < k) (hb : 0 ≤ b) (hc : 0 < c) (hy : 0 < y)
    (hr : y < r) (hs : y < s)
    (ratio : y * (r*k+t*b+s*c) = r*s*(k+b+c)) :
    r*s/y < t := by
  have rp : 0 < r := by linarith
  have sp : 0 < s := by linarith
  rw [div_lt_iff₀ hy]
  by_contra! h
  linarith [mul_le_mul_of_nonneg_right h hb,
    mul_pos (mul_pos rp hk) (sub_pos.mpr hs),
    mul_pos (mul_pos sp hc) (sub_pos.mpr hr)]

/-- Kinetic example with the printed 20 C forward ratios and the
printed experimental ratio. The reverse ratio is hypothetical. -/
theorem reversible_isotope_witness :
    let b : ℚ := 659/355
    ((1.25*0.90)/(1.25 + 2*b + 0.90)) / (1/(1+b+1)) = 0.74 := by
  norm_num

/-- Table 6, TS1. An Arrhenius energy factor E obeys T*log E = const
if the isotope shift is independent of T. The 20 and 60 degree entries
violate this condition even after allowing half-unit rounding. -/
theorem first_energy_shift {a b : ℝ}
    (ha : 0 < a) (a20 : a ≤ 1.235) (b60 : 1.205 ≤ b) :
    293.15 * Real.log a < 333.15 * Real.log b := by
  have x := Real.log_le_log ha a20
  have y := Real.log_le_log (by norm_num : (0:ℝ) < 1.205) b60
  have p := Real.log_lt_log (by positivity : (0:ℝ) < (1.235:ℝ)^15)
    (by norm_num : (1.235:ℝ)^15 < 1.205^17)
  rw [Real.log_pow, Real.log_pow] at p
  norm_num at p
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 1.205)]

/-- Table 6, TS2. The 70 C step ratio requires its energy multiplier
to exceed 0.84194 after allowing both other factors to round up. -/
theorem second_energy_floor {e v t : ℝ}
    (he : 0 < e) (ht : 0 < t)
    (v70 : v ≤ 1.105) (t70 : t ≤ 1.005)
    (ratio : 0.935 ≤ v*e*t) :
    0.84194 < e := by
  have h := mul_le_mul (mul_le_mul_of_nonneg_right v70 he.le) t70 ht.le
    (by positivity)
  linarith

/-- Table 6, TS2. The lower bound forced at 70 C is incompatible with
the 20 C value under a single temperature-independent energy shift. -/
theorem second_energy_shift {a b : ℝ}
    (ha : 0 < a) (a20 : a ≤ 0.815) (b70 : 0.84194 ≤ b) :
    293.15 * Real.log a < 343.15 * Real.log b := by
  have x := Real.log_le_log ha a20
  have y := Real.log_le_log (by norm_num : (0:ℝ) < 0.84194) b70
  have p := Real.log_lt_log (by positivity : (0:ℝ) < (0.815:ℝ)^11)
    (by norm_num : (0.815:ℝ)^11 < 0.84194^13)
  rw [Real.log_pow, Real.log_pow] at p
  norm_num at p
  linarith [Real.log_neg (by norm_num : (0:ℝ) < 0.84194) (by norm_num)]

/-- A two-temperature apparent barrier absorbs the site, prefactor and
driving-force ratio, even with a constant elementary energy E. The u
variables stand for RT in energy units. -/
theorem apparent_energy_identity {u v e x y p q : ℝ}
    (hp : 0 < p) (hq : 0 < q)
    (cold : x = p*Real.exp (-e/u)) (hot : y = q*Real.exp (-e/v)) :
    Real.log (y/x) = e*(1/u-1/v) + Real.log (q/p) := by
  rw [cold, hot, Real.log_div (by positivity) (by positivity),
    Real.log_mul hq.ne' (by positivity), Real.log_mul hp.ne' (by positivity),
    Real.log_exp, Real.log_exp, Real.log_div hq.ne' hp.ne']
  ring

/-- Any positive measured rate can be matched by a free effective site
and prefactor factor, for any proposed elementary energy. -/
theorem free_factor {r e u : ℝ} (hr : 0 < r) :
    ∃ p : ℝ, 0 < p ∧ r = p*Real.exp (-e/u) := by
  exact ⟨r/Real.exp (-e/u), by positivity,
    (div_mul_cancel₀ r (Real.exp_pos _).ne').symm⟩

end GeoLean.Geochemistry.MolecularKinetics.SilicateReactions.AlkalineQuartz

namespace GeoLean.Geochemistry.MolecularKinetics.SilicateReactions

export GeoLean.Geochemistry.MolecularKinetics.Xiao
  (SilicateFragment pentacoordinateWavenumbers BarrierTableEntry)
alias pentacoordinate_path_balanced :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.pentacoordinate_path_balanced
alias pentacoordinate_reported_spectrum :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.pentacoordinate_reported_spectrum
alias pentacoordinate_reported_curvature :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.pentacoordinate_reported_curvature
alias quartz_alkaline_paths_balanced :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.quartz_alkaline_paths_balanced
alias silicate_acid_paths_balanced :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.silicate_acid_paths_balanced
alias quartz_printed_barriers_ordered :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.quartz_printed_barriers_ordered
alias quartz_barrier_table_arithmetic :=
  GeoLean.Geochemistry.MolecularKinetics.Xiao.quartz_barrier_table_arithmetic

alias pentacoordinate_energy_rises :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.pentacoordinate_energy_rises
alias acid_silicate_neutral_share :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.acid_silicate_neutral_share
alias acid_silicate_high_temperature_factors :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.acid_silicate_high_temperature_factors
alias acid_table17_no_common_frequency_factor :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.acid_table17_no_common_frequency_factor
alias quartz_serial_throughput :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.quartz_serial_throughput
alias quartz_table6_serial_counterexample :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.quartz_table6_serial_counterexample
alias quartz_table6_serial_witness :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.quartz_table6_serial_witness
alias pentacoordinate_perturbed_energy :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.pentacoordinate_perturbed_energy
alias acid_fixed_share_minimum_error :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.acid_fixed_share_minimum_error
alias quartz_serial_ratio_floor :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.quartz_serial_ratio_floor
alias quartz_steady_isotope_gap :=
  GeoLean.Geochemistry.XiaoMolecularDerivations.quartz_steady_isotope_gap

end GeoLean.Geochemistry.MolecularKinetics.SilicateReactions
