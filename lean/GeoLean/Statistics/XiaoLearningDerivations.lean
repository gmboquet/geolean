import GeoLean.Statistics.XiaoLearningChecks
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Conditional derivations for the Xiao learning collection. Each paper locator
refers to the copy in the SciCert publication corpus. Physical quantities in a
balance share a unit and reference state. Empirical fits are external inputs. -/

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Fayetteville, IPTC 14940, pp. 12–14. Gas in a fixed rock mass resides in
free and adsorbed inventories. On one consistent amount basis the capacity
includes the rock mass. Under an isothermal single-site Langmuir closure,
internal desorption cancels from the control-volume mass balance. The only
external fluxes are net supply and produced gas over the interval. -/
theorem fayetteville_production_from_pressure
    {free₀ free₁ supply production capacity halfPressure p₀ p₁ : ℝ}
    (cap : 0 ≤ capacity) (halfPos : 0 < halfPressure)
    (finalPressure : 0 ≤ p₁) (drawdown : p₁ ≤ p₀)
    (balance : free₁ + capacity * p₁ / (halfPressure + p₁) =
      free₀ + capacity * p₀ / (halfPressure + p₀) + supply - production) :
    let released := capacity * halfPressure * (p₀ - p₁) /
      ((halfPressure + p₀) * (halfPressure + p₁))
    0 ≤ released ∧ production = free₀ - free₁ + supply + released := by
  dsimp only
  have h₁ : 0 < halfPressure + p₁ := by linarith
  have h₀ : 0 < halfPressure + p₀ := by linarith
  have release : capacity * p₀ / (halfPressure + p₀) -
      capacity * p₁ / (halfPressure + p₁) =
      capacity * halfPressure * (p₀ - p₁) /
        ((halfPressure + p₀) * (halfPressure + p₁)) := by
    field_simp [h₀.ne', h₁.ne']
    ring
  exact ⟨div_nonneg (mul_nonneg (mul_nonneg cap halfPos.le) (sub_nonneg.mpr drawdown))
    (mul_pos h₀ h₁).le, by linarith⟩

/-- Marcellus, Eq. (11), Figs. 10–11. On one produced stream, a cap on the
water mole fraction in *gas* bounds vapor moles per mole of dry gas.
Excess recovered water must be liquid. A sub-cap amount admits both a
liquid-only water allocation and a vapor-only allocation. -/
theorem marcellus_phase_identifiability {dry water cap : ℝ}
    (dryPos : 0 < dry) (waterNonneg : 0 ≤ water) (capNonneg : 0 ≤ cap)
    (capLtOne : cap < 1) :
    let feasible := fun vapor liquid : ℝ =>
      0 ≤ vapor ∧ 0 ≤ liquid ∧ vapor + liquid = water ∧ vapor / (dry + vapor) ≤ cap
    (∀ vapor liquid, feasible vapor liquid → water - cap * dry / (1 - cap) ≤ liquid) ∧
    (water ≤ cap * dry / (1 - cap) → feasible water 0 ∧ feasible 0 water) := by
  dsimp only
  have denominator : 0 < 1 - cap := by linarith
  constructor
  · rintro vapor liquid ⟨hv, _, conserved, saturation⟩
    have h := (div_le_iff₀ (by linarith : 0 < dry + vapor)).mp saturation
    have bound : vapor ≤ cap * dry / (1 - cap) :=
      (le_div_iff₀ denominator).mpr (by linarith)
    linarith
  · intro within
    have h := (le_div_iff₀ denominator).mp within
    refine ⟨⟨waterNonneg, le_rfl, add_zero _, ?_⟩,
      ⟨le_rfl, waterNonneg, zero_add _, by simpa using capNonneg⟩⟩
    apply (div_le_iff₀ (by linarith : 0 < dry + water)).mpr
    linarith

/-- Fig. 11 and the §5 pressure scenarios, with printed approximate values
treated as exact inputs for a conditional calculation. Normalize dry gas to
one mole. In year one more than .039 mol must be liquid. In year two both
extreme allocations of the .02 mol water meet the gas saturation cap. -/
theorem marcellus_printed_scenarios :
    (∀ vapor liquid : ℝ, 0 ≤ vapor → 0 ≤ liquid → vapor + liquid = 0.07 →
      vapor / (1 + vapor) ≤ 0.03 → 0.039 < liquid) ∧
    ((0.02 : ℝ) / (1 + 0.02) ≤ 0.04 ∧ (0 : ℝ) / (1 + 0) ≤ 0.04) := by
  constructor
  · intro vapor liquid hv hl balance cap
    have lower := (marcellus_phase_identifiability (dry := 1) (water := 0.07)
      (cap := 0.03) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      vapor liquid ⟨hv, hl, balance, cap⟩
    norm_num at lower
    linarith
  · norm_num

/-- URTeC 5375 Table 1 and Fig. 4. For the printed original test supports,
a common-roster micro accuracy uses all 209 predictions. Retraining on a
different roster requires fresh counts. -/
theorem core_accuracy_from_printed_supports (correctCarbon correctWavy correctParallel : ℚ) :
    (correctCarbon + correctWavy + correctParallel) / 209 =
      (49 / 209 : ℚ) * (correctCarbon / 49) + (97 / 209 : ℚ) * (correctWavy / 97) +
      (63 / 209 : ℚ) * (correctParallel / 63) := by ring

/-- Table 2, version 1 (89.82%). No integer count on 209 images rounds to
this percentage. The scoring support or aggregation rule therefore needs
separate evidence; Fig. 5 also mentions a default class. -/
theorem core_table2_requires_scoring_roster (n : ℕ)
    (lo : (89.815 : ℚ) ≤ 100 * n / 209) (hi : (100 : ℚ) * n / 209 ≤ 89.825) :
    False := by
  have left : (187 : ℚ) < n := by linarith
  have right : (n : ℚ) < 188 := by linarith
  have h₁ : 187 < n := by exact_mod_cast left
  have h₂ : n < 188 := by exact_mod_cast right
  omega

/-- Petro-Onto §3, Table 2. Part-of is an associative edge. Even with a
cement instance and a cement-to-material component link, class inclusion
does not follow from those assertions. A two-object interpretation suffices. -/
theorem petro_part_of_does_not_entail_subclass :
    ∃ (cement material : Set Bool) (partOf : Bool → Bool → Prop),
      true ∈ cement ∧ false ∈ material ∧ partOf true false ∧
      (∀ x ∈ cement, ∃ y ∈ material, partOf x y) ∧ ¬ cement ⊆ material := by
  refine ⟨{true}, {false}, fun x y => x = true ∧ y = false, by simp, by simp,
    ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro x hx
    refine ⟨false, by simp, ?_, rfl⟩
    simpa using hx
  · intro inclusion
    have impossible := inclusion (show true ∈ ({true} : Set Bool) by simp)
    simp at impossible

/-- URTeC 3719133 Fig. 9. With top and base in true vertical depth and a
common additive datum offset, thickness is datum invariant. Picking errors
bounded at both endpoints add in the worst case. -/
theorem brf_thickness_uncertainty {top base topPick basePick datum topRadius baseRadius : ℝ}
    (topBound : |top - topPick| ≤ topRadius) (baseBound : |base - basePick| ≤ baseRadius) :
    |((basePick + datum) - (topPick + datum)) - (base - top)| ≤ topRadius + baseRadius := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp topBound
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp baseBound
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In both IMAGE studies, the definitions preceding Table 3 imply a fixed
target variance for all models on a common pooled test vector. SSE and SST
are the unweighted sums on that vector; n is its length. -/
theorem pooled_mse_rsq_identity {n sst sse : ℝ} (nPos : 0 < n) (sstPos : 0 < sst) :
    sse / n = (1 - (1 - sse / sst)) * (sst / n) := by
  field_simp [nPos.ne', sstPos.ne']
  ring

/-- Under rounding to the nearest .001, the DCA and no-dynamic rows
of Table 3 of both IMAGE papers cannot share a pooled target variance. -/
theorem weirong_table3_incompatible_pooled_scores
    {variance dcaMSE dcaR noDynMSE noDynR : ℝ} (varianceNonneg : 0 ≤ variance)
    (dcaM : 1.8555 ≤ dcaMSE) (dcaRLower : 0.6085 ≤ dcaR)
    (noDynM : noDynMSE ≤ 1.2195) (noDynRUpper : noDynR ≤ 0.7405)
    (pooledDca : dcaMSE = (1 - dcaR) * variance)
    (pooledNoDyn : noDynMSE = (1 - noDynR) * variance) : False := by
  have lower := mul_le_mul_of_nonneg_right dcaRLower varianceNonneg
  have upper := mul_le_mul_of_nonneg_right noDynRUpper varianceNonneg
  linarith

/-- Starting from a target vector and two prediction vectors, the very same
sample count and centered total sum of squares enter both printed formulas.
The interval contradiction rules out even the indicated one-sided rounding
bounds when the target has positive variance. -/
theorem weirong_no_common_roster {Case : Type*} [Fintype Case] [Nonempty Case]
    (target baseline ablation : Case → ℝ) :
    let n := (Fintype.card Case : ℝ)
    let mean := (∑ i, target i) / n
    let sst := ∑ i, (target i - mean)^2
    let sse := fun forecast : Case → ℝ => ∑ i, (target i - forecast i)^2
    0 < sst → 1.8555 ≤ sse baseline / n → 0.6085 ≤ 1 - sse baseline / sst →
    sse ablation / n ≤ 1.2195 → 1 - sse ablation / sst ≤ 0.7405 → False := by
  dsimp only
  intro positive dcaM dcaR noDynM noDynR
  have count : 0 < (Fintype.card Case : ℝ) := by exact_mod_cast Fintype.card_pos
  exact weirong_table3_incompatible_pooled_scores (div_pos positive count).le
    dcaM dcaR noDynM noDynR (pooled_mse_rsq_identity count positive)
    (pooled_mse_rsq_identity count positive)

/-- IPTC 22865, Dickinson framework-grain classification. If every included
equal-area pixel has one mineral class, summing area shares over all classes
yields one for every nonempty selection. Point-count and area supports have
to be matched explicitly before comparing their estimates. -/
theorem sandstone_class_shares_sum_one {Pixel Mineral : Type*}
    [Fintype Mineral] [DecidableEq Mineral] (pixels : Finset Pixel) (hp : pixels.Nonempty)
    (label : Pixel → Mineral) :
    (∑ m : Mineral, (∑ p ∈ pixels, if label p = m then (1 : ℚ) else 0) /
      pixels.card) = 1 := by
  have hc : (pixels.card : ℚ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hp).ne'
  rw [← Finset.sum_div, Finset.sum_comm]
  simp
  exact div_self hc

/-- A marginal contribution in a feature order, as used by the permutation
form of the SHAP allocation. The coalition is the set of prior features. -/
noncomputable def marginalSum {Feature : Type*} [DecidableEq Feature] (v : Finset Feature → ℝ) :
    Finset Feature → List Feature → ℝ
  | _, [] => 0
  | known, f :: rest =>
    (v (insert f known) - v known) + marginalSum v (insert f known) rest

/-- Petroleum Science Eqs. (1)–(2). Along every complete order, the sum of
the feature contributions equals the prediction increment. -/
theorem shap_marginals_telescope {Feature : Type*} [DecidableEq Feature]
    (v : Finset Feature → ℝ) (order : List Feature) (known : Finset Feature) :
    marginalSum v known order = v (known ∪ order.toFinset) - v known := by
  induction order generalizing known with
  | nil => simp [marginalSum]
  | cons f rest ih =>
    simp only [marginalSum, ih, List.toFinset_cons]
    have h : insert f known ∪ rest.toFinset = known ∪ insert f rest.toFinset := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    rw [h]
    ring

/-- Average marginal totals over a nonempty finite collection of complete
orders. Uniform averaging over all permutations is the permutation
form of Shapley efficiency. -/
theorem shap_complete_order_average {Feature Order : Type*} [DecidableEq Feature]
    [Fintype Order] [Nonempty Order] (v : Finset Feature → ℝ)
    (features : Finset Feature) (ordering : Order → List Feature)
    (complete : ∀ i, (ordering i).toFinset = features) :
    (∑ i, marginalSum v ∅ (ordering i)) / (Fintype.card Order : ℝ) =
      v features - v ∅ := by
  have count : (Fintype.card Order : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [shap_marginals_telescope, complete, nsmul_eq_mul]
  field_simp [count]

/-- Volve §§2.3–2.5. A z-score inverse transform does not restore positivity:
a nonzero fused feature admits readout weights giving a *physical-unit*
prediction of minus one standard deviation at any given mean and scale. -/
theorem volve_affine_decode_negative {Index : Type*} [Fintype Index]
    (feature : Index → ℝ) (active : Index) (present : feature active ≠ 0)
    (mean scale : ℝ) (positiveScale : 0 < scale) :
    ∃ weights : Index → ℝ,
      mean + scale * (∑ i, weights i * feature i) = -scale := by
  classical
  refine ⟨fun i => if i = active then (-mean / scale - 1) / feature active else 0, ?_⟩
  simp [ite_mul, present]
  field_simp [positiveScale.ne']
  ring

/-- Chinese sedimentology conference, Table 4. The unweighted means across
the 13 printed configurations lie in the rounding cells for the three
reported test accuracies. Each input below is in percentage points. -/
theorem core_facies_reported_configuration_means :
    let knn : ℚ := (94.62+96.07+98.03+95.38+93.85+97.17+98.85+96.35+97.88+95.77+100+95.96+99.55)/13
    let mrgc : ℚ := (94.78+96.18+97.81+95.04+94.85+95.37+95.38+93.65+97.31+92.88+99.23+93.27+99.86)/13
    let ann : ℚ := (94.45+95.54+96.37+95.57+95.74+94.15+81.92+85.38+85.58+84.23+85.19+86.35+96.32)/13
    |knn - 96.88| < 0.005 ∧ |mrgc - 95.82| < 0.005 ∧ |ann - 90.52| < 0.005 := by
  norm_num

/-- Weak faults, Fig. 2, and EAGE Fig. 1. Fix a registered survey volume
and use the papers' strict greater-than assignment (ties assigned to 0
here). Lowering k can only add positives. The added set is precisely the
half-open threshold band on the same volume. -/
theorem ant_tracking_threshold_band {Voxel : Type*} (survey : Set Voxel)
    (score : Voxel → ℝ) (lower upper : ℝ) (ordered : lower ≤ upper) :
    let label := fun k => {x ∈ survey | k < score x}
    label upper ⊆ label lower ∧
      label lower \ label upper = {x ∈ survey | lower < score x ∧ score x ≤ upper} := by
  dsimp only
  constructor
  · intro x hx
    exact ⟨hx.1, ordered.trans_lt hx.2⟩
  · ext x
    change ((x ∈ survey ∧ lower < score x) ∧ ¬(x ∈ survey ∧ upper < score x)) ↔ _
    constructor
    · rintro ⟨⟨inVolume, above⟩, below⟩
      exact ⟨inVolume, above, le_of_not_gt (fun h => below ⟨inVolume, h⟩)⟩
    · rintro ⟨inVolume, above, below⟩
      exact ⟨⟨inVolume, above⟩, fun h => (not_lt_of_ge below) h.2⟩

/-- Right-going plane mode in a homogeneous whole-space medium, sampled at
an interior event. With velocity profile V(t−s x), the strain perturbation
is −s V(t−s x), as obtained from a traveling displacement. Initial velocity
and strain are the same expressions at t=0. There is no reflected mode.
Stress equals the directional stiffness times strain. -/
structure PlaneMode (rho stiffness slowness : ℝ) where
  profile : ℝ → ℝ
  time : ℝ
  position : ℝ
  slope : ℝ
  differentiableAtPhase : HasDerivAt profile slope (time - slowness * position)
  varying : slope ≠ 0
  momentum : rho * deriv (fun t => profile (t - slowness * position)) time =
    deriv (fun x => (-stiffness * slowness) * profile (time - slowness * x)) position

/-- Local momentum balance and the constitutive law determine the modulus
from slowness at an event with nonconstant velocity profile. -/
theorem stiffness_of_plane_mode {rho stiffness slowness : ℝ}
    (wave : PlaneMode rho stiffness slowness) (speed : 0 < slowness) :
    rho / slowness^2 = stiffness := by
  have timeDerivative := (wave.differentiableAtPhase.comp_sub_const
    wave.time (slowness * wave.position)).deriv
  have spatialPhase : HasDerivAt (fun x : ℝ => wave.time - slowness * x)
      (-slowness) wave.position := by
    simpa using ((hasDerivAt_id' wave.position).const_mul slowness).const_sub wave.time
  have spatialProfile : HasDerivAt
      (fun x : ℝ => wave.profile (wave.time - slowness * x))
      (wave.slope * (-slowness)) wave.position :=
    wave.differentiableAtPhase.comp wave.position spatialPhase
  have traction := (spatialProfile.const_mul (-stiffness * slowness)).deriv
  have balance := wave.momentum
  rw [timeDerivative, traction] at balance
  have scaled : rho * wave.slope = (stiffness * slowness^2) * wave.slope := by
    rw [balance]
    ring
  exact (div_eq_iff (pow_ne_zero _ speed.ne')).mpr (mul_right_cancel₀ wave.varying scaled)

/-- EPBP–OSDU §3.1 Eqs. (1), (3). Apply linear momentum balance to the
longitudinal and transverse modes of the same homogeneous isotropic medium.
p and s are positive P and S slownesses (time/length), rho is density.
Use the standard isotropic constitutive expressions for bulk modulus,
Poisson ratio and Young modulus in terms of the Lamé parameters. -/
theorem dynamic_moduli_from_wave_balance
    {rho p s lame shear : ℝ}
    (rhoPos : 0 < rho) (pPos : 0 < p) (sPos : 0 < s) (separated : p^2 < s^2)
    (longitudinal : PlaneMode rho (lame + 2 * shear) p)
    (transverse : PlaneMode rho shear s) :
    shear = rho / s^2 ∧
    lame + 2 * shear / 3 = rho / p^2 - 4 * (rho / s^2) / 3 ∧
    lame / (2 * (lame + shear)) = (s^2 - 2 * p^2) / (2 * (s^2 - p^2)) ∧
    shear * (3 * lame + 2 * shear) / (lame + shear) =
        rho * (3 * s^2 - 4 * p^2) / (s^2 * (s^2 - p^2)) := by
  have hp := stiffness_of_plane_mode longitudinal pPos
  have hs := (stiffness_of_plane_mode transverse sPos).symm
  have hl : lame = rho / p^2 - 2 * (rho / s^2) := by linarith
  have diff : s^2 - p^2 ≠ 0 := (sub_pos.mpr separated).ne'
  have reduced : rho / p^2 - 2 * (rho / s^2) + rho / s^2 =
      rho * (s^2 - p^2) / (p^2 * s^2) := by
    field_simp [pPos.ne', sPos.ne']
    ring
  rw [hs, hl, reduced]
  refine ⟨rfl, by ring, ?_, ?_⟩
  all_goals
    field_simp [pPos.ne', sPos.ne', rhoPos.ne', diff]
  all_goals ring

/-- EAGE Eq. (2), soft Dice. For scores in [0,1] and binary reference
labels, each voxel contributes at most the sum of score and label to twice
their product. A nonempty total yields loss in [0,1]. -/
theorem attention_fault_dice_loss_bounds {Voxel : Type*} [Fintype Voxel]
    (score truth : Voxel → ℝ) (bounded : ∀ i, 0 ≤ score i ∧ score i ≤ 1)
    (binary : ∀ i, truth i = 0 ∨ truth i = 1)
    (positive : 0 < (∑ i, score i) + ∑ i, truth i) :
    let loss := 1 - 2 * (∑ i, score i * truth i) / ((∑ i, score i) + ∑ i, truth i)
    0 ≤ loss ∧ loss ≤ 1 := by
  dsimp only
  have overlap : 0 ≤ ∑ i, score i * truth i := by
    apply Finset.sum_nonneg
    intro i _
    rcases binary i with h | h <;> simp [h, (bounded i).1]
  have twice : 2 * (∑ i, score i * truth i) ≤ (∑ i, score i) + ∑ i, truth i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases binary i with h | h <;> rw [h] <;> nlinarith [(bounded i).1, (bounded i).2]
  have upper := (div_le_iff₀ positive).mpr (by simpa using twice :
    2 * (∑ i, score i * truth i) ≤ 1 * ((∑ i, score i) + ∑ i, truth i))
  have lower := div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) overlap) positive.le
  exact ⟨by linarith, by linarith⟩

#print axioms fayetteville_production_from_pressure
#print axioms marcellus_phase_identifiability
#print axioms marcellus_printed_scenarios
#print axioms core_accuracy_from_printed_supports
#print axioms core_table2_requires_scoring_roster
#print axioms petro_part_of_does_not_entail_subclass
#print axioms brf_thickness_uncertainty
#print axioms pooled_mse_rsq_identity
#print axioms weirong_table3_incompatible_pooled_scores
#print axioms weirong_no_common_roster
#print axioms sandstone_class_shares_sum_one
#print axioms shap_marginals_telescope
#print axioms shap_complete_order_average
#print axioms volve_affine_decode_negative
#print axioms core_facies_reported_configuration_means
#print axioms ant_tracking_threshold_band
#print axioms stiffness_of_plane_mode
#print axioms dynamic_moduli_from_wave_balance
#print axioms attention_fault_dice_loss_bounds

end GeoLean.Statistics.XiaoLearningDerivations
