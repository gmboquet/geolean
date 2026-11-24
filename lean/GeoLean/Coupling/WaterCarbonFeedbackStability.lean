import GeoLean.Coupling.WaterCarbonFeedbackRuns
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Exact interval Jacobian of the selected physical Water–Carbon model.
The weighted maximum-norm bound keeps the diagonal derivative signed. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackStability

open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model Term)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (RealPoint Registered)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)

private def derivative (axis : State) (term : Term) : Term :=
  match axis with
  | .water => ⟨term.waterPower - 1, term.carbonPower, term.coefficient * term.waterPower⟩
  | .carbon => ⟨term.waterPower, term.carbonPower - 1, term.coefficient * term.carbonPower⟩

private def sumBand (a b : Band) : Band := (a.1 + b.1, a.2 + b.2)

private def termBand (model : Model) (term : Term) : Band :=
  let lower := term.coefficient * (model.water.domain.1 ^ term.waterPower * model.carbon.domain.1 ^ term.carbonPower)
  let upper := term.coefficient * (model.water.domain.2 ^ term.waterPower * model.carbon.domain.2 ^ term.carbonPower)
  (min lower upper, max lower upper)

def partialBand (model : Model) (terms : List Term) (axis : State) : Band :=
  terms.foldr (fun term acc => sumBand (termBand model (derivative axis term)) acc) (0, 0)

structure Jacobian where
  waterWater : Band
  waterCarbon : Band
  carbonWater : Band
  carbonCarbon : Band
  deriving DecidableEq

def jacobian (model : Model) : Jacobian :=
  ⟨partialBand model model.waterTerms .water, partialBand model model.waterTerms .carbon,
    partialBand model model.carbonTerms .water, partialBand model model.carbonTerms .carbon⟩

private def magnitude (band : Band) : ℚ := max |band.1| |band.2|

def rowUpper (model : Model) (axis : State) : ℚ :=
  let bands := jacobian model
  match axis with
  | .water => bands.waterWater.2 + magnitude bands.waterCarbon * model.carbon.scale / model.water.scale
  | .carbon => bands.carbonCarbon.2 + magnitude bands.carbonWater * model.water.scale / model.carbon.scale

def upper (model : Model) : ℚ := max (rowUpper model .water) (rowUpper model .carbon)

structure Checked (model : Model) : Type where
  waterBox : 0 ≤ model.water.domain.1 ∧ model.water.domain.1 < model.water.domain.2
  carbonBox : 0 ≤ model.carbon.domain.1 ∧ model.carbon.domain.1 < model.carbon.domain.2
  waterScale : 0 < model.water.scale
  carbonScale : 0 < model.carbon.scale

def check (model : Model) : Option (Checked model) :=
  if h : (0 ≤ model.water.domain.1 ∧ model.water.domain.1 < model.water.domain.2) ∧
      (0 ≤ model.carbon.domain.1 ∧ model.carbon.domain.1 < model.carbon.domain.2) ∧
        0 < model.water.scale ∧ 0 < model.carbon.scale then
    some ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  else none

def forRuns {water carbon original} (registered : Registered water carbon original) :
    Option (Checked registered.model) := check registered.model

noncomputable section

def partialValue (terms : List Term) (axis : State) (point : RealPoint) : ℝ :=
  (terms.map (fun term => (derivative axis term).evalReal point)).sum

def line (origin direction : RealPoint) (time : ℝ) : RealPoint :=
  (origin.1 + time * direction.1, origin.2 + time * direction.2)

private theorem affine_mem {band : Band} {start finish phase : ℝ}
    (first : start ∈ realBand band) (last : finish ∈ realBand band) (inside : 0 ≤ phase ∧ phase ≤ 1) :
    start + phase * (finish - start) ∈ realBand band := by
  rw [show start + phase * (finish - start) = (1 - phase) * start + phase * finish by ring]
  have weight := sub_nonneg.mpr inside.2
  constructor
  · calc
      (band.1 : ℝ) = (1 - phase) * (band.1 : ℝ) + phase * (band.1 : ℝ) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left first.1 weight)
        (mul_le_mul_of_nonneg_left last.1 inside.1)
  · calc
      _ ≤ (1 - phase) * (band.2 : ℝ) + phase * (band.2 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left first.2 weight) (mul_le_mul_of_nonneg_left last.2 inside.1)
      _ = _ := by ring

theorem chord_inDomain {model : Model} {start finish : RealPoint} {phase : ℝ}
    (first : model.inDomain start) (last : model.inDomain finish) (inside : 0 ≤ phase ∧ phase ≤ 1) :
    model.inDomain (line start (finish - start) phase) :=
  ⟨affine_mem first.1 last.1 inside, affine_mem first.2 last.2 inside⟩

private theorem termAlong_hasDerivAt (term : Term) (origin direction : RealPoint) (time : ℝ) :
    let point := line origin direction time
    HasDerivAt (fun t => term.evalReal (line origin direction t))
      ((derivative .water term).evalReal point * direction.1 +
        (derivative .carbon term).evalReal point * direction.2) time := by
  have first := ((hasDerivAt_id time).mul_const direction.1).const_add origin.1
  have second := ((hasDerivAt_id time).mul_const direction.2).const_add origin.2
  have firstPower := first.fun_pow term.waterPower
  have secondPower := second.fun_pow term.carbonPower
  have derives := (firstPower.mul secondPower).const_mul (term.coefficient : ℝ)
  convert derives using 1
  · ext t
    simp only [Term.evalReal, line, id_eq, Pi.mul_apply]
    ring
  · simp only [Term.evalReal, derivative, line, one_mul, id_eq, Rat.cast_mul, Rat.cast_natCast]
    ring

theorem fieldAlong_hasDerivAt (terms : List Term) (origin direction : RealPoint) (time : ℝ) :
    let point := line origin direction time
    HasDerivAt (fun t => (terms.map (·.evalReal (line origin direction t))).sum)
      (partialValue terms .water point * direction.1 + partialValue terms .carbon point * direction.2) time := by
  induction terms with
  | nil => simp [partialValue, hasDerivAt_const]
  | cons term rest ih =>
    have step := (termAlong_hasDerivAt term origin direction time).add ih
    simp only [partialValue, List.map_cons, List.sum_cons, add_mul] at step ⊢
    convert step using 1
    ring

private theorem termBand_contains {model : Model} (checked : Checked model) (term : Term)
    {point : RealPoint} (inside : model.inDomain point) : term.evalReal point ∈ realBand (termBand model term) := by
  have waterStart : (0 : ℝ) ≤ (model.water.domain.1 : ℝ) := by exact_mod_cast checked.waterBox.1
  have carbonStart : (0 : ℝ) ≤ (model.carbon.domain.1 : ℝ) := by exact_mod_cast checked.carbonBox.1
  have waterPoint := waterStart.trans inside.1.1
  have carbonPoint := carbonStart.trans inside.2.1
  have lo := mul_le_mul (pow_le_pow_left₀ waterStart inside.1.1 term.waterPower)
    (pow_le_pow_left₀ carbonStart inside.2.1 term.carbonPower)
    (pow_nonneg carbonStart _) (pow_nonneg waterPoint _)
  have hi := mul_le_mul (pow_le_pow_left₀ waterPoint inside.1.2 term.waterPower)
    (pow_le_pow_left₀ carbonPoint inside.2.2 term.carbonPower)
    (pow_nonneg carbonPoint _) (pow_nonneg (waterPoint.trans inside.1.2) _)
  simp only [realBand, Set.mem_Icc, termBand, Term.evalReal, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
  rw [mul_assoc]
  by_cases sign : (0 : ℝ) ≤ term.coefficient
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lo sign),
      (mul_le_mul_of_nonneg_left hi sign).trans (le_max_right _ _)⟩
  · have sign := le_of_not_ge sign
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hi sign),
      (mul_le_mul_of_nonpos_left lo sign).trans (le_max_left _ _)⟩

theorem partialBand_contains {model : Model} (checked : Checked model) (terms : List Term) (axis : State)
    {point : RealPoint} (inside : model.inDomain point) :
    partialValue terms axis point ∈ realBand (partialBand model terms axis) := by
  induction terms with
  | nil => simp [partialValue, partialBand, realBand]
  | cons term rest ih =>
    have head := termBand_contains checked (derivative axis term) inside
    exact ⟨by simpa only [partialValue, partialBand, List.foldr_cons, List.map_cons, List.sum_cons, sumBand, Rat.cast_add]
      using add_le_add head.1 ih.1,
      by simpa only [partialValue, partialBand, List.foldr_cons, List.map_cons, List.sum_cons, sumBand, Rat.cast_add]
        using add_le_add head.2 ih.2⟩

private theorem magnitude_contains {band : Band} {value : ℝ} (bounded : value ∈ realBand band) :
    |value| ≤ (magnitude band : ℝ) := by
  rw [magnitude, Rat.cast_max, Rat.cast_abs, Rat.cast_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans bounded.1),
    bounded.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

private theorem weightedRow_le {model : Model} (checked : Checked model) (terms : List Term)
    {point : RealPoint} (inside : model.inDomain point) (diag off : State) {fromScale toScale : ℚ}
    (fromPositive : 0 < fromScale) (toPositive : 0 < toScale) :
    partialValue terms diag point + |partialValue terms off point| * (fromScale : ℝ) / (toScale : ℝ) ≤
      (((partialBand model terms diag).2 + magnitude (partialBand model terms off) * fromScale / toScale : ℚ) : ℝ) := by
  have diagonal := (partialBand_contains checked terms diag inside).2
  have other := magnitude_contains (partialBand_contains checked terms off inside)
  have scaled := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right other (Rat.cast_nonneg.mpr fromPositive.le)) (Rat.cast_nonneg.mpr toPositive.le)
  simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div] using add_le_add diagonal scaled

theorem Checked.row_bounds {model : Model} (checked : Checked model) {point : RealPoint}
    (inside : model.inDomain point) :
    partialValue model.waterTerms .water point + |partialValue model.waterTerms .carbon point| *
        (model.carbon.scale : ℝ) / (model.water.scale : ℝ) ≤ (upper model : ℝ) ∧
    partialValue model.carbonTerms .carbon point + |partialValue model.carbonTerms .water point| *
        (model.water.scale : ℝ) / (model.carbon.scale : ℝ) ≤ (upper model : ℝ) := by
  have water := weightedRow_le checked model.waterTerms inside .water .carbon checked.carbonScale checked.waterScale
  have carbon := weightedRow_le checked model.carbonTerms inside .carbon .water checked.waterScale checked.carbonScale
  have boundWater : (rowUpper model .water : ℝ) ≤ (upper model : ℝ) := by
    exact_mod_cast (le_max_left (rowUpper model .water) (rowUpper model .carbon))
  have boundCarbon : (rowUpper model .carbon : ℝ) ≤ (upper model : ℝ) := by
    exact_mod_cast (le_max_right (rowUpper model .water) (rowUpper model .carbon))
  exact ⟨water.trans boundWater, carbon.trans boundCarbon⟩

end
end GeoLean.Coupling.WaterCarbonFeedbackStability
