import GeoLean.Validation.CoDatumFloodObservation
import GeoLean.Validation.CalibratedPredictionComposition
import GeoLean.Validation.QuantitativeValidationSource

/-! Original residual covariance in water/bed order. The contrast
variance concerns the two errors under their one law. The physical depth
enclosure still requires an independently warranted signed residual band. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open MeasureTheory
open scoped ProbabilityTheory
open QuantitativeValidationSource (CheckedCovariance)
open CalibratedPredictionComposition (Errors)

structure ResidualCovariance where
  water : ℚ
  cross : ℚ
  bed : ℚ
  deriving DecidableEq

def ResidualCovariance.matrix (covariance : ResidualCovariance) : List (List ℚ) :=
  [[covariance.water, covariance.cross], [covariance.cross, covariance.bed]]

def ResidualCovariance.variance (covariance : ResidualCovariance) : ℚ :=
  covariance.water + covariance.bed - 2 * covariance.cross

structure CheckedResidualCovariance where
  entries : ResidualCovariance
  checked : CheckedCovariance entries.matrix

def decodeResidualCovariance (value : GeoLean.Wire.Value) : Option CheckedResidualCovariance := do
  let ⟨original, checked⟩ ← QuantitativeValidationSource.decodeCheckedCovariance value
  match original with
  | [[water, cross], [forward, bed]] =>
    if same : forward = cross then
      let entries : ResidualCovariance := ⟨water, cross, bed⟩
      have restored : [[water, cross], [forward, bed]] = entries.matrix := by
        simp [same, entries, ResidualCovariance.matrix]
      some ⟨entries, restored ▸ checked⟩
    else none
  | _ => none

theorem CheckedResidualCovariance.variance_nonnegative (covariance : CheckedResidualCovariance) :
    0 ≤ covariance.entries.variance := by
  let entries := covariance.entries
  have psd := covariance.checked.math_meaning.1 (fun i => if i.val = 0 then (1 : ℝ) else -1)
  change 0 ≤ QuantitativeValidationSource.quadraticForm
    (fun i j : Fin 2 => QuantitativeValidationSource.matrixEntry entries.matrix i.val j.val)
    (fun i => if i.val = 0 then (1 : ℝ) else -1) at psd
  simp [QuantitativeValidationSource.quadraticForm, Fin.sum_univ_two,
    QuantitativeValidationSource.matrixEntry, CovarianceFactorReplay.entry, ResidualCovariance.matrix] at psd
  have variance : (0 : ℝ) ≤ (entries.water : ℝ) + entries.bed - 2 * entries.cross := by linarith
  exact_mod_cast variance

structure ResidualMeaning {Ω : Type*} [MeasurableSpace Ω] (registered : ResidualCovariance)
    (residual : Ω → Pair ℝ) (law : Measure Ω) : Prop where
  water_mem : MemLp (fun world => (residual world).water) 2 law
  bed_mem : MemLp (fun world => (residual world).bed) 2 law
  water_variance : Var[fun world => (residual world).water; law] = (registered.water : ℝ)
  bed_variance : Var[fun world => (residual world).bed; law] = (registered.bed : ℝ)
  cross_covariance : cov[fun world => (residual world).water, fun world => (residual world).bed; law] =
    (registered.cross : ℝ)

def coDatumErrors {Ω : Type*} (residual : Ω → Pair ℝ) (datum : Ω → ℝ) : Errors Ω :=
  ⟨datum, fun world => (residual world).bed, fun world => (residual world).water, 1, 1⟩

theorem ResidualMeaning.contrast_variance {Ω : Type*} [MeasurableSpace Ω] {law : Measure Ω}
    [IsFiniteMeasure law] {registered : ResidualCovariance} {residual : Ω → Pair ℝ}
    (interpreted : ResidualMeaning registered residual law) (datum : Ω → ℝ) :
    Var[(coDatumErrors residual datum).contrast; law] = (registered.variance : ℝ) := by
  rw [Errors.variance_equal_loadings (coDatumErrors residual datum) rfl interpreted.bed_mem interpreted.water_mem]
  simp only [coDatumErrors, interpreted.water_variance, interpreted.bed_variance, interpreted.cross_covariance,
    ResidualCovariance.variance, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linarith

#print axioms CheckedResidualCovariance.variance_nonnegative
#print axioms ResidualMeaning.contrast_variance

end GeoLean.Validation.CoDatumFloodObservation
