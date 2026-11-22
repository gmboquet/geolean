import GeoLean.Statistics.SplitConformalSource
import GeoLean.Statistics.UniformUnit

/-! A continuous shared-draw split-conformal reference with exact ties. -/
namespace GeoLean.Statistics.ContinuousSplitConformal

open GeoLean.Scientific.Measures (Value)
open GeoLean.Statistics.SplitConformalSource
open MeasureTheory
open scoped unitInterval

def scores (count : ℕ) (draw : I) : Fin count → ℝ := fun _ => draw

theorem scores_measurable (count : ℕ) : Measurable (scores count) :=
  measurable_pi_lambda _ fun _ => measurable_subtype_coe

theorem shared_scores_exchangeable (count : ℕ) :
    Conformal.Exchangeable (UniformUnit.law.map (scores count)) := by
  intro permutation
  have reindex : Measurable (fun s : Fin count → ℝ => fun j => s (permutation j)) := by
    fun_prop
  rw [Measure.map_map reindex (scores_measurable count)]
  rfl

theorem coordinate_no_atom (count : ℕ) (j : Fin count) (value : ℝ) :
    UniformUnit.law {draw | scores count draw j = value} = 0 := by
  by_cases member : value ∈ Set.Icc (0 : ℝ) 1
  · have singleton : {draw | scores count draw j = value} = ({⟨value, member⟩} : Set I) := by
      ext draw
      change (draw : ℝ) = value ↔ draw = ⟨value, member⟩
      exact ⟨fun equal => Subtype.ext equal, fun equal => congrArg Subtype.val equal⟩
    rw [singleton, measure_singleton]
  · have empty : {draw | scores count draw j = value} = (∅ : Set I) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro draw atValue
      change (draw : ℝ) = value at atValue
      exact member (atValue ▸ draw.property)
    rw [empty, measure_empty]

noncomputable def response (selected : Declaration) (_ : Conformal.Index selected.procedure) (draw : I) :
    Value selected.procedure.outputType ℝ := ⟨1 / 2 + (draw : ℝ)⟩

noncomputable def predictor (selected : Declaration) (_ : Conformal.Index selected.procedure) (_ : I) :
    Value selected.procedure.outputType ℝ := ⟨1 / 2⟩

theorem score_exact (selected : Declaration) (draw : I) (i : Conformal.Index selected.procedure) :
    |(response selected i draw).value - (predictor selected i draw).value| =
      scores (selected.procedure.calibration + 1) draw i := by
  change |1 / 2 + (draw : ℝ) - 1 / 2| = (draw : ℝ)
  rw [show (1 / 2 + (draw : ℝ) - 1 / 2) = (draw : ℝ) by ring, abs_of_nonneg draw.property.1]

noncomputable def interpretation (selected : Declaration) (valid : Conformal.Valid selected.procedure) :
    Interpretation (Ω := I) selected where
  split := selected.split
  exact_scope := rfl
  law := UniformUnit.law
  probability := inferInstance
  response := response selected
  predictor := predictor selected
  numerical := predictor selected
  measurable_scores := by
    simp only [score_exact]
    exact (scores_measurable _).aemeasurable
  exchangeable_scores := by
    simp only [score_exact]
    exact shared_scores_exchangeable _
  calibration_error := by
    intro i draw _
    have error : (0 : ℝ) ≤ (selected.procedure.calibrationError : ℝ) := by
      exact_mod_cast valid.2.2.2.2.1
    simpa using error
  test_error := by
    intro draw
    have error : (0 : ℝ) ≤ (selected.procedure.testError : ℝ) := by
      exact_mod_cast valid.2.2.2.2.2.1
    simpa using error

theorem conditional_coverage {selected : Declaration} {report : RiskReport}
    (checked : RiskCertificate selected report) :
    UniformUnit.law.real (interpretation selected checked.admissible).failure ≤ (report.failureUpper : ℝ) :=
  checked.conditional_coverage (interpretation selected checked.admissible)

theorem exact_failure_empty (selected : Declaration) (valid : Conformal.Valid selected.procedure) :
    (interpretation selected valid).failure = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro draw
  change ¬ selected.procedure.rank ≤ Conformal.numericalCount
    (fun j => |(response selected j draw).value - (predictor selected j draw).value|)
    selected.procedure.test selected.procedure.calibrationError selected.procedure.testError
  have scoresExact :
      (fun j => |(response selected j draw).value - (predictor selected j draw).value|) =
        scores (selected.procedure.calibration + 1) draw := funext (score_exact selected draw)
  rw [scoresExact]
  have noStrictRanks : Conformal.lessCount (scores (selected.procedure.calibration + 1) draw)
      selected.procedure.test = 0 := by
    simp [Conformal.lessCount, scores]
  have calibration_nonnegative : 0 ≤ (selected.procedure.calibrationError : ℝ) := by
    exact_mod_cast valid.2.2.2.2.1
  have test_nonnegative : 0 ≤ (selected.procedure.testError : ℝ) := by
    exact_mod_cast valid.2.2.2.2.2.1
  have bounded := Conformal.numerical_rank_bound
    (scores (selected.procedure.calibration + 1) draw) (scores (selected.procedure.calibration + 1) draw)
    selected.procedure.test (selected.procedure.calibrationError : ℝ) (selected.procedure.testError : ℝ)
    (fun _ _ => by simpa only [sub_self, abs_zero] using calibration_nonnegative)
    (by simpa only [sub_self, abs_zero] using test_nonnegative)
  rw [noStrictRanks] at bounded
  have rank_positive := valid.2.2.1
  omega

#print axioms shared_scores_exchangeable
#print axioms coordinate_no_atom
#print axioms score_exact
#print axioms conditional_coverage
#print axioms exact_failure_empty

end GeoLean.Statistics.ContinuousSplitConformal
