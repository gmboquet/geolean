import GeoLean.Dynamics.QuadraticReactionCoarseGraining

namespace GeoLean.QuadraticReactionCoarseGrainingFixture

open GeoLean.Dynamics.QuadraticReactiveTransport GeoLean.Dynamics.QuadraticReactionCoarseGraining

private def reaction : Reaction := ⟨0, 1, 1, 1 / 4⟩
private def original : Inputs := ⟨⟨"common-quadratic-rate", 21⟩, ⟨"aggregate-prior-masses", 21⟩,
  ⟨"retained-spread-upper", 21⟩, reaction, 17 / 4, 3, 7 / 4⟩
private def selected : Selection := ⟨original, ⟨1, 1 / 4, 5, 7 / 4⟩, 13 / 100⟩
private def report : Report := ⟨⟨3, 17 / 4, 3 / 2⟩,
  ⟨49 / 256, 49 / 256, 17 / 256, 33 / 128, 33 / 256⟩⟩

theorem actual_reduced_report_accepted :
    (CheckedReduction.check selected original report).toOption.isSome = true := by
  decide +kernel

private def checked : CheckedReduction selected original report :=
  (CheckedReduction.check selected original report).toOption.get actual_reduced_report_accepted

private noncomputable def priorA : Pair ℝ := ⟨⟨3, 1, 3⟩, ⟨5 / 4, 2, 5 / 4⟩⟩
private noncomputable def finalA : Pair ℝ := ⟨⟨2, 2, 2⟩, ⟨1, 9 / 4, 1⟩⟩
private noncomputable def priorB : Pair ℝ :=
  ⟨⟨10965 / 6724, 1, 10965 / 6724⟩, ⟨4403 / 1681, 2, 4403 / 1681⟩⟩
private noncomputable def finalB : Pair ℝ :=
  ⟨⟨51 / 41, 9325 / 6724, 51 / 41⟩, ⟨74 / 41, 4731 / 1681, 74 / 41⟩⟩

private theorem priorA_compatible : selected.originals.Compatible priorA := by
  constructor <;> norm_num [selected, original, priorA, Pair.mobile, Pair.product, Pair.spread]

private theorem priorB_compatible : selected.originals.Compatible priorB := by
  constructor <;> norm_num [selected, original, priorB, Pair.mobile, Pair.product, Pair.spread]

private theorem resolvedA : Pair.Equations selected.originals.reaction priorA finalA := by
  constructor <;> constructor <;>
    norm_num [selected, original, reaction, priorA, finalA, State.total, Reaction.balance, Reaction.coefficient]

private theorem resolvedB : Pair.Equations selected.originals.reaction priorB finalB := by
  constructor <;> constructor <;>
    norm_num [selected, original, reaction, priorB, finalB, State.total, Reaction.balance, Reaction.coefficient]

theorem both_independent_resolved_endpoints_are_enclosed :
    Enclosure report finalA ∧ Enclosure report finalB :=
  ⟨(checked.encloses priorA_compatible resolvedA).1, (checked.encloses priorB_compatible resolvedB).1⟩

theorem compatible_outcomes_have_distinct_means :
    finalA.averageConcentration = 3 / 2 ∧ finalB.averageConcentration = 125 / 82 ∧
      |(report.state.concentration : ℝ) - finalB.averageConcentration| = 1 / 41 := by
  norm_num [finalA, finalB, report, Pair.averageConcentration]

theorem coarse_concentration_radius_retains_both_errors :
    report.errors.closureRadius = 49 / 256 ∧ report.errors.solverResidual = 17 / 256 ∧
      report.errors.concentrationRadius = 33 / 256 ∧
      report.errors.concentrationRadius ≤ selected.maximumMeanError := by
  decide +kernel

private def reason (demand : Selection) (inputs : Inputs) (output : Report) :
    Option GeoLean.Dynamics.QuadraticReactionCoarseGraining.Failure :=
  match CheckedReduction.check demand inputs output with
  | .error failure => some failure
  | .ok _ => none

#guard reason selected {original with priorSpread := ⟨"foreign-memory", 14⟩} report ==
  some .originalMismatch
#guard reason selected {original with spreadUpper := 0} report == some .originalMismatch
#guard reason selected {original with reaction := {reaction with rate := 1 / 8}} report ==
  some .originalMismatch
#guard reason {selected with domain := {selected.domain with maximumDuration := 1 / 2}} original report ==
  some .outsideDeclaredDomain
#guard reason {selected with domain := {selected.domain with maximumCoefficient := 1 / 8}} original report ==
  some .outsideDeclaredDomain
#guard reason {selected with domain := {selected.domain with maximumPriorSpread := 1}} original report ==
  some .outsideDeclaredDomain
#guard reason selected original {report with errors := {report.errors with closureCenter := 0, closureRadius := 0}} ==
  some .reportMismatch
#guard reason selected original {report with state := {report.state with product := 3}} ==
  some .reportMismatch
#guard reason selected original {report with state := {report.state with concentration := 125 / 82}} ==
  some .reportMismatch
#guard reason {selected with maximumMeanError := 1 / 8} original report ==
  some .requestedAccuracyExceeded

#print axioms actual_reduced_report_accepted
#print axioms both_independent_resolved_endpoints_are_enclosed
#print axioms compatible_outcomes_have_distinct_means
#print axioms coarse_concentration_radius_retains_both_errors

end GeoLean.QuadraticReactionCoarseGrainingFixture
