import GeoLean.Statistics.FiniteConditioningProposal

namespace GeoLean.FiniteConditioningFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.FiniteConditioning
open scoped BigOperators

private def jointWeight (parameter observed : Bool) : ℚ :=
  if parameter = observed then 3 / 8 else 1 / 8

private def joint : Joint Bool Bool where
  mass := jointWeight
  nonnegative := by
    intro parameter observed
    cases parameter <;> cases observed <;> norm_num [jointWeight]
  normalized := by norm_num [Fintype.sum_bool, jointWeight]

private def full : Selection Bool Bool := .full true
private def summary : Selection Bool Unit := .summary (fun _ => ()) ()
private def binaryDistance (left right : Bool) : ℚ := if left = right then 0 else 1
private def approximate (tolerance : ℚ) : Selection Bool Bool := .approximate id true binaryDistance tolerance

private def fullPosterior : Posterior joint full := ⟨by decide +kernel⟩
private def coarse : Posterior joint summary := ⟨by decide +kernel⟩
private def exactNeighbourhood : Posterior joint (approximate 0) := ⟨by decide +kernel⟩
private def wideNeighbourhood : Posterior joint (approximate 1) := ⟨by decide +kernel⟩

private def high : Finset Bool := {true}

theorem full_summary_and_tolerance_probabilities :
    fullPosterior.query high = 3 / 4 ∧ coarse.query high = 1 / 2 ∧
    exactNeighbourhood.query high = 3 / 4 ∧ wideNeighbourhood.query high = 1 / 2 := by
  decide +kernel

theorem conditioning_events_preserve_the_selected_information :
    full.event = {true} ∧ summary.event = Finset.univ ∧
    (approximate 0).event = {true} ∧ (approximate 1).event = Finset.univ := by
  decide +kernel

private def prior (parameter : Bool) : ℚ := ∑ y, joint.mass parameter y

private def rank (truth returned tie : Bool) : Bool :=
  if truth = returned then tie else truth

/-- One posterior draw was requested. This diagnostic tries a draw from the
marginal prior instead. Equal samples have an independent fair rank tie. -/
private def marginalRank (registered : Bool) : ℚ :=
  ∑ truth, ∑ observation, ∑ returned, ∑ tie,
    if rank truth returned tie = registered then
      joint.mass truth observation * prior returned * (1 / 2) else 0

private def conditionalRank (observation registered : Bool) : ℚ :=
  (∑ truth, ∑ returned, ∑ tie,
    if rank truth returned tie = registered then
      joint.mass truth observation * prior returned * (1 / 2) else 0) / joint.evidence {observation}

theorem uniform_marginal_ranks_coexist_with_wrong_conditioning :
    marginalRank false = 1 / 2 ∧ marginalRank true = 1 / 2 ∧
    prior true = 1 / 2 ∧ fullPosterior.query high = 3 / 4 ∧
    prior true ≠ fullPosterior.query high ∧ conditionalRank true true = 5 / 8 := by
  decide +kernel

private def fullSupport : Proposal joint full.event where
  mass parameter := if parameter then 1 / 4 else 3 / 4
  nonnegative := by
    intro parameter
    cases parameter <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]
  supports := by
    intro parameter _
    cases parameter <;> norm_num

theorem no_proposal_can_drop_a_positive_conditioned_mode :
    ¬ ∃ proposal : Proposal joint full.event, proposal.mass true = 0 := by
  rintro ⟨proposal, truncated⟩
  have positive : 0 < joint.atom full.event true := by decide +kernel
  have support := proposal.supports true positive
  rw [truncated] at support
  exact (lt_irrefl 0) support

theorem importance_weighting_recovers_full_posterior :
    (∑ parameter ∈ high, fullSupport.mass parameter * fullSupport.weight parameter) /
      (∑ parameter, fullSupport.mass parameter * fullSupport.weight parameter) = 3 / 4 := by
  rw [fullSupport.exact_posterior fullPosterior high]
  exact full_summary_and_tolerance_probabilities.1

private def run (proposalOriginal runOriginal finiteWarrant numericWarrant : SourceIndex) : RunEstimate fullPosterior high where
  proposal := fullSupport
  proposalOriginal := proposalOriginal
  runOriginal := runOriginal
  finiteErrorWarrant := finiteWarrant
  numericalWarrant := numericWarrant
  momentEstimate := 1 / 3
  normalizerEstimate := 5 / 12
  minimumNormalizer := 5 / 12
  momentError := 1 / 24
  normalizerError := 1 / 12
  numericalError := 1 / 100
  reported := 79 / 100
  minimum_positive := by decide +kernel
  minimum_le_estimate := by decide +kernel
  exact_moment_error := by decide +kernel
  exact_normalizer_error := by decide +kernel
  exact_numerical_error := by decide +kernel

theorem finite_run_error_bounds_the_selected_full_query
    (proposalOriginal runOriginal finiteWarrant numericWarrant : SourceIndex) :
    let estimate := run proposalOriginal runOriginal finiteWarrant numericWarrant
    |fullPosterior.query high - estimate.reported| ≤ estimate.totalError ∧ estimate.totalError = 31 / 100 := by
  refine ⟨(run proposalOriginal runOriginal finiteWarrant numericWarrant).covers, ?_⟩
  norm_num [run, RunEstimate.totalError]

#print axioms full_summary_and_tolerance_probabilities
#print axioms conditioning_events_preserve_the_selected_information
#print axioms uniform_marginal_ranks_coexist_with_wrong_conditioning
#print axioms no_proposal_can_drop_a_positive_conditioned_mode
#print axioms importance_weighting_recovers_full_posterior
#print axioms finite_run_error_bounds_the_selected_full_query

end GeoLean.FiniteConditioningFixture
