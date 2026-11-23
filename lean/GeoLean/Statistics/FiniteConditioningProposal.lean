import GeoLean.Statistics.FiniteConditioning

/-! Importance correction and finite-run error for the selected conditional query. -/
namespace GeoLean.Statistics.FiniteConditioning

open GeoLean.General (SourceIndex)
open scoped BigOperators

variable {Parameter Observation Summary : Type*} [Fintype Parameter] [Fintype Observation]

/-- The proposal may exclude atoms of zero conditioned mass. -/
structure Proposal (joint : Joint Parameter Observation) (event : Finset Observation) where
  mass : Parameter → ℚ
  nonnegative : ∀ parameter, 0 ≤ mass parameter
  normalized : ∑ parameter, mass parameter = 1
  supports : ∀ parameter, 0 < joint.atom event parameter → 0 < mass parameter

def Proposal.weight {joint : Joint Parameter Observation} {event : Finset Observation}
    (proposal : Proposal joint event) (parameter : Parameter) : ℚ :=
  joint.atom event parameter / proposal.mass parameter

theorem Proposal.corrects_atom {joint : Joint Parameter Observation} {event : Finset Observation}
    (proposal : Proposal joint event) (parameter : Parameter) :
    proposal.mass parameter * proposal.weight parameter = joint.atom event parameter := by
  unfold Proposal.weight
  by_cases positive : 0 < proposal.mass parameter
  · field_simp [positive.ne']
  · have vanishes : joint.atom event parameter = 0 :=
      le_antisymm (le_of_not_gt fun present => positive (proposal.supports parameter present))
        (joint.atom_nonnegative event parameter)
    simp [vanishes]

theorem Proposal.exact_normalizer {joint : Joint Parameter Observation} {event : Finset Observation}
    (proposal : Proposal joint event) :
    (∑ parameter, proposal.mass parameter * proposal.weight parameter) = joint.evidence event := by
  simp [Proposal.corrects_atom, Joint.evidence]

theorem Proposal.exact_moment {joint : Joint Parameter Observation} {event : Finset Observation}
    (proposal : Proposal joint event) (parameters : Finset Parameter) :
    (∑ parameter ∈ parameters, proposal.mass parameter * proposal.weight parameter) =
      joint.query parameters event := by
  simp [Proposal.corrects_atom, Joint.query]

variable [DecidableEq Observation] [DecidableEq Summary]
variable {joint : Joint Parameter Observation} {selection : Selection Observation Summary}

theorem Posterior.query_unit (posterior : Posterior joint selection) (parameters : Finset Parameter) :
    0 ≤ posterior.query parameters ∧ posterior.query parameters ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun parameter _ => posterior.mass_nonnegative parameter
  · rw [← posterior.mass_normalized]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ parameters)
      (fun parameter _ _ => posterior.mass_nonnegative parameter)

theorem Posterior.query_ratio (posterior : Posterior joint selection) (parameters : Finset Parameter) :
    posterior.query parameters = joint.query parameters selection.event / joint.evidence selection.event := by
  rw [posterior.exact_joint_probability_ratio, ← joint.query_is_joint_event]

theorem Proposal.exact_posterior (proposal : Proposal joint selection.event)
    (posterior : Posterior joint selection) (parameters : Finset Parameter) :
    (∑ parameter ∈ parameters, proposal.mass parameter * proposal.weight parameter) /
      (∑ parameter, proposal.mass parameter * proposal.weight parameter) = posterior.query parameters := by
  rw [proposal.exact_moment, proposal.exact_normalizer, posterior.query_ratio]

/-- The proofs of finite-run and numerical accuracy are separate premises on the
declared proposal and exact query. The original identities travel with them. -/
structure RunEstimate (posterior : Posterior joint selection) (parameters : Finset Parameter) where
  proposal : Proposal joint selection.event
  proposalOriginal : SourceIndex
  runOriginal : SourceIndex
  finiteErrorWarrant : SourceIndex
  numericalWarrant : SourceIndex
  momentEstimate : ℚ
  normalizerEstimate : ℚ
  minimumNormalizer : ℚ
  momentError : ℚ
  normalizerError : ℚ
  numericalError : ℚ
  reported : ℚ
  minimum_positive : 0 < minimumNormalizer
  minimum_le_estimate : minimumNormalizer ≤ normalizerEstimate
  exact_moment_error :
    |(∑ parameter ∈ parameters, proposal.mass parameter * proposal.weight parameter) - momentEstimate| ≤ momentError
  exact_normalizer_error :
    |(∑ parameter, proposal.mass parameter * proposal.weight parameter) - normalizerEstimate| ≤ normalizerError
  exact_numerical_error : |momentEstimate / normalizerEstimate - reported| ≤ numericalError

def RunEstimate.totalError {posterior : Posterior joint selection} {parameters : Finset Parameter}
    (run : RunEstimate posterior parameters) : ℚ :=
  (run.momentError + run.normalizerError) / run.minimumNormalizer + run.numericalError

theorem RunEstimate.covers {posterior : Posterior joint selection} {parameters : Finset Parameter}
    (run : RunEstimate posterior parameters) :
    |posterior.query parameters - run.reported| ≤ run.totalError := by
  let exactMoment := joint.query parameters selection.event
  let exactNormalizer := joint.evidence selection.event
  let q := posterior.query parameters
  have qRatio : q = exactMoment / exactNormalizer := posterior.query_ratio parameters
  have positive := run.minimum_positive.trans_le run.minimum_le_estimate
  have unit := posterior.query_unit parameters
  have moment : |exactMoment - run.momentEstimate| ≤ run.momentError := by
    simpa only [run.proposal.exact_moment] using run.exact_moment_error
  have normalizer : |exactNormalizer - run.normalizerEstimate| ≤ run.normalizerError := by
    simpa only [run.proposal.exact_normalizer] using run.exact_normalizer_error
  have identity :
      q - run.momentEstimate / run.normalizerEstimate =
        ((exactMoment - run.momentEstimate) + q * (run.normalizerEstimate - exactNormalizer)) /
          run.normalizerEstimate := by
    rw [qRatio]
    have nonzero : exactNormalizer ≠ 0 := posterior.positive_evidence.ne'
    field_simp [nonzero, positive.ne']
    ring
  have fluctuation : |q * (run.normalizerEstimate - exactNormalizer)| ≤ run.normalizerError := by
    have qNonnegative : 0 ≤ q := unit.1
    have qAtMostOne : q ≤ 1 := unit.2
    rw [abs_mul, abs_of_nonneg qNonnegative, abs_sub_comm run.normalizerEstimate exactNormalizer]
    exact (mul_le_of_le_one_left (abs_nonneg _) qAtMostOne).trans normalizer
  have combinedNonnegative : 0 ≤ run.momentError + run.normalizerError :=
    add_nonneg ((abs_nonneg _).trans moment) ((abs_nonneg _).trans normalizer)
  have finite : |q - run.momentEstimate / run.normalizerEstimate| ≤
      (run.momentError + run.normalizerError) / run.minimumNormalizer := by
    rw [identity, abs_div, abs_of_pos positive]
    apply (div_le_div_of_nonneg_right _ positive.le).trans
      (div_le_div_of_nonneg_left combinedNonnegative run.minimum_positive run.minimum_le_estimate)
    exact (abs_add_le _ _).trans (add_le_add moment fluctuation)
  exact (abs_sub_le q _ run.reported).trans (add_le_add finite run.exact_numerical_error)

#print axioms Proposal.corrects_atom
#print axioms Proposal.exact_posterior
#print axioms RunEstimate.covers

end GeoLean.Statistics.FiniteConditioning
