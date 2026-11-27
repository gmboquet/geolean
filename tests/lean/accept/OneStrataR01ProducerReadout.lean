import GeoLean.OneStrata.R01.ProducerReadout
import GeoLean.OneStrata.R01.LinearAgePrior
import GeoLean.OneStrata.R01.ScoreFusion
import GeoLean.OneStrata.R01.TransitionPath
import GeoLean.OneStrata.R01.WindowEligibility

open GeoLean.OneStrata.R01.IntervalReadout
open GeoLean.OneStrata.R01.ProducerReadout

namespace OneStrataProducerReadoutControls

def ages (bin : Fin 2) : ℚ := if bin = 0 then 100 else 200
def tiedWeights (_ : Fin 2) : ℚ := 1 / 2

-- Both tied choices meet nominal mass and include the mean. Their envelopes differ.
theorem equal_weight_cut_changes_reported_endpoints :
    rawBand ages 150 [0] ≠ rawBand ages 150 [1] ∧
      intervalMass ages tiedWeights (rawBand ages 150 [0]) = 1 / 2 ∧
      intervalMass ages tiedWeights (rawBand ages 150 [1]) = 1 / 2 := by decide +kernel

-- The source keeps the supplied center, even when it lies outside the anchor.
theorem center_requires_separate_anchor_check :
    ¬ (⟨100, 110⟩ : AgeBand).Contains 120 ∧
      (anchoredBand ⟨90, 200⟩ ⟨100, 110⟩ 120).Contains 120 := by decide +kernel

-- Clamping can remove half the mass when the original posterior includes
-- support outside the hard anchor.
theorem hard_anchor_can_reduce_reported_mass :
    intervalMass ages tiedWeights (anchoredBand ⟨100, 200⟩ ⟨100, 110⟩ 105) = 1 / 2 ∧
      intervalMass ages tiedWeights ⟨100, 200⟩ = 1 := by decide +kernel

end OneStrataProducerReadoutControls

#print axioms GeoLean.OneStrata.R01.ScoreFusion.weight_eq_exp_of_fused_logit
#print axioms GeoLean.OneStrata.R01.ScoreFusion.sum_probability
#print axioms GeoLean.OneStrata.R01.ScoreFusion.probability_no_context
#print axioms GeoLean.OneStrata.R01.TransitionPath.partition_eq_cut
#print axioms GeoLean.OneStrata.R01.TransitionPath.forward_orderKernel
#print axioms GeoLean.OneStrata.R01.TransitionPath.rateBandKernel_eq_zero_of_elapsed_outside
#print axioms GeoLean.OneStrata.R01.LinearAgePrior.referenceAge_endpoints
#print axioms GeoLean.OneStrata.R01.LinearAgePrior.clampedReferenceAge_antitone
#print axioms GeoLean.OneStrata.R01.LinearAgePrior.centered_gaussian_log_difference
#print axioms GeoLean.OneStrata.R01.LinearAgePrior.stale_prior_can_change_bin_weight
#print axioms GeoLean.OneStrata.R01.ProducerReadout.anchoredBand_mass_of_selected
#print axioms GeoLean.OneStrata.R01.ProducerReadout.anchoredBand_mass_of_support
#print axioms GeoLean.OneStrata.R01.ProducerReadout.anchoredBand_below_nominal
#print axioms GeoLean.OneStrata.R01.ProducerReadout.anchoredBand_inside_fixed
#print axioms OneStrataProducerReadoutControls.equal_weight_cut_changes_reported_endpoints
#print axioms OneStrataProducerReadoutControls.center_requires_separate_anchor_check
#print axioms OneStrataProducerReadoutControls.hard_anchor_can_reduce_reported_mass
