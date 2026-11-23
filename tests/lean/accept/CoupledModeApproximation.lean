import GeoLean.UQ.CoupledModeApproximation

namespace GeoLean.CoupledModeApproximationFixture

open GeoLean.UQ.CoupledModeApproximation
open GeoLean.UQ.CalibratedPosteriorBounds (Contains)

private def broad : MassPair := ⟨(0, 2), (0, 2)⟩
private def bounded : Approximation := ⟨⟨1, 1 / 4⟩, ⟨3 / 2, 1 / 4⟩⟩
private def narrowed : Projection := ⟨⟨(3 / 4, 5 / 4), (5 / 4, 7 / 4)⟩, .conditional (3 / 10, 1 / 2)⟩

theorem projected_order_encloses_actual :
    replay broad bounded = some narrowed ∧ narrowed.Sound 1 (3 / 2) := by
  have original : broad.Bounds 1 (3 / 2) := by constructor <;> constructor <;> norm_num [broad]
  have event : bounded.event.Warranted 1 := by norm_num [Estimate.Warranted, bounded]
  have other : bounded.other.Warranted (3 / 2) := by norm_num [Estimate.Warranted, bounded]
  obtain ⟨result, replayed, holds⟩ := replay_sound original event other
  have expected : replay broad bounded = some narrowed := by decide +kernel
  exact ⟨expected, (Option.some.inj (replayed.symm.trans expected)) ▸ holds⟩

private def zero : Approximation := ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
private def unresolved : Approximation := ⟨⟨1 / 4, 1 / 4⟩, ⟨1 / 4, 1 / 4⟩⟩

theorem no_probability_from_possible_zero :
    replay broad zero = some ⟨⟨(0, 0), (0, 0)⟩, .zeroEvidence⟩ ∧
    replay broad unresolved = some ⟨⟨(0, 1 / 2), (0, 1 / 2)⟩, .normalizerUnresolved⟩ := by decide +kernel

theorem incompatible_approximation_refused :
    replay broad ⟨⟨3, 0⟩, ⟨1, 0⟩⟩ = none ∧
    replay broad ⟨⟨1, -1 / 4⟩, ⟨1, 0⟩⟩ = none := by decide +kernel

#print axioms projected_order_encloses_actual
#print axioms no_probability_from_possible_zero
#print axioms incompatible_approximation_refused

end GeoLean.CoupledModeApproximationFixture
