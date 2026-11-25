import GeoLean.Validation.SharedBiasSource

namespace GeoLean.OriginalSharedBiasPortfolioScope

open GeoLean.Validation

/-- A compatible report retains every required world and each world has a
  compatible, complete observation roster. -/
theorem compatible_requires_complete_original_worlds {originals pins approved limits bits}
    (checked : SharedBiasSource.Certificate originals pins approved limits bits)
    (compatible : checked.report.val.decision = .conditionalCompatible) :
    0 < checked.report.val.worlds.length ∧
      ∀ result ∈ checked.report.val.worlds, result.outcome = .conditionalCompatible ∧ result.missing = [] := by
  rw [checked.exact_decision] at compatible
  obtain ⟨nonempty, allCompatible⟩ := (SharedBiasPortfolio.decision_compatible_iff _).mp compatible
  rw [checked.projected]
  refine ⟨by simpa only [List.length_map] using nonempty, ?_⟩
  intro result member
  obtain ⟨opened, retained, rfl⟩ := List.mem_map.mp member
  have agrees := allCompatible opened.world (List.mem_map.mpr ⟨opened, retained, rfl⟩)
  change (SharedBiasSource.projectWorld opened.world).outcome = .conditionalCompatible ∧
    (SharedBiasSource.projectWorld opened.world).missing = []
  unfold SharedBiasSource.projectWorld
  cases replay : opened.world.inspection with
  | none => simp [SharedBiasPortfolio.World.outcome, replay] at agrees
  | some inspection =>
      have verified : (SharedBiasWorld.report opened.world.registration inspection.slots).outcome =
          .conditionalCompatible := by
        simpa [SharedBiasPortfolio.World.outcome, replay] using agrees
      exact ⟨verified, ((SharedBiasWorld.outcome_compatible_iff _ _).mp verified).2⟩

#print axioms compatible_requires_complete_original_worlds

end GeoLean.OriginalSharedBiasPortfolioScope
