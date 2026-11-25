import GeoLean.Validation.SharedBiasSource

namespace GeoLean.Validation.SharedBiasSource

open SharedBiasPortfolio (World decision decision_compatible_iff decision_contradictory_iff)

private theorem projectWorld_outcome (world : World) :
    (projectWorld world).outcome = world.outcome := by
  cases status : world.inspection <;> simp [projectWorld, World.outcome, status]

private theorem decision_open_iff (worlds : List World) (nonempty : 0 < worlds.length) :
    decision worlds = .openOutcome ↔
      (∃ world ∈ worlds, world.outcome = .openOutcome) ∧
      (∀ world ∈ worlds, world.outcome ≠ .contradictory) := by
  constructor
  · intro unresolved
    have noConflict : ∀ world ∈ worlds, world.outcome ≠ .contradictory := by
      intro world member conflict
      have rejected := (decision_contradictory_iff worlds).mpr ⟨world, member, conflict⟩
      rw [unresolved] at rejected
      cases rejected
    refine ⟨?_, noConflict⟩
    by_contra noOpen
    have allCompatible : ∀ world ∈ worlds, world.outcome = .conditionalCompatible := by
      intro world member
      cases status : world.outcome with
      | contradictory => exact (noConflict world member status).elim
      | openOutcome => exact (noOpen ⟨world, member, status⟩).elim
      | conditionalCompatible => rfl
    have compatible := (decision_compatible_iff worlds).mpr ⟨nonempty, allCompatible⟩
    rw [unresolved] at compatible
    cases compatible
  · rintro ⟨⟨world, member, openWorld⟩, noConflict⟩
    cases status : decision worlds with
    | contradictory =>
        obtain ⟨conflict, retained, incompatible⟩ := (decision_contradictory_iff worlds).mp status
        exact (noConflict conflict retained incompatible).elim
    | openOutcome => rfl
    | conditionalCompatible =>
        have compatible := ((decision_compatible_iff worlds).mp status).2 world member
        rw [openWorld] at compatible
        cases compatible

/-- An accepted original report is open exactly when it retains an unresolved
  required world and no required world carries an established contradiction. -/
theorem Certificate.original_decision_open_iff {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) :
    checked.report.val.decision = .openOutcome ↔
      (∃ result ∈ checked.report.val.worlds, result.outcome = .openOutcome) ∧
      (∀ result ∈ checked.report.val.worlds, result.outcome ≠ .contradictory) := by
  have nonempty : 0 < (checked.opened.val.map Opened.world).length := by
    by_contra missing
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos missing)
    have roster := checked.portfolio.exact_roster
    rw [empty] at roster
    exact checked.portfolio.nonempty roster.symm
  rw [checked.exact_decision, checked.projected, ← List.map_map, decision_open_iff _ nonempty]
  simp only [List.forall_mem_map, projectWorld_outcome]
  constructor
  · rintro ⟨⟨world, retained, unresolved⟩, noConflict⟩
    exact ⟨⟨projectWorld world, List.mem_map.mpr ⟨world, retained, rfl⟩,
      (projectWorld_outcome world).trans unresolved⟩, noConflict⟩
  · rintro ⟨⟨result, projected, unresolved⟩, noConflict⟩
    obtain ⟨world, retained, rfl⟩ := List.mem_map.mp projected
    exact ⟨⟨world, retained, (projectWorld_outcome world).symm.trans unresolved⟩, noConflict⟩

#print axioms Certificate.original_decision_open_iff

end GeoLean.Validation.SharedBiasSource
