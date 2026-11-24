import GeoLean.General.AuthorityEffects

namespace GeoLean.FiniteHistoricalWorldsFixture

open GeoLean.General

private def studyPin : SourceIndex :=
  ⟨"sha256:d33651720d8ba70cd71d0f4098f8c539b7dcb343a6cd43cf3d53a92315c8ed04", 35⟩
private def chronologyPin : SourceIndex :=
  ⟨"sha256:bc4f102e8ba4cfa990906cabe8ded0090734d8f386349e4cbdd14a44ed6d1a33", 41⟩
private def physicsPin : SourceIndex :=
  ⟨"sha256:042ab636f3a59579415d10a80c6dbd0e61546ed60e27f0d1b6237575f8b82506", 38⟩
private def observationPin : SourceIndex :=
  ⟨"sha256:026d592ab1bb17fb9eedccea4512f8fa433cbd94d5fba465d485794113b0ad14", 41⟩
private def samplingPin : SourceIndex :=
  ⟨"sha256:e1206d7b4c975a52dbccaedb59a693beb56d6538b2c599cb997e2d4837db6de5", 39⟩
private def heldOutPin : SourceIndex :=
  ⟨"sha256:173a5eee73fc60433463adbe24b7c24391337c3ab183c979be0150340281bda3", 37⟩
private def designPin : SourceIndex :=
  ⟨"sha256:f5de3e278039c898565152a9d7df51563407f854f97350bf24322a93db0bba5b", 39⟩
private def warrantPin : SourceIndex :=
  ⟨"sha256:3ef5454d1d0c7c73ef7b1136101b9ddacadd96c8a3c633e0d92339382f033aa7", 48⟩

private def clockAdmissible (world : Nat) : Bool := world != 2
private def ageAdmissible (world : Nat) : Bool := decide (world ≤ 5)
private def commonFit (world : Nat) : ℚ := if world = 4 then 1 / 4 else 3 / 4
private def climate : String := "climate-forcing"

private def study : HistoricalWorldClass Nat where
  source := studyPin
  worlds := [0, 1, 2, 3, 4, 5]
  chronology := ⟨chronologyPin, fun world => clockAdmissible world && ageAdmissible world⟩
  physics := ⟨physicsPin, fun world => world != 3⟩
  observation := ⟨observationPin, fun world => commonFit world == 3 / 4⟩
  sampling := ⟨samplingPin, fun world => world != 5⟩
  target := fun world => if world = 0 then 4 else 3
  mechanism := fun world => if world = 0 then climate else "preservation-shift"
  precedes := fun world => decide (10 < (if world = 0 then 20 else 19 : Nat))
  predicts := fun world => decide ((1 / 2 : ℚ) ≤ commonFit world)

private def heldOut : HistoricalReading Nat :=
  ⟨studyPin, heldOutPin, 1 / 20, fun world => if world = 0 then 1 / 20 else 0⟩

private def controlled : HistoricalIntervention Nat :=
  ⟨studyPin, designPin, warrantPin, climate, fun world => world == 0,
    fun world => if world = 0 then 4 else 3, fun world => if world = 0 then 6 else 3⟩

private def effectClaim : HistoricalClaim := .interventionEffect climate designPin 2

theorem original_pair_has_equal_fit_and_distinct_outputs :
    study.compatible none = [0, 1] ∧ commonFit 0 = commonFit 1 ∧
    study.check none none .temporalPrecedence = true ∧
    study.check none none .predictiveFit = true ∧
    study.check none none (.identifiedSet [4, 3]) = true := by decide +kernel

theorem original_identified_set_contains_exact_actual_targets :
    study.compatible none ≠ [] ∧ ∀ value, value ∈ ([4, 3] : List ℚ) ↔
      ∃ world ∈ study.compatible none, study.target world = value :=
  HistoricalWorldClass.check_identified_set original_pair_has_equal_fit_and_distinct_outputs.2.2.2.2

theorem held_out_marker_narrows_and_falsifies_a_rival :
    study.compatible (some heldOut) = [0] ∧
    study.check (some heldOut) none (.identifiedSet [4]) = true ∧
    study.compatible (some heldOut) ≠ [] ∧
    ∃ rival ∈ study.baseline.admittedStates,
      study.mechanism rival ≠ climate ∧ heldOut.predicted rival ≠ heldOut.observed := by
  have preferred : study.check (some heldOut) none (.preferredMechanism climate) = true := by decide +kernel
  obtain ⟨nonempty, _, ⟨selected, exact, rival, compatible, rivalMechanism, conflict⟩⟩ :=
    HistoricalWorldClass.check_preferred_excludes_rival preferred
  cases Option.some.inj exact
  exact ⟨by decide +kernel, by decide +kernel, nonempty, rival, compatible, rivalMechanism, conflict⟩

theorem controlled_design_proves_conditional_effect :
    study.compatible (some heldOut) ≠ [] ∧
    ∀ world ∈ study.compatible (some heldOut), controlled.applies world = true ∧
      controlled.treated world - controlled.control world = 2 := by
  have accepted : study.check (some heldOut) (some controlled) effectClaim = true := by decide +kernel
  obtain ⟨nonempty, selected, exact, _, _, _, support⟩ := HistoricalWorldClass.check_intervention_effect accepted
  cases Option.some.inj exact
  exact ⟨nonempty, support⟩

theorem reordered_chronology_conditions_preserve_identification :
    let reordered := {study with chronology := ⟨chronologyPin,
      fun world => ageAdmissible world && clockAdmissible world⟩}
    reordered.compatible none = study.compatible none ∧
      reordered.check none none (.identifiedSet [3, 4]) = true ∧
      reordered.check (some heldOut) none (.identifiedSet [4]) = true := by decide +kernel

theorem precedence_and_fit_do_not_qualify_point_or_causality :
    study.check none none (.identifiedSet [4]) = false ∧
    study.check none none (.preferredMechanism climate) = false ∧
    study.check none (some controlled) effectClaim = false := by decide +kernel

theorem foreign_reused_and_uninformative_readings_refused :
    let reused := {heldOut with source := {observationPin with bytes := observationPin.bytes + 1}}
    study.check (some {heldOut with study := physicsPin}) none (.preferredMechanism climate) = false ∧
    study.check (some reused) none (.preferredMechanism climate) = false ∧
    study.check (some {heldOut with predicted := fun _ => 1 / 20}) none
      (.preferredMechanism climate) = false := by decide +kernel

theorem missing_or_wrong_intervention_evidence_refused :
    study.check (some heldOut) none effectClaim = false ∧
    study.check (some heldOut) (some {controlled with design := physicsPin}) effectClaim = false ∧
    study.check (some heldOut) (some {controlled with applies := fun _ => false}) effectClaim = false ∧
    study.check (some heldOut) (some {controlled with treated := controlled.control}) effectClaim = false ∧
    study.check (some heldOut) (some {controlled with warrant := heldOutPin}) effectClaim = false := by
  decide +kernel

theorem contradictory_or_empty_worlds_cannot_qualify :
    let constrained := {study with chronology := ⟨chronologyPin, fun world => world == 0⟩}
    let contradictory := {constrained with sampling := ⟨samplingPin, fun world => world == 1⟩}
    constrained.check none none (.identifiedSet [4]) = true ∧
    contradictory.check none none (.identifiedSet []) = false ∧
    study.check (some {heldOut with observed := 99}) none (.identifiedSet []) = false := by decide +kernel

theorem duplicate_fitted_role_identity_refused :
    HistoricalWorldClass.check {study with physics := {study.physics with source := chronologyPin}}
      none none (.identifiedSet [4, 3]) = false := by decide +kernel

#print axioms original_pair_has_equal_fit_and_distinct_outputs
#print axioms original_identified_set_contains_exact_actual_targets
#print axioms held_out_marker_narrows_and_falsifies_a_rival
#print axioms controlled_design_proves_conditional_effect
#print axioms reordered_chronology_conditions_preserve_identification
#print axioms precedence_and_fit_do_not_qualify_point_or_causality
#print axioms foreign_reused_and_uninformative_readings_refused
#print axioms missing_or_wrong_intervention_evidence_refused
#print axioms contradictory_or_empty_worlds_cannot_qualify
#print axioms duplicate_fitted_role_identity_refused

end GeoLean.FiniteHistoricalWorldsFixture
