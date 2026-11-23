import GeoLean.Validation.AssemblageReferenceTrials

/-! A registered reference trial restricts only its measured masks and
calls. Enumerate the compatible paths under the original assay and retain
trials with empty support as adverse evidence. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource (Assemblage TaphonomicPath callsMatch)

def maskAdmits (observed : Option ℕ) (actual : ℕ) : Bool :=
  observed.isNone || observed == some actual

theorem maskAdmits_exact (observed : Option ℕ) (actual : ℕ) :
    maskAdmits observed actual = true ↔ observed = none ∨ observed = some actual := by
  cases observed <;> simp [maskAdmits]

def JointReferenceTrial.matchesPath {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    (response : Assemblage) (path : TaphonomicPath) : Bool :=
  maskAdmits trial.truth.row.reading.truthMask response.truth &&
    maskAdmits trial.physical.row.reading.preservedMask path.preserved &&
    maskAdmits trial.physical.row.reading.recoveredMask path.recovered &&
    callsMatch path.calls trial.classified.row.reading.calls

def JointReferenceTrial.compatiblePaths {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) (response : Assemblage) :
    List TaphonomicPath :=
  response.paths.filter (trial.matchesPath response)

theorem JointReferenceTrial.compatiblePaths_exact {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification)
    (response : Assemblage) (path : TaphonomicPath) :
    path ∈ trial.compatiblePaths response ↔ path ∈ response.paths ∧
      (trial.truth.row.reading.truthMask = none ∨ trial.truth.row.reading.truthMask = some response.truth) ∧
      (trial.physical.row.reading.preservedMask = none ∨ trial.physical.row.reading.preservedMask = some path.preserved) ∧
      (trial.physical.row.reading.recoveredMask = none ∨ trial.physical.row.reading.recoveredMask = some path.recovered) ∧
      List.Forall₂ Compatible path.calls trial.classified.row.reading.calls := by
  simp only [JointReferenceTrial.compatiblePaths, JointReferenceTrial.matchesPath, List.mem_filter, Bool.and_eq_true,
    maskAdmits_exact, callsMatch_exact, and_assoc]

def JointReferenceTrial.compatibleResponses {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) : List Assemblage :=
  assay.assemblages.filter (fun response => decide (trial.compatiblePaths response ≠ []))

theorem JointReferenceTrial.compatibleResponses_exact {assay reference taphonomy classification}
    (trial : JointReferenceTrial assay reference taphonomy classification) (response : Assemblage) :
    response ∈ trial.compatibleResponses ↔ response ∈ assay.assemblages ∧
      ∃ path, path ∈ trial.compatiblePaths response := by
  simp only [JointReferenceTrial.compatibleResponses, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨admitted, notEmpty⟩
    exact ⟨admitted, List.exists_mem_of_ne_nil _ notEmpty⟩
  · rintro ⟨admitted, path, compatible⟩
    refine ⟨admitted, fun empty => ?_⟩
    rw [empty] at compatible
    exact List.not_mem_nil compatible

def CheckedReferenceTrials.incompatible {assay reference taphonomy classification declared}
    (checked : CheckedReferenceTrials assay reference taphonomy classification declared) :
    List (JointReferenceTrial assay reference taphonomy classification) :=
  checked.rows.filter (fun trial => decide (trial.compatibleResponses = []))

theorem CheckedReferenceTrials.incompatible_exact {assay reference taphonomy classification declared}
    (checked : CheckedReferenceTrials assay reference taphonomy classification declared)
    (trial : JointReferenceTrial assay reference taphonomy classification) :
    trial ∈ checked.incompatible ↔ trial ∈ checked.rows ∧
      ¬ ∃ response ∈ assay.assemblages, ∃ path, path ∈ trial.compatiblePaths response := by
  simp only [CheckedReferenceTrials.incompatible, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨registered, empty⟩
    refine ⟨registered, ?_⟩
    rintro ⟨response, admitted, path, supported⟩
    have present := (trial.compatibleResponses_exact response).mpr ⟨admitted, path, supported⟩
    rw [empty] at present
    exact List.not_mem_nil present
  · rintro ⟨registered, unsupported⟩
    refine ⟨registered, List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro response compatible
    obtain ⟨admitted, path, supported⟩ := (trial.compatibleResponses_exact response).mp compatible
    exact unsupported ⟨response, admitted, path, supported⟩

#print axioms maskAdmits_exact
#print axioms JointReferenceTrial.compatiblePaths_exact
#print axioms JointReferenceTrial.compatibleResponses_exact
#print axioms CheckedReferenceTrials.incompatible_exact

end GeoLean.Validation.AssemblageObservation
