import GeoLean.Validation.DatedControlIndependentAssessment
import GeoLean.Validation.DatedControlContactReplay

/-! Reopen one original dated-control group at the requested archive
coordinate. The host supplies authenticated selections and measured
originals. The verifier checks the exact roster, custody, and role of
each original and returns the complete bounded set of decisions. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)
open RegisteredAllowanceOriginals (groupsDisjoint groupsDisjoint_sound)

structure DatedControlOriginals where
  control : String
  basis : Document
  calibrationEvidence : List Document
  mechanism : Document
  mechanismEvidence : List Document
  location : Document
  reading : Option Document

def DatedControlOriginals.evidenceSources (originals : DatedControlOriginals) : List SourceIndex :=
  (originals.calibrationEvidence ++ originals.mechanismEvidence).map Document.measured

structure DatedGroupOriginals where
  study : Document
  release : Document
  epoch : Document
  archive : Document
  controls : List DatedControlOriginals
  contacts : List ContactOriginals

inductive ControlReplayFailure
  | reading (reason : DateReadingFailure)
  | calibration (reason : CalibrationFailure)
  | mechanism (reason : MechanismFailure)
  | horizon (reason : HorizonFailure)
  | outsideArchive
  deriving DecidableEq, Repr

inductive DatedGroupReplayFailure
  | study (reason : StudyFailure)
  | release (reason : ReleaseFailure)
  | epoch (reason : CalibrationFailure)
  | inputRosterMismatch
  | independentEvidenceAlias
  | contacts (reason : ContactReplayFailure)
  | control (name : String) (reason : ControlReplayFailure)
  | combinations (reason : GroupCombinationFailure)
  deriving DecidableEq, Repr

private def prepareControl {selected studyBytes limits} {study : CheckedStudy selected studyBytes limits}
    {publication manifest} (release : CheckedRelease study publication manifest)
    {epochBytes} (epoch : EpochCertificate selected.scope epochBytes limits)
    (archive : Document) (parameter : ℚ) (control : Control) (originals : DatedControlOriginals) :
    Except ControlReplayFailure (ControlChoices release parameter) := do
  let permit ← (selectDate release control).mapError .reading
  let basis ← (checkBasis selected.scope control selected.adoptedAt epoch originals.basis
    originals.calibrationEvidence).mapError .calibration
  let mechanism ← (checkMechanism selected.scope control selected.adoptedAt originals.mechanism
    originals.mechanismEvidence limits).mapError .mechanism
  let horizon ← (checkHorizon selected.scope control.location archive originals.location).mapError .horizon
  let support := horizon.projected.parameterSupport
  if supported : support.1 ≤ parameter ∧ parameter ≤ support.2 then
    let reading ← (checkDate permit basis originals.reading).mapError .reading
    return ⟨control, permit, basis, reading, rfl, mechanism, horizon, supported⟩
  else .error .outsideArchive

structure ReplayedDatedGroup (selected : StudySelection) (publication : ReleaseSelection)
    (originals : DatedGroupOriginals) (limits : Limits) (group : SourceIndex) (parameter : ℚ) (cap : ℕ) where
  study : CheckedStudy selected originals.study limits
  release : CheckedRelease study publication originals.release
  epoch : EpochCertificate selected.scope originals.epoch limits
  exact_inputs : originals.controls.map DatedControlOriginals.control =
    (groupControls study.decoded.val group).map Control.name
  independent_evidence : groupsDisjoint release.decoded.val.independentSources
    (originals.controls.flatMap DatedControlOriginals.evidenceSources) = true
  contacts : CheckedContacts selected.scope originals.archive parameter study.decoded.val.contacts originals.contacts
  combinations : CheckedGroupCombinations release parameter group cap

def replayDatedGroup (selected : StudySelection) (publication : ReleaseSelection) (originals : DatedGroupOriginals)
    (limits : Limits) (group : SourceIndex) (parameter : ℚ) (cap : ℕ) :
    Except DatedGroupReplayFailure (ReplayedDatedGroup selected publication originals limits group parameter cap) := do
  let study ← (preflightStudy selected originals.study limits).mapError .study
  let release ← (admitRelease study publication originals.release).mapError .release
  let epoch ← (checkEpoch selected.scope originals.epoch limits).mapError .epoch
  let registered := groupControls study.decoded.val group
  let inputs := originals.controls
  if roster : inputs.map DatedControlOriginals.control = registered.map Control.name then
    if independent : groupsDisjoint release.decoded.val.independentSources
        (inputs.flatMap DatedControlOriginals.evidenceSources) = true then
      let contacts ← (checkRegisteredContacts selected.scope originals.archive parameter study.decoded.val.contacts
        originals.contacts).mapError .contacts
      let checked ← (registered.zip inputs).mapM fun (control, packet) =>
        (prepareControl release epoch originals.archive parameter control packet).mapError (.control control.name)
      let combinations ← (checkGroupCombinations group cap checked).mapError .combinations
      return ⟨study, release, epoch, roster, independent, contacts, combinations⟩
    else .error .independentEvidenceAlias
  else .error .inputRosterMismatch

theorem ReplayedDatedGroup.independent_sources_disjoint {selected publication originals limits group parameter cap}
    (checked : ReplayedDatedGroup selected publication originals limits group parameter cap) :
    List.Disjoint (checked.release.decoded.val.independentSources.map SourceIndex.digest)
      ((originals.controls.flatMap DatedControlOriginals.evidenceSources).map SourceIndex.digest) :=
  groupsDisjoint_sound checked.independent_evidence

theorem ReplayedDatedGroup.original_branch_roster {selected publication originals limits group parameter cap}
    (checked : ReplayedDatedGroup selected publication originals limits group parameter cap)
    (branch : CheckedGroup checked.release parameter group) :
    branch.rows.map (fun row => row.control.name) = originals.controls.map DatedControlOriginals.control := by
  have roster := congrArg (List.map Control.name) branch.exact_roster
  rw [List.map_map] at roster
  exact roster.trans checked.exact_inputs.symm

#print axioms ReplayedDatedGroup.independent_sources_disjoint
#print axioms ReplayedDatedGroup.original_branch_roster

end GeoLean.Validation.DatedControls
