import GeoLean.RecordedRun

/-! A pair of admitted original reports with different issuance decisions. -/
namespace GeoLean.Statistics.CheckpointChargePublication

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.CheckpointCampaign CheckpointCampaignSource

structure Checked (request issued declined : List UInt8) (limits : Wire.Limits) where
  issuing : OriginalCertificate request issued limits
  declining : OriginalCertificate request declined limits
  issuedReservation : SourceIndex
  issuedExact : issuing.report.issued = some issuedReservation
  declinedExact : declining.report.issued = none

def check (request issued declined : List UInt8) (limits : Wire.Limits) :
    Option (Checked request issued declined limits) := do
  let issuing ← (replay request issued limits).toOption
  let declining ← (replay request declined limits).toOption
  match first : issuing.report.issued, second : declining.report.issued with
  | some reservation, none => some ⟨issuing, declining, reservation, first, second⟩
  | _, _ => none

private theorem replay_eq_ok {request report limits}
    (accepted : OriginalCertificate request report limits) :
    replay request report limits = .ok accepted := by
  obtain ⟨journal, observed, requestExact, reportExact, sameJournal, valid, receipts, charge, family, issuance⟩ :=
    accepted
  unfold replay
  split
  · rename_i rejected
    rw [requestExact] at rejected
    contradiction
  · rename_i decoded acceptedRequest
    have exactRequest := Option.some.inj (acceptedRequest.symm.trans requestExact)
    subst decoded
    split
    · rename_i rejected
      rw [reportExact] at rejected
      contradiction
    · rename_i decoded acceptedReport
      have exactReport := Option.some.inj (acceptedReport.symm.trans reportExact)
      subst decoded
      simp only [dif_pos sameJournal, dif_pos valid, dif_pos receipts, dif_pos charge,
        dif_pos family, dif_pos issuance]

/-- Reuse independently proved original-byte and journal facts instead of
    normalizing two dependent replay certificates together. -/
theorem check_eq_some {request issued declined limits} (selected : Checked request issued declined limits) :
    check request issued declined limits = some selected := by
  obtain ⟨issuing, declining, reservation, issuedExact, declinedExact⟩ := selected
  simp only [check, replay_eq_ok issuing, replay_eq_ok declining, Except.toOption, Bind.bind, Option.bind_some]
  split
  · rename_i chosen chosenExact _
    have same := Option.some.inj (chosenExact.symm.trans issuedExact)
    subst chosen
    rfl
  · rename_i mismatch
    exact False.elim (mismatch reservation issuedExact declinedExact)

def Checked.projection {request issued declined limits} (checked : Checked request issued declined limits) :
    List (SourceIndex × Disposition) × ℚ × ℚ × SourceIndex :=
  (checked.issuing.report.receipts.map (fun row => (row.reservation, row.disposition)),
   checked.issuing.report.chargedRisk, checked.issuing.report.conditionalFamilyLimit, checked.issuedReservation)

def Checked.PreservesDeclaredCharge {request issued declined limits}
    (checked : Checked request issued declined limits) : Prop :=
  checked.issuing.selected = checked.declining.selected ∧
  checked.issuing.report.receipts.map (fun row => (row.reservation, row.disposition)) =
    checked.declining.report.receipts.map (fun row => (row.reservation, row.disposition)) ∧
  checked.issuing.report.chargedRisk = checked.declining.report.chargedRisk ∧
  checked.issuing.report.conditionalFamilyLimit = checked.declining.report.conditionalFamilyLimit ∧
  checked.issuing.report.issued = some checked.issuedReservation ∧ checked.declining.report.issued = none

/-- Contrasting issuance changes neither the charged reservation roster nor its family limit.
    The certificates are indexed by the original bytes. Custody is established separately. -/
theorem Checked.preserves_declared_charge {request issued declined limits}
    (checked : Checked request issued declined limits) : checked.PreservesDeclaredCharge := by
  obtain ⟨journal, receipts, charge⟩ :=
    RecordedRun.checkpoint_replays_preserve_declared_charge checked.issuing checked.declining
  refine ⟨journal, receipts, charge, ?_, checked.issuedExact, checked.declinedExact⟩
  rw [checked.issuing.exact_limit, checked.declining.exact_limit, journal]

#print axioms check_eq_some
#print axioms Checked.preserves_declared_charge
end GeoLean.Statistics.CheckpointChargePublication
