import GeoLean.Statistics.CheckpointCampaignRisk
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields

/-! Original-byte admission for a selected checkpoint journal and its report. -/
namespace GeoLean.Statistics.CheckpointCampaignSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.CheckpointCampaign
open GeoLean.Wire
open MeasureTheory

structure Receipt where
  reservation : SourceIndex
  disposition : Disposition
  outcomeOriginal : SourceIndex
  deriving DecidableEq

structure Report where
  journal : Declaration
  receipts : List Receipt
  chargedRisk : ℚ
  conditionalFamilyLimit : ℚ
  issued : Option SourceIndex
  deriving DecidableEq

def Report.Issuable (report : Report) : Prop :=
  match report.issued with
  | none => True
  | some original => ∃ row ∈ report.receipts, row.reservation = original ∧ row.disposition = .completed

instance (report : Report) : Decidable report.Issuable := by
  unfold Report.Issuable
  split <;> infer_instance

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let bytes ← Fields.natural? 9223372036854775807 (← Fields.field? fields "bytes")
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes⟩

private abbrev sequence? := Fields.natural? 9223372036854775807
private abbrev rational? := Fields.rational? 256

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def support? (value : Value) : Option PhysicalSupport := do
  let fields ← Fields.object? ["footprint", "time_window", "event", "instrument"] value
  return ⟨← source? (← Fields.field? fields "footprint"), ← source? (← Fields.field? fields "time_window"),
    ← source? (← Fields.field? fields "event"), ← source? (← Fields.field? fields "instrument")⟩

def decodeBlock (value : Value) : Option Block := do
  let fields ← Fields.object? ["original", "dependence", "support", "observations"] value
  return ⟨← source? (← Fields.field? fields "original"), ← source? (← Fields.field? fields "dependence"),
    ← support? (← Fields.field? fields "support"), ← Fields.array? source? (← Fields.field? fields "observations")⟩

def decodeRoster (value : Value) : Option Roster := do
  let fields ← Fields.object? ["original", "development", "protected_blocks"] value
  return ⟨← source? (← Fields.field? fields "original"), ← Fields.array? source? (← Fields.field? fields "development"),
    ← Fields.array? decodeBlock (← Fields.field? fields "protected_blocks")⟩

private def comparison? (value : Value) : Option Comparison := do
  let fields ← Fields.object? ["original", "prompt", "baseline_checkpoint", "candidate_checkpoint",
    "task_family", "source_family", "generation", "evaluation_rule", "prior_history_validity"] value
  return ⟨← source? (← Fields.field? fields "original"), ← source? (← Fields.field? fields "prompt"),
    ← source? (← Fields.field? fields "baseline_checkpoint"), ← source? (← Fields.field? fields "candidate_checkpoint"),
    ← source? (← Fields.field? fields "task_family"), ← source? (← Fields.field? fields "source_family"),
    ← source? (← Fields.field? fields "generation"), ← source? (← Fields.field? fields "evaluation_rule"),
    ← source? (← Fields.field? fields "prior_history_validity")⟩

private def disposition? : Value → Option Disposition
  | .string "reserved" => some .reserved
  | .string "completed" => some .completed
  | .string "failed" => some .failed
  | .string "rolled_back" => some .rolledBack
  | .string "withdrawn" => some .withdrawn
  | .string "withheld" => some .withheld
  | _ => none

private def reservation? (value : Value) : Option Reservation := do
  let fields ← Fields.object? ["original", "comparison", "ordinal", "blocks", "frozen_at", "reserved_at",
    "first_exposure", "disposition", "reserved_risk"] value
  return ⟨← source? (← Fields.field? fields "original"), ← comparison? (← Fields.field? fields "comparison"),
    ← Fields.natural? 2147483647 (← Fields.field? fields "ordinal"),
    ← Fields.array? source? (← Fields.field? fields "blocks"), ← sequence? (← Fields.field? fields "frozen_at"),
    ← sequence? (← Fields.field? fields "reserved_at"), ← optional? sequence? (← Fields.field? fields "first_exposure"),
    ← disposition? (← Fields.field? fields "disposition"), ← rational? (← Fields.field? fields "reserved_risk")⟩

private def campaign? (value : Value) : Option Campaign := do
  let fields ← Fields.object? ["original", "protocol", "weight", "reservations"] value
  return ⟨← source? (← Fields.field? fields "original"), ← source? (← Fields.field? fields "protocol"),
    ← rational? (← Fields.field? fields "weight"), ← Fields.array? reservation? (← Fields.field? fields "reservations")⟩

private def declaration? (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["family", "law", "selection_rule", "roster", "maximum_risk", "campaigns"] value
  return ⟨← source? (← Fields.field? fields "family"), ← source? (← Fields.field? fields "law"),
    ← source? (← Fields.field? fields "selection_rule"), ← decodeRoster (← Fields.field? fields "roster"),
    ← rational? (← Fields.field? fields "maximum_risk"), ← Fields.array? campaign? (← Fields.field? fields "campaigns")⟩

def decodeRequest (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["format", "journal"] value
  Fields.literal? "geolean-checkpoint-campaign-request/1" (← Fields.field? fields "format")
  declaration? (← Fields.field? fields "journal")

private def receipt? (value : Value) : Option Receipt := do
  let fields ← Fields.object? ["reservation", "disposition", "outcome_original"] value
  return ⟨← source? (← Fields.field? fields "reservation"), ← disposition? (← Fields.field? fields "disposition"),
    ← source? (← Fields.field? fields "outcome_original")⟩

def decodeReport (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "journal", "receipts", "charged_risk", "conditional_family_limit", "issued"] value
  Fields.literal? "geolean-checkpoint-campaign-report/1" (← Fields.field? fields "format")
  return ⟨← declaration? (← Fields.field? fields "journal"), ← Fields.array? receipt? (← Fields.field? fields "receipts"),
    ← rational? (← Fields.field? fields "charged_risk"), ← rational? (← Fields.field? fields "conditional_family_limit"),
    ← optional? source? (← Fields.field? fields "issued")⟩

structure OriginalCertificate (requestBytes reportBytes : List UInt8) (limits : Limits) where
  selected : Declaration
  report : Report
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some selected
  original_report : Fields.decodeBytes decodeReport reportBytes limits = some report
  exact_journal : report.journal = selected
  valid : selected.Valid
  exact_receipts : report.receipts.map (fun row => (row.reservation, row.disposition)) =
    selected.reservations.map (fun row => (row.original, row.disposition))
  exact_charge : report.chargedRisk = selected.allocated
  exact_limit : report.conditionalFamilyLimit = selected.maximumRisk
  completed_issuance : report.Issuable

inductive Failure where
  | requestRejected
  | reportRejected
  | journalMismatch
  | invalidJournal
  | receiptsMismatch
  | chargeMismatch
  | familyLimitMismatch
  | issuanceMismatch
  deriving DecidableEq, Repr

def replay (requestBytes reportBytes : List UInt8) (limits : Limits) :
    Except Failure (OriginalCertificate requestBytes reportBytes limits) :=
  match requestExact : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some selected =>
    match reportExact : Fields.decodeBytes decodeReport reportBytes limits with
    | none => .error .reportRejected
    | some report =>
      if scope : report.journal = selected then
        if valid : selected.Valid then
          if receipts : report.receipts.map (fun row => (row.reservation, row.disposition)) =
              selected.reservations.map (fun row => (row.original, row.disposition)) then
            if charge : report.chargedRisk = selected.allocated then
              if limit : report.conditionalFamilyLimit = selected.maximumRisk then
                if issued : report.Issuable then
                  .ok ⟨selected, report, requestExact, reportExact, scope, valid, receipts, charge, limit, issued⟩
                else .error .issuanceMismatch
              else .error .familyLimitMismatch
            else .error .chargeMismatch
          else .error .receiptsMismatch
        else .error .invalidJournal
      else .error .journalMismatch

theorem OriginalCertificate.original_documents {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some certificate.selected) ∧
    (∃ value, Grammar.ByteDocument reportBytes value ∧ Grammar.Admissible limits reportBytes value ∧
      decodeReport value = some certificate.report) :=
  ⟨Fields.decodeBytes_sound certificate.original_request, Fields.decodeBytes_sound certificate.original_report⟩

theorem OriginalCertificate.conditional_issued_bound {requestBytes reportBytes : List UInt8} {limits : Limits}
    (certificate : OriginalCertificate requestBytes reportBytes limits) {Ω : Type} [MeasurableSpace Ω]
    (meaning : Interpretation Ω certificate.selected) (select : Ω → Option (IssuedComparison certificate.selected)) :
    meaning.law.measure.real {ω | ∃ chosen, select ω = some chosen ∧
      ω ∈ meaning.ordinalFailure chosen.1 chosen.2.val} ≤ (certificate.report.conditionalFamilyLimit : ℝ) := by
  rw [certificate.exact_limit]
  exact meaning.issued_bound certificate.valid select

#print axioms OriginalCertificate.original_documents
#print axioms OriginalCertificate.conditional_issued_bound

end GeoLean.Statistics.CheckpointCampaignSource
