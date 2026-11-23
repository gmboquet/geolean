import GeoLean.UQ.PartitionedDualSource

/-! The admitted profile retains its original scope with its mathematical claim. -/
namespace GeoLean.UQ.PartitionedDualGuard

open GeoLean.UQ.PartitionedDualSource
open GeoLean.UQ.PartitionedDualIntegrable (AllMomentLawsUpper)
open GeoLean.UQ.PartitionedDualWitness (Attained)
open GeoLean.Wire (Limits)

variable {originals : Originals} {pins : Pins} {limits : Limits} {bits : ℕ}

structure Claim (checked : Certificate originals pins limits bits) : Prop where
  original_request : OriginalDocument (decodeSelection bits) originals.request limits checked.docs.request.val
  original_model : OriginalDocument (decodeModel bits) originals.model limits checked.docs.model.val
  original_law : OriginalDocument (decodeLaw bits) originals.law limits checked.docs.law.val
  original_witness : OriginalDocument (decodeWitness bits) originals.witness limits checked.docs.witness.val
  original_report : OriginalDocument (decodeReport bits) originals.report limits checked.docs.report.val
  approved_originals : pins.Binds originals checked.docs.request.val
  exact_scope : checked.docs.SameScope
  dual_upper : AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.dualUpper : ℝ)
  expanded_upper : AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.endToEndUpper : ℝ)
  requested_upper : AllMomentLawsUpper checked.docs.profile (checked.docs.request.val.maximumUpper : ℝ)
  feasible : Attained checked.docs.profile checked.docs.report.val.result.feasible
  gap_ceiling : checked.docs.report.val.result.gap ≤ checked.docs.request.val.maximumGap
  attained_optimum : checked.docs.report.val.result.gap = 0 →
    AllMomentLawsUpper checked.docs.profile (checked.docs.report.val.result.feasible : ℝ)

theorem certificate_claim (checked : Certificate originals pins limits bits) : Claim checked := by
  obtain ⟨request, model, law, witness, report⟩ := checked.original_documents
  obtain ⟨dual, expanded, requested, feasible, gap⟩ := checked.requested_global_bound
  exact ⟨request, model, law, witness, report, checked.original_identities, checked.scope_exact,
    dual, expanded, requested, feasible, gap, fun zero => (checked.requested_optimum zero).2⟩

def failure? : Except Failure α → Option Failure
  | .ok _ => none
  | .error failure => some failure

theorem selected_claim (accepted : failure? (replay originals pins limits bits) = none) :
    ∃ checked, replay originals pins limits bits = .ok checked ∧ Claim checked := by
  cases replayed : replay originals pins limits bits with
  | ok checked => exact ⟨checked, rfl, certificate_claim checked⟩
  | error failure => simp [replayed, failure?] at accepted

theorem selected_refusal {failure : Failure}
    (refused : failure? (replay originals pins limits bits) = some failure) :
    replay originals pins limits bits = .error failure := by
  cases replayed : replay originals pins limits bits with
  | ok checked => simp [replayed, failure?] at refused
  | error actual =>
    simp only [replayed, failure?, Option.some.injEq] at refused
    exact congrArg Except.error refused

#print axioms certificate_claim
#print axioms selected_claim
#print axioms selected_refusal

end GeoLean.UQ.PartitionedDualGuard
