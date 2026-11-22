import GeoLean.General.SourceCorrespondence

namespace GeoLean.LegacyReceiptMigrationFixture
open GeoLean.General

private def original : LegacyReceipt where
  source := ⟨"original-receipt", 17⟩
  request := ⟨"original-request", 23⟩
  conclusion := ⟨"original-conclusion", 29⟩
  authority := .empirical
  assumptions := [True]

private def replayed : LegacyReceipt :=
  ⟨original.source, original.request, original.conclusion, original.authority, original.assumptions⟩

private def sameOriginal : Migration original replayed :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checked_migration_preserves_exact_original_scope (requires : LegacyReceipt → Prop) :
    original = replayed ∧ (requires original ↔ requires replayed) :=
  ⟨sameOriginal.receipt_exact, sameOriginal.acceptance_iff requires⟩

theorem promoted_original_authority_refused :
    ¬ Nonempty (Migration original {original with authority := .mathematical}) := by
  rintro ⟨proposed⟩
  have same := proposed.authority_exact
  change Authority.empirical = Authority.mathematical at same
  contradiction

theorem dropped_original_assumption_refused :
    ¬ Nonempty (Migration original {original with assumptions := []}) := by
  rintro ⟨proposed⟩
  have same := proposed.assumptions_exact
  change [True] = [] at same
  contradiction

#print axioms checked_migration_preserves_exact_original_scope
#print axioms promoted_original_authority_refused
#print axioms dropped_original_assumption_refused

end GeoLean.LegacyReceiptMigrationFixture
