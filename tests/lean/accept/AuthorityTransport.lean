import GeoLean.General.AuthorityEffects

namespace GeoLean.AuthorityTransportFixture

open GeoLean.General

-- The pins describe fixed synthetic inputs for the authority projection.
private def conclusion : SourceIndex :=
  ⟨"sha256:d974a24e00eec0453fb2e5e3ec7750346133f25f3b41d6da82acbda3bfa4c9e1", 39⟩

private def gauge : SourceIndex :=
  ⟨"sha256:536b069e04e6cf92fe539cdba76cf7e88e0f804339914567c78efac172bc5f7c", 30⟩

private def survey : SourceIndex :=
  ⟨"sha256:552797cbd3d86dc4a6f9b3d9a479ec7f42dbed045b0160a965c72a4fc5004a82", 31⟩

private def original : AuthorityReceipt := ⟨conclusion, .empirical, false, [gauge]⟩
private def reviewed : AuthorityReceipt := {original with authority := .review}
private def extended : AuthorityReceipt :=
  {reviewed with authority := .operational, empiricalPremises := [gauge, survey]}

private def operations : List AuthorityOperation := [.cut, .cache, .extension, .sourceMigration]

theorem exact_operation_sequence_accepted :
    AuthorityOperation.cut.check original reviewed = true ∧
    AuthorityOperation.cache.check reviewed reviewed = true ∧
    AuthorityOperation.extension.check reviewed extended = true ∧
    AuthorityOperation.sourceMigration.check extended extended = true := by decide

theorem each_operation_accepts_the_unchanged_receipt :
    operations.all (fun operation => operation.check extended extended) = true := by decide

private theorem checkedPath : Relation.ReflTransGen
    (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
    original extended := by
  obtain ⟨cut, cache, extension, migration⟩ := exact_operation_sequence_accepted
  exact .tail (.tail (.tail (.tail .refl ⟨.cut, AuthorityOperation.check_accepts.mp cut⟩)
    ⟨.cache, AuthorityOperation.check_accepts.mp cache⟩)
    ⟨.extension, AuthorityOperation.check_accepts.mp extension⟩)
    ⟨.sourceMigration, AuthorityOperation.check_accepts.mp migration⟩

theorem original_empirical_authority_retained :
    gauge ∈ extended.empiricalPremises ∧
    extended.authority ≠ .mathematical ∧ extended.unconditionalPhysical = false :=
  AuthorityOperation.path_retains_empirical_scope checkedPath (by decide) (by decide)

theorem original_conclusion_retained_across_path : original.conclusion = extended.conclusion :=
  (AuthorityOperation.path_preserves_receipt checkedPath (by decide)).1

theorem mathematical_promotion_refused :
    operations.all (fun operation => !operation.check extended
      {extended with authority := .mathematical}) = true := by decide

theorem unconditional_physical_promotion_refused :
    operations.all (fun operation => !operation.check extended
      {extended with unconditionalPhysical := true}) = true := by decide

theorem erased_empirical_premises_refused :
    let erased := {extended with empiricalPremises := []}
    erased.Valid ∧ operations.all (fun operation => !operation.check extended erased) = true := by decide

private def foreignConclusion : SourceIndex :=
  ⟨"sha256:88aa0a27df4df565fe85ad3564fb7089d75af1e15c10857fa8dc56d40834a42e", 37⟩

theorem foreign_conclusion_refused :
    operations.all (fun operation => !operation.check extended
      {extended with conclusion := foreignConclusion}) = true := by decide

theorem foreign_conclusion_path_refused :
    ¬ Relation.ReflTransGen
      (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
      original {extended with conclusion := foreignConclusion} := by
  intro path
  have conclusion := (AuthorityOperation.path_preserves_receipt path (by decide)).1
  exact (by decide : original.conclusion ≠ foreignConclusion) conclusion

theorem erased_premise_path_refused :
    ¬ Relation.ReflTransGen
      (fun previous next => ∃ operation : AuthorityOperation, operation.Admissible previous next)
      original {extended with empiricalPremises := []} := by
  intro path
  have retained := (AuthorityOperation.path_preserves_receipt path (by decide)).2.2 gauge (by decide)
  exact (by decide : ¬ gauge ∈ ([] : List SourceIndex)) retained

theorem changed_cache_or_migration_receipt_refused :
    let reordered := {extended with empiricalPremises := [survey, gauge]}
    AuthorityOperation.cache.check extended reordered = false ∧
    AuthorityOperation.sourceMigration.check extended reordered = false := by decide

#print axioms exact_operation_sequence_accepted
#print axioms each_operation_accepts_the_unchanged_receipt
#print axioms original_empirical_authority_retained
#print axioms original_conclusion_retained_across_path
#print axioms mathematical_promotion_refused
#print axioms unconditional_physical_promotion_refused
#print axioms erased_empirical_premises_refused
#print axioms foreign_conclusion_refused
#print axioms foreign_conclusion_path_refused
#print axioms erased_premise_path_refused
#print axioms changed_cache_or_migration_receipt_refused

end GeoLean.AuthorityTransportFixture
