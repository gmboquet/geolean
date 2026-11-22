import GeoLean.General.ScientificTypes
import Mathlib.Data.List.Nodup

/-! Registered whole inference blocks for repeated checkpoint comparisons. -/
namespace GeoLean.Statistics.CheckpointCampaign

open GeoLean.General (SourceIndex)

structure PhysicalSupport where
  footprint : SourceIndex
  timeWindow : SourceIndex
  event : SourceIndex
  instrument : SourceIndex
  deriving DecidableEq

structure Block where
  original : SourceIndex
  dependence : SourceIndex
  support : PhysicalSupport
  observations : List SourceIndex
  deriving DecidableEq

structure Roster where
  original : SourceIndex
  development : List SourceIndex
  protectedBlocks : List Block
  deriving DecidableEq

def Roster.blockOriginals (roster : Roster) : List SourceIndex :=
  roster.protectedBlocks.map Block.original

def Roster.protectedObservations (roster : Roster) : List SourceIndex :=
  roster.protectedBlocks.flatMap Block.observations

def Roster.Valid (roster : Roster) : Prop :=
  roster.protectedBlocks ≠ [] ∧ roster.blockOriginals.Nodup ∧
    (roster.protectedBlocks.map Block.dependence).Nodup ∧
    (roster.protectedBlocks.map Block.support).Nodup ∧
    (∀ block ∈ roster.protectedBlocks, block.observations ≠ []) ∧
    (roster.development ++ roster.protectedObservations).Nodup

instance (roster : Roster) : Decidable roster.Valid := by
  unfold Roster.Valid
  infer_instance

theorem Roster.no_development_overlap {roster : Roster} (valid : roster.Valid) :
    roster.development.Disjoint roster.protectedObservations :=
  List.disjoint_of_nodup_append valid.2.2.2.2.2

theorem Roster.unique_protected_observation {roster : Roster} (valid : roster.Valid)
    {original : SourceIndex} (present : original ∈ roster.protectedObservations) :
    roster.protectedObservations.count original = 1 :=
  List.count_eq_one_of_mem (List.nodup_append.mp valid.2.2.2.2.2).2.1 present

theorem Roster.unique_physical_unit {roster : Roster} (valid : roster.Valid)
    {original : SourceIndex} (present : original ∈ roster.protectedBlocks.map Block.dependence) :
    (roster.protectedBlocks.map Block.dependence).count original = 1 :=
  List.count_eq_one_of_mem valid.2.2.1 present

theorem Roster.exact_whole_block {roster : Roster} (valid : roster.Valid)
    {original : SourceIndex} (present : original ∈ roster.blockOriginals) :
    ∃! block, block ∈ roster.protectedBlocks ∧ block.original = original := by
  obtain ⟨block, member, exactOriginal⟩ := List.mem_map.mp present
  refine ⟨block, ⟨member, exactOriginal⟩, ?_⟩
  intro other matchOriginal
  exact List.inj_on_of_nodup_map valid.2.1 matchOriginal.1 member
    (matchOriginal.2.trans exactOriginal.symm)

theorem Roster.exact_block_observations {roster : Roster} (valid : roster.Valid)
    {block : Block} (enrolled : block ∈ roster.protectedBlocks) :
    block.observations ≠ [] ∧ block.observations.Nodup := by
  have unique := (List.nodup_append.mp valid.2.2.2.2.2).2.1
  exact ⟨valid.2.2.2.2.1 block enrolled, (List.nodup_flatMap.mp unique).1 block enrolled⟩

#print axioms Roster.no_development_overlap
#print axioms Roster.unique_protected_observation
#print axioms Roster.unique_physical_unit
#print axioms Roster.exact_whole_block
#print axioms Roster.exact_block_observations

end GeoLean.Statistics.CheckpointCampaign
