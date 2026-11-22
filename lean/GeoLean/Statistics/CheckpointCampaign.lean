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

structure Comparison where
  original : SourceIndex
  prompt : SourceIndex
  baselineCheckpoint : SourceIndex
  candidateCheckpoint : SourceIndex
  taskFamily : SourceIndex
  sourceFamily : SourceIndex
  generation : SourceIndex
  evaluationRule : SourceIndex
  priorHistoryValidity : SourceIndex
  deriving DecidableEq

inductive Disposition where
  | reserved
  | completed
  | failed
  | rolledBack
  | withdrawn
  | withheld
  deriving DecidableEq, Repr

/-- Ordinal zero carries the first charge. Each later comparison receives
its own summable risk allocation, including a failed or withdrawn attempt. -/
def allocation (risk : ℚ) (ordinal : ℕ) : ℚ :=
  risk / (((ordinal : ℚ) + 1) * ((ordinal : ℚ) + 2))

def Disposition.Compatible (state : Disposition) (firstExposure : Option ℕ) : Prop :=
  match state with
  | .completed => firstExposure.isSome = true
  | .reserved | .withheld => firstExposure = none
  | .failed | .rolledBack | .withdrawn => True

instance (state : Disposition) (firstExposure : Option ℕ) : Decidable (state.Compatible firstExposure) := by
  cases state <;> unfold Disposition.Compatible <;> infer_instance

structure Reservation where
  original : SourceIndex
  comparison : Comparison
  ordinal : ℕ
  blocks : List SourceIndex
  frozenAt : ℕ
  reservedAt : ℕ
  firstExposure : Option ℕ
  disposition : Disposition
  reservedRisk : ℚ
  deriving DecidableEq

def Reservation.Valid (row : Reservation) (roster : Roster) (risk : ℚ) : Prop :=
  row.blocks ≠ [] ∧ row.blocks.Nodup ∧ (∀ original ∈ row.blocks, original ∈ roster.blockOriginals) ∧
    row.frozenAt < row.reservedAt ∧ (∀ time ∈ row.firstExposure.toList, row.reservedAt < time) ∧
    row.disposition.Compatible row.firstExposure ∧ row.reservedRisk = allocation risk row.ordinal

instance (row : Reservation) (roster : Roster) (risk : ℚ) : Decidable (row.Valid roster risk) := by
  unfold Reservation.Valid
  infer_instance

structure Campaign where
  original : SourceIndex
  protocol : SourceIndex
  weight : ℚ
  reservations : List Reservation
  deriving DecidableEq

def Campaign.Valid (campaign : Campaign) (roster : Roster) (familyRisk : ℚ) : Prop :=
  0 ≤ campaign.weight ∧
    campaign.reservations.map Reservation.ordinal = List.range campaign.reservations.length ∧
    campaign.reservations.Pairwise (fun first next => first.reservedAt < next.reservedAt) ∧
    (∀ row ∈ campaign.reservations, row.Valid roster (familyRisk * campaign.weight))

instance (campaign : Campaign) (roster : Roster) (familyRisk : ℚ) : Decidable (campaign.Valid roster familyRisk) := by
  unfold Campaign.Valid
  infer_instance

structure Declaration where
  family : SourceIndex
  law : SourceIndex
  selectionRule : SourceIndex
  roster : Roster
  maximumRisk : ℚ
  campaigns : List Campaign
  deriving DecidableEq

def Declaration.weights (selected : Declaration) : List ℚ := selected.campaigns.map Campaign.weight

def Declaration.reservations (selected : Declaration) : List Reservation :=
  selected.campaigns.flatMap Campaign.reservations

def Declaration.allocated (selected : Declaration) : ℚ :=
  (selected.reservations.map Reservation.reservedRisk).sum

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.roster.Valid ∧ selected.campaigns ≠ [] ∧ (selected.campaigns.map Campaign.original).Nodup ∧
    (selected.reservations.map Reservation.original).Nodup ∧
    0 ≤ selected.maximumRisk ∧ selected.maximumRisk ≤ 1 ∧ selected.weights.sum ≤ 1 ∧
    (∀ campaign ∈ selected.campaigns, campaign.Valid selected.roster selected.maximumRisk)

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

theorem Campaign.ordinal_charged_once {campaign : Campaign} {roster : Roster} {familyRisk : ℚ}
    (valid : campaign.Valid roster familyRisk) {row : Reservation} (recorded : row ∈ campaign.reservations) :
    (campaign.reservations.map Reservation.ordinal).count row.ordinal = 1 := by
  have unique : (campaign.reservations.map Reservation.ordinal).Nodup := by rw [valid.2.1]; exact List.nodup_range
  exact List.count_eq_one_of_mem unique (List.mem_map.mpr ⟨row, recorded, rfl⟩)

theorem Declaration.exposure_is_after_reservation {selected : Declaration} (valid : selected.Valid)
    {campaign : Campaign} (enrolled : campaign ∈ selected.campaigns)
    {row : Reservation} (recorded : row ∈ campaign.reservations)
    {exposure : ℕ} (exposed : row.firstExposure = some exposure) :
    row.frozenAt < row.reservedAt ∧ row.reservedAt < exposure := by
  have admitted := (valid.2.2.2.2.2.2.2 campaign enrolled).2.2.2 row recorded
  exact ⟨admitted.2.2.2.1, admitted.2.2.2.2.1 exposure (by simp [exposed])⟩

theorem Campaign.reservation_risk_exact {campaign : Campaign} {roster : Roster} {familyRisk : ℚ}
    (valid : campaign.Valid roster familyRisk) {row : Reservation} (recorded : row ∈ campaign.reservations) :
    row.reservedRisk = allocation (familyRisk * campaign.weight) row.ordinal :=
  (valid.2.2.2 row recorded).2.2.2.2.2.2

theorem Declaration.reservation_whole_block {selected : Declaration} (valid : selected.Valid)
    {campaign : Campaign} (enrolled : campaign ∈ selected.campaigns)
    {row : Reservation} (recorded : row ∈ campaign.reservations)
    {original : SourceIndex} (requested : original ∈ row.blocks) :
    ∃! block, block ∈ selected.roster.protectedBlocks ∧ block.original = original := by
  have admitted := (valid.2.2.2.2.2.2.2 campaign enrolled).2.2.2 row recorded
  exact Roster.exact_whole_block valid.1 (admitted.2.2.1 original requested)

#print axioms Roster.no_development_overlap
#print axioms Roster.unique_protected_observation
#print axioms Roster.unique_physical_unit
#print axioms Roster.exact_whole_block
#print axioms Roster.exact_block_observations
#print axioms Campaign.ordinal_charged_once
#print axioms Declaration.exposure_is_after_reservation
#print axioms Campaign.reservation_risk_exact
#print axioms Declaration.reservation_whole_block

end GeoLean.Statistics.CheckpointCampaign
