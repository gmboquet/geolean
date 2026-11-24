import GeoLean.Coupling.SourceReservoirCharge
import GeoLean.Coupling.ReactionConstitutiveBalance

/-! Geological event order on one registered affine chronology cell.
All five ages are projected at one shared coordinate in years before the
same geological reference. The event map and its physical scope are selected
from original materials. -/
namespace GeoLean.ReservoirFormation.R03.ChargeOrder

open GeoLean.General (SourceIndex)
open GeoLean.Coupling.SourceReservoirCharge (Ages)
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

def blend (first last weight : ℚ) : ℚ := (1 - weight) * first + weight * last

private theorem blend_le {first last lower upper weight : ℚ} (unit : 0 ≤ weight ∧ weight ≤ 1)
    (firstBound : first ≤ lower) (lastBound : last ≤ upper) :
    blend first last weight ≤ blend lower upper weight :=
  add_le_add (mul_le_mul_of_nonneg_left firstBound (sub_nonneg.mpr unit.2))
    (mul_le_mul_of_nonneg_left lastBound unit.1)

private theorem blend_fixed (value weight : ℚ) : blend value value weight = value := by
  unfold blend
  ring

private theorem blend_sub (a b c d weight : ℚ) :
    blend a b weight - blend c d weight = blend (a - c) (b - d) weight := by
  unfold blend
  ring

def mixedAges (first last : Ages) (weight : ℚ) : Ages where
  depositionAge := blend first.depositionAge last.depositionAge weight
  trapAge := blend first.trapAge last.trapAge weight
  sealAge := blend first.sealAge last.sealAge weight
  chargeAge := blend first.chargeAge last.chargeAge weight
  checkpointAge := blend first.checkpointAge last.checkpointAge weight

theorem mixed_ages_ordered {first last : Ages} {weight : ℚ} (unit : 0 ≤ weight ∧ weight ≤ 1)
    (firstOrder : first.Ordered) (lastOrder : last.Ordered) :
    (mixedAges first last weight).Ordered := by
  obtain ⟨a, b, c, d, e⟩ := firstOrder
  obtain ⟨a', b', c', d', e'⟩ := lastOrder
  exact ⟨blend_le unit a a', blend_le unit b b', blend_le unit c c', blend_le unit d d', blend_le unit e e'⟩

def endpoints (first last : ℚ) : Band := ⟨min first last, max first last⟩

theorem blend_in_endpoint_band {first last weight : ℚ} (unit : 0 ≤ weight ∧ weight ≤ 1) :
    (endpoints first last).Contains (blend first last weight) := by
  have lower := blend_le unit (min_le_left first last) (min_le_right first last)
  have upper := blend_le unit (le_max_left first last) (le_max_right first last)
  rw [blend_fixed] at lower upper
  exact ⟨lower, upper⟩

structure Vertex where
  coordinate : ℚ
  ages : Ages
  deriving DecidableEq

structure Report where
  trapGap : Band
  sealGap : Band
  deriving DecidableEq

def summarize (first last : Vertex) : Report :=
  ⟨endpoints (first.ages.trapAge - first.ages.chargeAge) (last.ages.trapAge - last.ages.chargeAge),
   endpoints (first.ages.sealAge - first.ages.chargeAge) (last.ages.sealAge - last.ages.chargeAge)⟩

structure Origins where
  chronologicalMap : SourceIndex
  eventDefinitions : SourceIndex
  originalCell : SourceIndex
  jointVertices : SourceIndex
  report : SourceIndex
  cell : String
  epoch : String
  deriving DecidableEq

structure Selection where
  origins : Origins
  first : Vertex
  last : Vertex
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.cell ≠ "" ∧ selected.origins.epoch ≠ "" ∧ selected.first.coordinate < selected.last.coordinate) ∧
  (selected.first.ages.Ordered ∧ selected.last.ages.Ordered) ∧
  (0 ≤ selected.first.ages.checkpointAge ∧ 0 ≤ selected.last.ages.checkpointAge) ∧
  selected.report = summarize selected.first selected.last

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

def Selection.position (selected : Selection) (coordinate : ℚ) : ℚ :=
  (coordinate - selected.first.coordinate) / (selected.last.coordinate - selected.first.coordinate)

def Selection.agesAt (selected : Selection) (coordinate : ℚ) : Ages :=
  mixedAges selected.first.ages selected.last.ages (selected.position coordinate)

theorem Selection.position_in_unit (selected : Selection) (valid : selected.Valid) {coordinate : ℚ}
    (inCell : selected.first.coordinate ≤ coordinate ∧ coordinate ≤ selected.last.coordinate) :
    0 ≤ selected.position coordinate ∧ selected.position coordinate ≤ 1 := by
  have positive := sub_pos.mpr valid.1.2.2
  refine ⟨div_nonneg (sub_nonneg.mpr inCell.1) positive.le, ?_⟩
  unfold position
  exact (div_le_iff₀ positive).2 (by linarith [inCell.2])

theorem Checked.shared_chronology_in_cell {selected received : Selection} (checked : Checked selected received)
    {coordinate : ℚ}
    (inCell : selected.first.coordinate ≤ coordinate ∧ coordinate ≤ selected.last.coordinate) :
    received.origins = selected.origins ∧ (selected.agesAt coordinate).Ordered := by
  exact ⟨congrArg Selection.origins checked.original,
    mixed_ages_ordered (selected.position_in_unit checked.valid inCell) checked.valid.2.1.1 checked.valid.2.1.2⟩

theorem Checked.gaps_enclosed {selected received : Selection} (checked : Checked selected received)
    {coordinate : ℚ}
    (inCell : selected.first.coordinate ≤ coordinate ∧ coordinate ≤ selected.last.coordinate) :
    let ages := selected.agesAt coordinate
    received.report.trapGap.Contains (ages.trapAge - ages.chargeAge) ∧
    received.report.sealGap.Contains (ages.sealAge - ages.chargeAge) := by
  have unit := selected.position_in_unit checked.valid inCell
  rw [checked.original, checked.valid.2.2.2]
  dsimp only [Selection.agesAt, mixedAges, summarize]
  rw [blend_sub, blend_sub]
  exact ⟨blend_in_endpoint_band unit, blend_in_endpoint_band unit⟩

#print axioms mixed_ages_ordered
#print axioms blend_in_endpoint_band
#print axioms check_accepts
#print axioms Selection.position_in_unit
#print axioms Checked.shared_chronology_in_cell
#print axioms Checked.gaps_enclosed

end GeoLean.ReservoirFormation.R03.ChargeOrder
