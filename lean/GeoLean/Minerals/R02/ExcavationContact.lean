import GeoLean.Coupling.ReactionConstitutiveBalance

/-! Per-stage shear margins for one selected contact patch. The scope assumes
an adopted compressive planar contact, fixed loads at each stage, and a
calibrated pore pressure enclosure on the same patch. -/
namespace GeoLean.Minerals.R02.ExcavationContact

open GeoLean.General (SourceIndex)
open GeoLean.Coupling.ReactionConstitutiveBalance (Affine Band)

inductive MarginSign where
  | positiveMargin
  | negativeMargin
  | unresolved
  deriving DecidableEq

def classify (band : Band) : MarginSign :=
  if 0 < band.lower then .positiveMargin
  else if band.upper < 0 then .negativeMargin
  else .unresolved

def MarginSign.Sound (sign : MarginSign) (band : Band) (value : ℚ) : Prop :=
  match sign with
  | .positiveMargin => 0 < value
  | .negativeMargin => value < 0
  | .unresolved => band.lower ≤ 0 ∧ 0 ≤ band.upper

theorem classify_sound (band : Band) {value : ℚ} (enclosed : band.Contains value) :
    (classify band).Sound band value := by
  unfold classify
  split
  · exact lt_of_lt_of_le ‹0 < band.lower› enclosed.1
  · split
    · exact lt_of_le_of_lt enclosed.2 ‹band.upper < 0›
    · exact ⟨le_of_not_gt ‹¬ 0 < band.lower›, le_of_not_gt ‹¬ band.upper < 0›⟩

structure Stage where
  id : String
  start : ℚ
  finish : ℚ
  area : ℚ
  normalForce : ℚ
  drivingForce : ℚ
  friction : ℚ
  cohesion : ℚ
  support : ℚ
  porePressure : Band
  deriving DecidableEq

def Stage.Admissible (stage : Stage) : Prop :=
  stage.id ≠ "" ∧ stage.start < stage.finish ∧ 0 < stage.area ∧
    0 ≤ stage.drivingForce ∧ 0 ≤ stage.friction ∧ 0 ≤ stage.cohesion ∧ 0 ≤ stage.support ∧
    0 ≤ stage.porePressure.lower ∧ stage.porePressure.lower ≤ stage.porePressure.upper ∧
    stage.porePressure.upper * stage.area < stage.normalForce

instance (stage : Stage) : Decidable stage.Admissible := by
  unfold Stage.Admissible
  infer_instance

def Stage.margin (stage : Stage) (pressure : ℚ) : ℚ :=
  stage.cohesion + stage.support + stage.friction * (stage.normalForce - pressure * stage.area) -
    stage.drivingForce

def Stage.pressureLaw (stage : Stage) : Affine :=
  ⟨stage.cohesion + stage.support + stage.friction * stage.normalForce - stage.drivingForce,
    -(stage.friction * stage.area)⟩

theorem Stage.margin_eq_pressureLaw (stage : Stage) (pressure : ℚ) :
    stage.margin pressure = stage.pressureLaw.atExtent pressure := by
  unfold margin pressureLaw Affine.atExtent
  dsimp
  ring

structure Assessment where
  stageId : String
  margin : Band
  verdict : MarginSign
  deriving DecidableEq

def Stage.assessment (stage : Stage) : Assessment :=
  let margin := stage.pressureLaw.range stage.porePressure
  ⟨stage.id, margin, classify margin⟩

theorem Stage.contact_compression (stage : Stage) (valid : stage.Admissible)
    {pressure : ℚ} (contained : stage.porePressure.Contains pressure) :
    0 < stage.normalForce - pressure * stage.area := by
  rcases valid with ⟨_, _, area, _, _, _, _, _, _, normal⟩
  exact sub_pos.mpr ((mul_le_mul_of_nonneg_right contained.2 area.le).trans_lt normal)

theorem Stage.margin_enclosed (stage : Stage) {pressure : ℚ}
    (contained : stage.porePressure.Contains pressure) :
    stage.assessment.margin.Contains (stage.margin pressure) := by
  rw [stage.margin_eq_pressureLaw]
  exact stage.pressureLaw.range_encloses contained

def covers (start finish : ℚ) : List Stage → Bool
  | [] => decide (start = finish)
  | stage :: rest => decide (start = stage.start) && covers stage.finish finish rest

structure Origins where
  chart : SourceIndex
  law : SourceIndex
  stageRoster : SourceIndex
  loadHistory : SourceIndex
  porePressure : SourceIndex
  assessment : SourceIndex
  patch : String
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Selection where
  origins : Origins
  stages : List Stage
  assessments : List Assessment
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.patch ≠ "" ∧ selected.origins.start < selected.origins.finish ∧
    selected.stages ≠ [] ∧ (selected.stages.map Stage.id).Nodup ∧
      covers selected.origins.start selected.origins.finish selected.stages = true) ∧
  (∀ stage ∈ selected.stages, stage.Admissible) ∧
  selected.assessments = selected.stages.map Stage.assessment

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

theorem Checked.stage_margin_sound {selected received : Selection} (checked : Checked selected received)
    {stage : Stage} (member : stage ∈ selected.stages) {pressure : ℚ}
    (contained : stage.porePressure.Contains pressure) :
    0 < stage.normalForce - pressure * stage.area ∧
      stage.assessment ∈ received.assessments ∧
      stage.assessment.margin.Contains (stage.margin pressure) ∧
      stage.assessment.verdict.Sound stage.assessment.margin (stage.margin pressure) := by
  have reported : stage.assessment ∈ received.assessments := by
    rw [checked.original, checked.valid.2.2]
    exact List.mem_map.mpr ⟨stage, member, rfl⟩
  exact ⟨stage.contact_compression (checked.valid.2.1 stage member) contained,
    reported, stage.margin_enclosed contained, classify_sound _ (stage.margin_enclosed contained)⟩

#print axioms classify_sound
#print axioms Stage.margin_eq_pressureLaw
#print axioms Stage.contact_compression
#print axioms Stage.margin_enclosed
#print axioms check_accepts
#print axioms Checked.stage_margin_sound

end GeoLean.Minerals.R02.ExcavationContact
