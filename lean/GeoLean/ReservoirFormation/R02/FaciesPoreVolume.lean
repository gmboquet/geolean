import GeoLean.Coupling.ReactionConstitutiveBalance
import GeoLean.FEM.ConservativeCellTransfer

/-! Conditional pore volume on two disjoint fixed-area facies cells. Each
material law and every supplied extent band stays on its own selected chart. -/
namespace GeoLean.ReservoirFormation.R02.FaciesPoreVolume

open GeoLean.General MeasureTheory
open GeoLean.Coupling.ReactionConstitutiveBalance (Affine Band)
open GeoLean.FEM.ConservativeCellTransfer (Interval)

inductive Facies where
  | clastic
  | carbonate
  deriving DecidableEq

structure Geometry where
  original : SourceIndex
  frame : SourceIndex
  chart : SourceIndex
  material : String
  depth : Interval
  deriving DecidableEq

def Geometry.bulkVolume (cell : Geometry) (area : ℚ) : ℚ := area * cell.depth.width

theorem Geometry.exact_bulk_volume (cell : Geometry) (area : ℚ)
    (ordered : cell.depth.lower ≤ cell.depth.upper) :
    (cell.bulkVolume area : ℝ) = (area : ℝ) * volume.real cell.depth.domain := by
  rw [cell.depth.width_is_measure ordered]
  simp only [bulkVolume, Rat.cast_mul]

theorem ordered_depths_disjoint {left right : Interval} (ordered : left.upper ≤ right.lower) :
    Disjoint left.domain right.domain := by
  refine Set.disjoint_left.mpr ?_
  intro coordinate inLeft inRight
  exact (not_lt_of_ge ((Rat.cast_le.mpr ordered).trans inRight.1)) inLeft.2

structure Law where
  original : SourceIndex
  chart : SourceIndex
  material : String
  facies : Facies
  domain : Band
  porosity : Affine
  deriving DecidableEq

private def unitBand : Band := ⟨0, 1⟩

structure Cell where
  geometry : Geometry
  law : Law
  extentOriginal : SourceIndex
  opening : Band
  closing : Band
  tube : List Band
  deriving DecidableEq

def Cell.Valid (cell : Cell) (facies : Facies) (frame : SourceIndex) : Prop :=
  cell.geometry.frame = frame ∧ cell.geometry.depth.lower < cell.geometry.depth.upper ∧
    cell.law.facies = facies ∧ cell.law.chart = cell.geometry.chart ∧ cell.law.material = cell.geometry.material ∧
    cell.law.domain.Inside unitBand ∧ cell.law.domain.lower < cell.law.domain.upper ∧
    (cell.law.porosity.range cell.law.domain).Inside unitBand ∧
    cell.opening.Inside cell.law.domain ∧ cell.closing.Inside cell.law.domain ∧ cell.tube ≠ [] ∧
    ∀ stage ∈ cell.tube, stage.Inside cell.law.domain

instance (cell : Cell) (facies : Facies) (frame : SourceIndex) : Decidable (cell.Valid facies frame) := by
  unfold Cell.Valid
  infer_instance

def Cell.poreVolume (cell : Cell) (area extent : ℚ) : ℚ :=
  cell.geometry.bulkVolume area * cell.law.porosity.atExtent extent

private def Cell.poreLaw (cell : Cell) (area : ℚ) : Affine :=
  let bulk := cell.geometry.bulkVolume area
  ⟨bulk * cell.law.porosity.intercept, bulk * cell.law.porosity.slope⟩

private theorem pore_law_at (cell : Cell) (area extent : ℚ) :
    (cell.poreLaw area).atExtent extent = cell.poreVolume area extent := by
  simp only [Cell.poreLaw, Cell.poreVolume, Affine.atExtent]
  ring

structure Projection where
  opening : Band
  closing : Band
  change : Band
  deriving DecidableEq

def Cell.project (cell : Cell) (area : ℚ) : Projection :=
  let law := cell.poreLaw area
  ⟨law.range cell.opening, law.range cell.closing, law.changeRange cell.opening cell.closing⟩

def Projection.Covers (projected : Projection) (opening closing : ℚ) : Prop :=
  projected.opening.Contains opening ∧ projected.closing.Contains closing ∧
    projected.change.Contains (closing - opening)

theorem Cell.project_sound (cell : Cell) (area : ℚ) {before after : ℚ}
    (old : cell.opening.Contains before) (new : cell.closing.Contains after) :
    (cell.project area).Covers (cell.poreVolume area before) (cell.poreVolume area after) := by
  have first := (cell.poreLaw area).range_encloses old
  have last := (cell.poreLaw area).range_encloses new
  have delta := (cell.poreLaw area).change_enclosed old new
  simpa only [Projection.Covers, Cell.project, pore_law_at] using And.intro first (And.intro last delta)

structure Support where
  request : SourceIndex
  partition : SourceIndex
  frame : SourceIndex
  datum : SourceIndex
  area : ℚ
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Selection where
  version : String
  support : Support
  clastic : Cell
  carbonate : Cell
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.version = "geolean-reservoir-r02-facies-pore-volume/1" ∧
    0 < selected.support.area ∧ selected.support.start < selected.support.finish ∧
    selected.clastic.geometry.depth.upper ≤ selected.carbonate.geometry.depth.lower ∧
    selected.clastic.geometry.material ≠ selected.carbonate.geometry.material ∧
    selected.clastic.law.original.digest ≠ selected.carbonate.law.original.digest ∧
    selected.clastic.Valid .clastic selected.support.frame ∧
    selected.carbonate.Valid .carbonate selected.support.frame

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

private def added (left right : Band) : Band :=
  ⟨left.lower + right.lower, left.upper + right.upper⟩

private theorem addition_enclosed {left right : Band} {first second : ℚ}
    (firstIn : left.Contains first) (secondIn : right.Contains second) :
    (added left right).Contains (first + second) :=
  ⟨add_le_add firstIn.1 secondIn.1, add_le_add firstIn.2 secondIn.2⟩

structure Report where
  clastic : Projection
  carbonate : Projection
  combinedChange : Band
  deriving DecidableEq

def calculate (selection : Selection) : Report :=
  let clastic := selection.clastic.project selection.support.area
  let carbonate := selection.carbonate.project selection.support.area
  ⟨clastic, carbonate, added clastic.change carbonate.change⟩

def accepts (selected submitted : Selection) (reported : Report) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ reported = calculate selected)

theorem checked_pore_volumes {selected submitted : Selection} {report : Report}
    (accepted : accepts selected submitted report = true)
    {clasticBefore clasticAfter carbonateBefore carbonateAfter : ℚ}
    (oldC : selected.clastic.opening.Contains clasticBefore)
    (newC : selected.clastic.closing.Contains clasticAfter)
    (oldK : selected.carbonate.opening.Contains carbonateBefore)
    (newK : selected.carbonate.closing.Contains carbonateAfter) :
    let area := selected.support.area
    let c₀ := selected.clastic.poreVolume area clasticBefore
    let c₁ := selected.clastic.poreVolume area clasticAfter
    let k₀ := selected.carbonate.poreVolume area carbonateBefore
    let k₁ := selected.carbonate.poreVolume area carbonateAfter
    submitted = selected ∧ selected.Valid ∧
      Disjoint selected.clastic.geometry.depth.domain selected.carbonate.geometry.depth.domain ∧
      report.clastic.Covers c₀ c₁ ∧ report.carbonate.Covers k₀ k₁ ∧
      report.combinedChange.Contains ((c₁ + k₁) - (c₀ + k₀)) := by
  obtain ⟨same, valid, rfl⟩ := of_decide_eq_true accepted
  dsimp
  have clastic := selected.clastic.project_sound selected.support.area oldC newC
  have carbonate := selected.carbonate.project_sound selected.support.area oldK newK
  refine ⟨same, valid, ordered_depths_disjoint valid.2.2.2.1, clastic, carbonate, ?_⟩
  convert addition_enclosed clastic.2.2 carbonate.2.2 using 1
  ring

end GeoLean.ReservoirFormation.R02.FaciesPoreVolume
