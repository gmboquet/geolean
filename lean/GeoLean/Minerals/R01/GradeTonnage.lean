import GeoLean.FEM.ConservativeCellTransfer

/-! Deterministic grade and tonnage enclosures on one selected footprint.
The adopter supplies original block geometry, constant footprint area, density
and a whole-block assay enclosure on that same spatial support. -/
namespace GeoLean.Minerals.R01.GradeTonnage

open GeoLean.FEM.ConservativeCellTransfer (Interval)
open MeasureTheory

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (value : ℚ) : Prop :=
  band.lower ≤ value ∧ value ≤ band.upper

def Band.ValidGrade (band : Band) : Prop := 0 ≤ band.lower ∧ band.lower ≤ band.upper ∧ band.upper ≤ 1

instance (band : Band) : Decidable band.ValidGrade := by
  unfold Band.ValidGrade
  infer_instance

def Band.plus (a b : Band) : Band := ⟨a.lower + b.lower, a.upper + b.upper⟩

theorem Band.plus_covers {a b : Band} {x y : ℚ} (left : a.Contains x) (right : b.Contains y) :
    (a.plus b).Contains (x + y) :=
  ⟨add_le_add left.1 right.1, add_le_add left.2 right.2⟩

structure Support where
  footprint : String
  depth : Interval
  deriving DecidableEq

structure Block where
  name : String
  assay : String
  support : Support
  density : ℚ
  deriving DecidableEq

def Block.rockMass (block : Block) (area : ℚ) : ℚ :=
  area * block.support.depth.width * block.density

/-- The selected constant cross-section factor multiplies the exact depth
measure before density converts the resulting volume to tonnes. -/
theorem Block.rock_mass_exact (block : Block) (area : ℚ)
    (ordered : block.support.depth.lower ≤ block.support.depth.upper) :
    (block.rockMass area : ℝ) =
      (area : ℝ) * volume.real block.support.depth.domain * (block.density : ℝ) := by
  rw [block.support.depth.width_is_measure ordered]
  simp only [rockMass, Rat.cast_mul]

structure Assay where
  original : String
  support : Support
  grade : Band
  deriving DecidableEq

structure Row where
  block : Block
  assay : Assay
  deriving DecidableEq

def Row.Valid (row : Row) : Prop :=
  row.assay.original = row.block.assay ∧ row.assay.support = row.block.support ∧
    0 < row.block.support.depth.width ∧ 0 < row.block.density ∧ row.assay.grade.ValidGrade

instance (row : Row) : Decidable row.Valid := by
  unfold Row.Valid
  infer_instance

structure Scope where
  footprint : String
  area : ℚ
  cutoff : ℚ
  blocks : List Block

def Scope.Valid (scope : Scope) : Prop :=
  (0 < scope.area ∧ 0 ≤ scope.cutoff ∧ scope.cutoff ≤ 1) ∧
    scope.blocks ≠ [] ∧ (scope.blocks.map Block.name).Nodup ∧ (scope.blocks.map Block.assay).Nodup ∧
    scope.blocks.all (fun block => decide (block.support.footprint = scope.footprint)) = true ∧
    scope.blocks.Pairwise (fun left right => left.support.depth.upper ≤ right.support.depth.lower)

instance (scope : Scope) : Decidable scope.Valid := by
  unfold Scope.Valid
  infer_instance

structure Amount where
  oreTonnes : ℚ
  metalTonnes : ℚ
  deriving DecidableEq, Repr

def Amount.plus (a b : Amount) : Amount := ⟨a.oreTonnes + b.oreTonnes, a.metalTonnes + b.metalTonnes⟩

structure Bounds where
  oreTonnes : Band
  metalTonnes : Band
  deriving DecidableEq, Repr

def Bounds.Covers (bound : Bounds) (actual : Amount) : Prop :=
  bound.oreTonnes.Contains actual.oreTonnes ∧ bound.metalTonnes.Contains actual.metalTonnes

def Bounds.plus (a b : Bounds) : Bounds :=
  ⟨a.oreTonnes.plus b.oreTonnes, a.metalTonnes.plus b.metalTonnes⟩

theorem Bounds.plus_covers {a b : Bounds} {x y : Amount}
    (left : a.Covers x) (right : b.Covers y) : (a.plus b).Covers (x.plus y) :=
  ⟨Band.plus_covers left.1 right.1, Band.plus_covers left.2 right.2⟩

def actualBlock (mass cutoff grade : ℚ) : Amount :=
  if cutoff ≤ grade then ⟨mass, mass * grade⟩ else ⟨0, 0⟩

/-- Include a block at the cutoff. Blocks whose grade band straddles
the cutoff retain zero lower ore mass and their full possible upper mass. -/
def blockBounds (mass cutoff : ℚ) (grade : Band) : Bounds :=
  if cutoff ≤ grade.lower then ⟨⟨mass, mass⟩, ⟨mass * grade.lower, mass * grade.upper⟩⟩
  else if grade.upper < cutoff then ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  else ⟨⟨0, mass⟩, ⟨0, mass * grade.upper⟩⟩

theorem block_covers {mass cutoff actual : ℚ} {grade : Band}
    (positive : 0 ≤ mass) (admitted : grade.ValidGrade) (within : grade.Contains actual) :
    (blockBounds mass cutoff grade).Covers (actualBlock mass cutoff actual) := by
  unfold blockBounds actualBlock
  split
  · rename_i definite
    rw [if_pos (definite.trans within.1)]
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨mul_le_mul_of_nonneg_left within.1 positive,
      mul_le_mul_of_nonneg_left within.2 positive⟩⟩
  · split
    · rename_i excluded
      rw [if_neg (not_le_of_gt (lt_of_le_of_lt within.2 excluded))]
      exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
    · by_cases eligible : cutoff ≤ actual
      · rw [if_pos eligible]
        exact ⟨⟨positive, le_rfl⟩, ⟨mul_nonneg positive (admitted.1.trans within.1),
          mul_le_mul_of_nonneg_left within.2 positive⟩⟩
      · rw [if_neg eligible]
        exact ⟨⟨le_rfl, positive⟩, ⟨le_rfl, mul_nonneg positive (admitted.1.trans admitted.2.1)⟩⟩

def calculate (scope : Scope) : List Row → Bounds
  | [] => ⟨⟨0, 0⟩, ⟨0, 0⟩⟩
  | row :: tail =>
    (blockBounds (row.block.rockMass scope.area) scope.cutoff row.assay.grade).plus (calculate scope tail)

def actualStock (scope : Scope) : List Row → List ℚ → Amount
  | row :: tail, grade :: grades =>
    (actualBlock (row.block.rockMass scope.area) scope.cutoff grade).plus (actualStock scope tail grades)
  | _, _ => ⟨0, 0⟩

theorem aggregate_covers {scope : Scope} {rows : List Row} {grades : List ℚ}
    (positiveArea : 0 ≤ scope.area) (rowsValid : ∀ row ∈ rows, row.Valid)
    (within : List.Forall₂ (fun row grade => row.assay.grade.Contains grade) rows grades) :
    (calculate scope rows).Covers (actualStock scope rows grades) := by
  induction within with
  | nil => exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩
  | @cons row grade tail grades enclosed _ ih =>
    have valid := rowsValid row (List.mem_cons_self)
    have mass : 0 ≤ row.block.rockMass scope.area :=
      mul_nonneg (mul_nonneg positiveArea valid.2.2.1.le) valid.2.2.2.1.le
    exact Bounds.plus_covers (block_covers mass valid.2.2.2.2 enclosed)
      (ih (fun next mem => rowsValid next (List.mem_cons_of_mem _ mem)))

def accepts (scope : Scope) (rows : List Row) (reported : Bounds) : Bool :=
  decide (scope.Valid ∧ rows.map Row.block = scope.blocks ∧
    rows.all (fun row => decide row.Valid) = true ∧ reported = calculate scope rows)

/-- Every simultaneous choice of grades in the exact matched original
whole-block enclosures yields an ore mass and contained metal mass in bounds. -/
theorem checkedGradeTonnage {scope : Scope} {rows : List Row} {reported : Bounds}
    (checked : accepts scope rows reported = true) :
    scope.Valid ∧ rows.map Row.block = scope.blocks ∧
      (∀ row ∈ rows, row.Valid) ∧
      ∀ grades, List.Forall₂ (fun row grade => row.assay.grade.Contains grade) rows grades →
        reported.Covers (actualStock scope rows grades) := by
  obtain ⟨selected, same, valid, result⟩ := of_decide_eq_true checked
  have allValid : ∀ row ∈ rows, row.Valid := by
    simpa only [List.all_eq_true, decide_eq_true_eq] using valid
  refine ⟨selected, same, allValid, ?_⟩
  intro grades supported
  rw [result]
  exact aggregate_covers selected.1.1.le allValid supported

end GeoLean.Minerals.R01.GradeTonnage
