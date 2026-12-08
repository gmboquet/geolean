import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Exact conservative interface lemmas for the fully wet flat-bed two-field
shallow-water model. The speed result is conditional on positive wet support. -/
namespace GeoLean.Dynamics.ShallowWaterFlux

structure Cell where
  depth : ℚ
  discharge : ℚ
  deriving DecidableEq, Repr

def Cell.reflected (cell : Cell) : Cell := ⟨cell.depth, -cell.discharge⟩

def Cell.physicalFlux (cell : Cell) (gravity : ℚ) : Cell :=
  ⟨cell.discharge, cell.discharge * cell.discharge / cell.depth + gravity * cell.depth * cell.depth / 2⟩

/-- The two components are water flux and momentum flux, respectively. -/
def rusanov (gravity speed : ℚ) (left right : Cell) : Cell :=
  let a := left.physicalFlux gravity
  let b := right.physicalFlux gravity
  ⟨(a.depth + b.depth - speed * (right.depth - left.depth)) / 2,
    (a.discharge + b.discharge - speed * (right.discharge - left.discharge)) / 2⟩

/-- The reflected wall exchanges momentum but has no through-water flux. -/
theorem wallWaterFlux_zero (gravity speed : ℚ) (cell : Cell) :
    (rusanov gravity speed cell.reflected cell).depth = 0 ∧
      (rusanov gravity speed cell cell.reflected).depth = 0 := by
  simp [rusanov, Cell.reflected, Cell.physicalFlux]

/-- A ghost with the same depth and discharge reflected about the target
prescribes the water flux at a fully wet flat-bed boundary face. -/
theorem prescribedWaterFlux (gravity speed target : ℚ) (cell : Cell) :
    (rusanov gravity speed ⟨cell.depth, 2 * target - cell.discharge⟩ cell).depth = target := by
  simp only [rusanov, Cell.physicalFlux, sub_self, mul_zero]
  ring

theorem wallMomentumFlux_signed (gravity speed : ℚ) (cell : Cell) :
    (rusanov gravity speed cell.reflected cell).discharge =
      (cell.physicalFlux gravity).discharge - speed * cell.discharge ∧
    (rusanov gravity speed cell cell.reflected).discharge =
      (cell.physicalFlux gravity).discharge + speed * cell.discharge := by
  simp only [rusanov, Cell.reflected, Cell.physicalFlux]
  have reflected : -cell.discharge * -cell.discharge = cell.discharge * cell.discharge := by ring
  rw [reflected]
  constructor <;> ring

private def lastFace (left : ℚ) : List (ℚ × ℚ) → ℚ
  | [] => left
  | (right, _) :: rest => lastFace right rest

/-- A row contains the exact right face and the integrated change of one cell.
Its left face is the preceding row's right face. -/
def signedRowResiduals (duration left : ℚ) : List (ℚ × ℚ) → List ℚ
  | [] => []
  | (right, change) :: rest =>
    (change - duration * (left - right)) :: signedRowResiduals duration right rest

theorem signedRowResiduals_balance (duration left : ℚ) (rows : List (ℚ × ℚ)) :
    (signedRowResiduals duration left rows).sum =
      (rows.map Prod.snd).sum - duration * (left - lastFace left rows) := by
  induction rows generalizing left with
  | nil => simp [signedRowResiduals, lastFace]
  | cons row rest ih =>
    obtain ⟨right, change⟩ := row
    simp only [signedRowResiduals, lastFace, List.sum_cons, List.map_cons, ih]
    ring

/-- Exact local residuals suffice for downstream total-inventory agreement. -/
theorem inventory_of_zero_local_residuals (duration left : ℚ) (rows : List (ℚ × ℚ))
    (allZero : ∀ residual ∈ signedRowResiduals duration left rows, residual = 0) :
    (rows.map Prod.snd).sum = duration * (left - lastFace left rows) := by
  have sumZero : ∀ residuals : List ℚ, (∀ val ∈ residuals, val = 0) → residuals.sum = 0 := by
    intro residuals
    induction residuals with
    | nil => simp
    | cons val rest ih =>
      intro all
      rw [List.sum_cons, all val (List.mem_cons_self), ih (fun x member => all x (List.mem_cons_of_mem _ member))]
      simp
  have observed := sumZero _ allZero
  rw [signedRowResiduals_balance] at observed
  exact sub_eq_zero.mp observed

/-- A squared rational side condition avoids numerical evaluation of the wave
speed while bounding both characteristic speeds in the qualified wet range. -/
theorem characteristic_speed_sound (gravity depth maxDepth velocity maxVelocity speed : ℝ)
    (gravityNonnegative : 0 ≤ gravity) (depthBound : depth ≤ maxDepth)
    (velocityBound : |velocity| ≤ maxVelocity) (margin : 0 ≤ speed - maxVelocity)
    (squared : gravity * maxDepth ≤ (speed - maxVelocity)^2) :
    |velocity| + Real.sqrt (gravity * depth) ≤ speed := by
  have rootBound : Real.sqrt (gravity * depth) ≤ speed - maxVelocity :=
    Real.sqrt_le_iff.mpr ⟨margin, (mul_le_mul_of_nonneg_left depthBound gravityNonnegative).trans squared⟩
  linarith only [rootBound, velocityBound]

/-- A conservative interpolation on a face cannot exceed the larger depth or
the common absolute velocity bound of the two strictly wet cell states. -/
theorem conservative_segment_bounds (z leftDepth rightDepth leftDischarge rightDischarge maxDepth maxVelocity : ℝ)
    (zLow : 0 ≤ z) (zHigh : z ≤ 1)
    (leftWet : 0 < leftDepth) (rightWet : 0 < rightDepth)
    (leftDepthBound : leftDepth ≤ maxDepth) (rightDepthBound : rightDepth ≤ maxDepth)
    (leftVelocity : |leftDischarge| ≤ maxVelocity * leftDepth)
    (rightVelocity : |rightDischarge| ≤ maxVelocity * rightDepth) :
    let h := (1-z) * leftDepth + z * rightDepth
    let q := (1-z) * leftDischarge + z * rightDischarge
    0 < h ∧ h ≤ maxDepth ∧ |q / h| ≤ maxVelocity := by
  let h := (1-z) * leftDepth + z * rightDepth
  let q := (1-z) * leftDischarge + z * rightDischarge
  have complement : 0 ≤ 1-z := sub_nonneg.mpr zHigh
  have wet : 0 < h := by
    apply lt_of_lt_of_le (b := min leftDepth rightDepth)
    · exact lt_min leftWet rightWet
    · have left := mul_le_mul_of_nonneg_left (min_le_left leftDepth rightDepth) complement
      have right := mul_le_mul_of_nonneg_left (min_le_right leftDepth rightDepth) zLow
      dsimp [h]
      linarith only [left, right]
  have covered : h ≤ maxDepth := by
    have left := mul_le_mul_of_nonneg_left leftDepthBound complement
    have right := mul_le_mul_of_nonneg_left rightDepthBound zLow
    dsimp [h]
    linarith only [left, right]
  refine ⟨wet, covered, ?_⟩
  rw [abs_div, abs_of_pos wet, div_le_iff₀ wet]
  calc
    |q| ≤ (1-z) * |leftDischarge| + z * |rightDischarge| := by
      simpa only [q, abs_mul, abs_of_nonneg complement, abs_of_nonneg zLow] using
        abs_add_le ((1-z)*leftDischarge) (z*rightDischarge)
    _ ≤ (1-z) * (maxVelocity*leftDepth) + z * (maxVelocity*rightDepth) :=
      add_le_add (mul_le_mul_of_nonneg_left leftVelocity complement) (mul_le_mul_of_nonneg_left rightVelocity zLow)
    _ = maxVelocity * h := by dsimp [h]; ring

theorem face_signal_sound
    (z leftDepth rightDepth leftDischarge rightDischarge gravity maxDepth maxVelocity speed : ℝ)
    (zLow : 0 ≤ z) (zHigh : z ≤ 1)
    (leftWet : 0 < leftDepth) (rightWet : 0 < rightDepth)
    (leftDepthBound : leftDepth ≤ maxDepth) (rightDepthBound : rightDepth ≤ maxDepth)
    (leftVelocity : |leftDischarge| ≤ maxVelocity * leftDepth)
    (rightVelocity : |rightDischarge| ≤ maxVelocity * rightDepth)
    (gravityNonnegative : 0 ≤ gravity) (margin : 0 ≤ speed - maxVelocity)
    (squared : gravity * maxDepth ≤ (speed - maxVelocity)^2) :
    let h := (1-z) * leftDepth + z * rightDepth
    let q := (1-z) * leftDischarge + z * rightDischarge
    |q / h| + Real.sqrt (gravity * h) ≤ speed := by
  obtain ⟨_, depthBound, velocityBound⟩ :=
    conservative_segment_bounds z leftDepth rightDepth leftDischarge rightDischarge maxDepth maxVelocity zLow zHigh
      leftWet rightWet leftDepthBound rightDepthBound leftVelocity rightVelocity
  exact characteristic_speed_sound gravity _ maxDepth _ maxVelocity speed gravityNonnegative depthBound velocityBound
    margin squared

#print axioms wallWaterFlux_zero
#print axioms wallMomentumFlux_signed
#print axioms inventory_of_zero_local_residuals
#print axioms face_signal_sound

end GeoLean.Dynamics.ShallowWaterFlux
