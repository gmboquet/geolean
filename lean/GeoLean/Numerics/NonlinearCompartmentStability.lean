import GeoLean.Numerics.CompartmentContinuousError
import GeoLean.Numerics.CompartmentProductEnvelope

/-! Donor-dependent transfer rates can retain the stability of a conservative
Euler update without a constant transition matrix. -/
namespace GeoLean.Numerics.NonlinearCompartmentStability

open Set
open scoped BigOperators
open CompartmentProductEnvelope (boundaryIncidence advance_inventory_with_boundary)
open CompartmentContinuousError (accumulated_defects)
open ConservativeCompartmentSeries (squared_complement_decrease)

variable {Cell Edge : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Edge]

structure Law (Cell Edge : Type*) where
  donor : Edge → Cell
  receiver : Edge → Option Cell
  rate : Edge → ℝ → ℝ
  supply : Cell → ℝ

def Law.withdrawal (law : Law Cell Edge) (cell : Cell) (stock : ℝ) : ℝ :=
  ∑ edge, if cell = law.donor edge then law.rate edge stock else 0

def Law.incoming (law : Law Cell Edge) (stock : Cell → ℝ) (cell : Cell) : ℝ :=
  ∑ edge, if some cell = law.receiver edge then law.rate edge (stock (law.donor edge)) else 0

def Law.exteriorLoss (law : Law Cell Edge) (stock : Cell → ℝ) : ℝ :=
  ∑ edge, if law.receiver edge = none then law.rate edge (stock (law.donor edge)) else 0

def Law.step (law : Law Cell Edge) (duration : ℝ) (stock : Cell → ℝ) (cell : Cell) : ℝ :=
  stock cell + duration * (∑ edge, boundaryIncidence law.donor law.receiver cell edge *
    law.rate edge (stock (law.donor edge))) + duration * law.supply cell

theorem Law.step_inventory (law : Law Cell Edge) (duration : ℝ) (stock : Cell → ℝ) :
    (∑ cell, law.step duration stock cell) =
      (∑ cell, stock cell) + (∑ cell, duration * law.supply cell) - duration * law.exteriorLoss stock :=
  advance_inventory_with_boundary law.donor law.receiver duration stock
    (fun cell => duration * law.supply cell) (fun edge => law.rate edge (stock (law.donor edge)))

theorem Law.step_split (law : Law Cell Edge) (duration : ℝ) (stock : Cell → ℝ) (cell : Cell) :
    law.step duration stock cell =
      stock cell - duration * law.withdrawal cell (stock cell) +
        duration * (law.supply cell + law.incoming stock cell) := by
  have edgeSplit (edge : Edge) : boundaryIncidence law.donor law.receiver cell edge *
      law.rate edge (stock (law.donor edge)) =
      (if some cell = law.receiver edge then law.rate edge (stock (law.donor edge)) else 0) -
        (if cell = law.donor edge then law.rate edge (stock cell) else 0) := by
    by_cases outgoing : cell = law.donor edge <;> simp [boundaryIncidence, sub_mul, ite_mul, outgoing]
  unfold Law.step Law.withdrawal Law.incoming
  simp_rw [edgeSplit, Finset.sum_sub_distrib]
  ring

theorem Law.step_monotoneOn (law : Law Cell Edge) {duration : ℝ} {lower upper : Cell → ℝ}
    (clock : 0 ≤ duration)
    (rates : ∀ edge, MonotoneOn (law.rate edge) (Icc (lower (law.donor edge)) (upper (law.donor edge))))
    (retention : ∀ cell, MonotoneOn (fun x => x - duration * law.withdrawal cell x)
      (Icc (lower cell) (upper cell))) :
    MonotoneOn (law.step duration) (Icc lower upper) := by
  intro x xBox y yBox ordered cell
  have retained := retention cell ⟨xBox.1 cell, xBox.2 cell⟩ ⟨yBox.1 cell, yBox.2 cell⟩ (ordered cell)
  have incoming : law.incoming x cell ≤ law.incoming y cell := by
    unfold Law.incoming
    apply Finset.sum_le_sum
    intro edge _
    by_cases receives : some cell = law.receiver edge
    · simpa only [receives, if_true] using rates edge
        ⟨xBox.1 (law.donor edge), xBox.2 (law.donor edge)⟩
        ⟨yBox.1 (law.donor edge), yBox.2 (law.donor edge)⟩ (ordered (law.donor edge))
    · simp [receives]
  rw [law.step_split, law.step_split]
  exact add_le_add retained (mul_le_mul_of_nonneg_left (add_le_add_left incoming _) clock)

/-- Exterior loss increases on ordered states when each exterior rate does.
The internal incidences cancel, including a self-transfer. -/
theorem Law.ordered_inventory_gap (law : Law Cell Edge) {duration : ℝ} {lower upper x y : Cell → ℝ}
    (clock : 0 ≤ duration)
    (rates : ∀ edge, MonotoneOn (law.rate edge) (Icc (lower (law.donor edge)) (upper (law.donor edge))))
    (xBox : x ∈ Icc lower upper) (yBox : y ∈ Icc lower upper) (ordered : x ≤ y) :
    (∑ cell, law.step duration y cell) - (∑ cell, law.step duration x cell) ≤
      (∑ cell, y cell) - (∑ cell, x cell) := by
  have exteriorOrder : law.exteriorLoss x ≤ law.exteriorLoss y := by
    unfold Law.exteriorLoss
    apply Finset.sum_le_sum
    intro edge _
    by_cases exterior : law.receiver edge = none
    · simpa only [exterior, if_true] using rates edge
        ⟨xBox.1 (law.donor edge), xBox.2 (law.donor edge)⟩
        ⟨yBox.1 (law.donor edge), yBox.2 (law.donor edge)⟩ (ordered (law.donor edge))
    · simp [exterior]
  rw [law.step_inventory, law.step_inventory]
  linarith only [mul_le_mul_of_nonneg_left exteriorOrder clock]

def weightedMass (weights stock : Cell → ℝ) : ℝ := ∑ cell, weights cell * stock cell

def weightedGap (weights first second : Cell → ℝ) : ℝ := ∑ cell, weights cell * |first cell - second cell|

/-- Bracket two incomparable states by their coordinate minimum and maximum.
An ordered inventory gap bound then implies an L1 bound. -/
theorem box_weighted_nonexpansive (step : (Cell → ℝ) → Cell → ℝ) (weights : Cell → ℝ)
    {lower upper x y : Cell → ℝ} (positive : ∀ cell, 0 ≤ weights cell)
    (monotone : MonotoneOn step (Icc lower upper))
    (mass : ∀ a b, a ∈ Icc lower upper → b ∈ Icc lower upper → a ≤ b →
      weightedMass weights (step b) - weightedMass weights (step a) ≤
        weightedMass weights b - weightedMass weights a)
    (xBox : x ∈ Icc lower upper) (yBox : y ∈ Icc lower upper) :
    weightedGap weights (step x) (step y) ≤ weightedGap weights x y := by
  let lo : Cell → ℝ := fun cell => min (x cell) (y cell)
  let hi : Cell → ℝ := fun cell => max (x cell) (y cell)
  have loBox : lo ∈ Icc lower upper :=
    ⟨fun cell => le_min (xBox.1 cell) (yBox.1 cell), fun cell => (min_le_left _ _).trans (xBox.2 cell)⟩
  have hiBox : hi ∈ Icc lower upper :=
    ⟨fun cell => (xBox.1 cell).trans (le_max_left _ _), fun cell => max_le (xBox.2 cell) (yBox.2 cell)⟩
  have loX : lo ≤ x := fun _ => min_le_left _ _
  have loY : lo ≤ y := fun _ => min_le_right _ _
  have xHi : x ≤ hi := fun _ => le_max_left _ _
  have yHi : y ≤ hi := fun _ => le_max_right _ _
  have inventory := mass lo hi loBox hiBox (loX.trans xHi)
  calc
    _ ≤ ∑ cell, weights cell * (step hi cell - step lo cell) := by
      unfold weightedGap
      apply Finset.sum_le_sum
      intro cell _
      apply mul_le_mul_of_nonneg_left _ (positive cell)
      apply abs_le.mpr
      exact ⟨by linarith only [monotone loBox xBox loX cell, monotone yBox hiBox yHi cell],
        by linarith only [monotone xBox hiBox xHi cell, monotone loBox yBox loY cell]⟩
    _ = weightedMass weights (step hi) - weightedMass weights (step lo) := by
      simp only [weightedMass, mul_sub, Finset.sum_sub_distrib]
    _ ≤ weightedMass weights hi - weightedMass weights lo := inventory
    _ = _ := by
      simp only [weightedMass, weightedGap, ← Finset.sum_sub_distrib, ← mul_sub, lo, hi, max_sub_min_eq_abs]
      exact Finset.sum_congr rfl (fun cell _ => by rw [abs_sub_comm (y cell) (x cell)])

theorem Law.step_gap_nonexpansive (law : Law Cell Edge) {duration : ℝ} {lower upper x y : Cell → ℝ}
    (clock : 0 ≤ duration)
    (rates : ∀ edge, MonotoneOn (law.rate edge) (Icc (lower (law.donor edge)) (upper (law.donor edge))))
    (retention : ∀ cell, MonotoneOn (fun s => s - duration * law.withdrawal cell s)
      (Icc (lower cell) (upper cell)))
    (xBox : x ∈ Icc lower upper) (yBox : y ∈ Icc lower upper) :
    CompartmentContinuousError.gap (law.step duration x) (law.step duration y) ≤
      CompartmentContinuousError.gap x y := by
  have mass (a b : Cell → ℝ) (aa : a ∈ Icc lower upper) (bb : b ∈ Icc lower upper) (ordered : a ≤ b) :
      weightedMass (fun _ => 1) (law.step duration b) - weightedMass (fun _ => 1) (law.step duration a) ≤
        weightedMass (fun _ => 1) b - weightedMass (fun _ => 1) a := by
    simpa only [weightedMass, one_mul] using law.ordered_inventory_gap clock rates aa bb ordered
  simpa only [weightedGap, CompartmentContinuousError.gap, one_mul] using
    box_weighted_nonexpansive (law.step duration) (fun _ => 1) (fun _ => zero_le_one)
      (law.step_monotoneOn clock rates retention) mass xBox yBox

/-- The same local retention condition works for nonlinear and linear donor rates. -/
theorem retention_from_slope (withdrawal : ℝ → ℝ) {lower upper duration slope : ℝ}
    (clock : 0 ≤ duration) (guard : duration * slope ≤ 1)
    (bounded : ∀ a ∈ Icc lower upper, ∀ b ∈ Icc lower upper, a ≤ b →
      withdrawal b - withdrawal a ≤ slope * (b - a)) :
    MonotoneOn (fun stock => stock - duration * withdrawal stock) (Icc lower upper) := by
  intro a aa b bb ordered
  have increment : duration * (withdrawal b - withdrawal a) ≤ b - a := by
    calc
      _ ≤ duration * (slope * (b - a)) :=
        mul_le_mul_of_nonneg_left (bounded a aa b bb ordered) clock
      _ = (duration * slope) * (b - a) := by ring
      _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right guard (sub_nonneg.mpr ordered)
      _ = _ := one_mul _
  linarith only [increment]

/-- Book the eligible rainfall as a fixed soil supply and send the
complement of quadratic infiltration from soil to the fast reservoir. -/
noncomputable def quadraticRunoff (capacity uptake stock : ℝ) : ℝ := uptake * (1 - (1 - stock / capacity) ^ 2)

theorem quadratic_runoff_increment {capacity uptake a b : ℝ}
    (positiveCapacity : 0 < capacity) (supply : 0 ≤ uptake)
    (left : 0 ≤ a) (ordered : a ≤ b) (right : b ≤ capacity) :
    0 ≤ quadraticRunoff capacity uptake b - quadraticRunoff capacity uptake a ∧
    quadraticRunoff capacity uptake b - quadraticRunoff capacity uptake a ≤
      (2 * uptake / capacity) * (b - a) := by
  have bound := squared_complement_decrease (div_nonneg left positiveCapacity.le)
    (div_le_div_of_nonneg_right ordered positiveCapacity.le) ((div_le_one positiveCapacity).2 right)
  rw [show quadraticRunoff capacity uptake b - quadraticRunoff capacity uptake a =
      uptake * ((1 - a / capacity) ^ 2 - (1 - b / capacity) ^ 2) by unfold quadraticRunoff; ring]
  exact ⟨mul_nonneg supply bound.1,
    (mul_le_mul_of_nonneg_left bound.2 supply).trans_eq (by ring)⟩

theorem quadratic_runoff_monotone {capacity uptake : ℝ} (positiveCapacity : 0 < capacity)
    (supply : 0 ≤ uptake) : MonotoneOn (quadraticRunoff capacity uptake) (Icc 0 capacity) := by
  intro a aa b bb ordered
  exact sub_nonneg.mp (quadratic_runoff_increment positiveCapacity supply aa.1 ordered bb.2).1

noncomputable def quadraticSoilWithdrawal (capacity uptake evaporation drain stock : ℝ) : ℝ :=
  quadraticRunoff capacity uptake stock + (evaporation / capacity + drain) * stock

theorem quadratic_soil_retention {duration capacity uptake evaporation drain : ℝ}
    (clock : 0 ≤ duration) (positiveCapacity : 0 < capacity) (supply : 0 ≤ uptake)
    (guard : duration * ((2 * uptake + evaporation) / capacity + drain) ≤ 1) :
    MonotoneOn (fun stock => stock - duration * quadraticSoilWithdrawal capacity uptake evaporation drain stock)
      (Icc 0 capacity) := by
  apply retention_from_slope _ clock guard
  intro a aa b bb ordered
  have runoff := (quadratic_runoff_increment positiveCapacity supply aa.1 ordered bb.2).2
  unfold quadraticSoilWithdrawal
  rw [add_sub_add_comm]
  calc
    _ ≤ (2 * uptake / capacity) * (b - a) +
        ((evaporation / capacity + drain) * b - (evaporation / capacity + drain) * a) :=
      add_le_add_right runoff _
    _ = _ := by ring

/-- Endpoint checks keep the one soil coordinate in its physical interval.
Other finite caps require their own boundary argument. -/
theorem quadratic_soil_step_invariant {duration capacity uptake evaporation drain stock : ℝ}
    (clock : 0 ≤ duration) (positiveCapacity : 0 < capacity) (supply : 0 ≤ uptake)
    (evaporates : 0 ≤ evaporation) (drains : 0 ≤ drain)
    (guard : duration * ((2 * uptake + evaporation) / capacity + drain) ≤ 1)
    (input : stock ∈ Icc 0 capacity) :
    stock - duration * quadraticSoilWithdrawal capacity uptake evaporation drain stock + duration * uptake ∈
      Icc 0 capacity := by
  let step := fun s => s - duration * quadraticSoilWithdrawal capacity uptake evaporation drain s + duration * uptake
  have retention := quadratic_soil_retention clock positiveCapacity supply guard
  have monotone : MonotoneOn step (Icc 0 capacity) := fun _ hx _ hy ordered =>
    add_le_add_right (retention hx hy ordered) _
  have dry : step 0 = duration * uptake := by simp [step, quadraticSoilWithdrawal, quadraticRunoff]
  have full : step capacity = capacity - duration * (evaporation + drain * capacity) := by
    unfold step quadraticSoilWithdrawal quadraticRunoff
    rw [div_self positiveCapacity.ne']
    field_simp [positiveCapacity.ne'] <;> ring
  refine ⟨?_, ?_⟩
  · calc
      0 ≤ step 0 := by rw [dry]; exact mul_nonneg clock supply
      _ ≤ step stock := monotone ⟨le_rfl, positiveCapacity.le⟩ input input.1
  · calc
      step stock ≤ step capacity := monotone input ⟨positiveCapacity.le, le_rfl⟩ input.2
      _ ≤ capacity := by
        rw [full]
        exact sub_le_self _ (mul_nonneg clock (add_nonneg evaporates (mul_nonneg drains positiveCapacity.le)))

theorem weightedGap_triangle (weights x y z : Cell → ℝ) (nonnegative : ∀ cell, 0 ≤ weights cell) :
    weightedGap weights x z ≤ weightedGap weights x y + weightedGap weights y z := by
  simp only [weightedGap, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro cell _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (nonnegative cell)

/-- A same-opening temporal defect and an independently bounded projection
error accumulate without growth when the native comparison maps are nonexpansive. -/
theorem trace_gap (weights : Cell → ℝ) (exactTrace discreteTrace : ℕ → Cell → ℝ)
    (step : ℕ → (Cell → ℝ) → Cell → ℝ) (temporal projection : ℕ → ℝ) (n : ℕ)
    (nonnegative : ∀ cell, 0 ≤ weights cell)
    (stable : ∀ i < n, weightedGap weights (step i (exactTrace i)) (step i (discreteTrace i)) ≤
      weightedGap weights (exactTrace i) (discreteTrace i))
    (sameOpening : ∀ i < n, weightedGap weights (exactTrace (i + 1)) (step i (exactTrace i)) ≤ temporal i)
    (rounding : ∀ i < n, weightedGap weights (step i (discreteTrace i)) (discreteTrace (i + 1)) ≤ projection i) :
    weightedGap weights (exactTrace n) (discreteTrace n) ≤ weightedGap weights (exactTrace 0) (discreteTrace 0) +
      ∑ i ∈ Finset.range n, (temporal i + projection i) := by
  refine accumulated_defects (fun i => weightedGap weights (exactTrace i) (discreteTrace i))
    (fun i => temporal i + projection i) n ?_
  intro i hi
  dsimp only
  have first := weightedGap_triangle weights (exactTrace (i + 1)) (step i (exactTrace i))
    (discreteTrace (i + 1)) nonnegative
  have second := weightedGap_triangle weights (step i (exactTrace i)) (step i (discreteTrace i))
    (discreteTrace (i + 1)) nonnegative
  linarith only [first, second, stable i hi, sameOpening i hi, rounding i hi]

/-- A uniform quadratic local truncation bound gives first-order total
truncation on a fixed-duration nonuniform mesh. -/
theorem temporal_sum_le_max_step (temporal duration : ℕ → ℝ) (n : ℕ) {K H : ℝ}
    (constant : 0 ≤ K) (mesh : ∀ i < n, 0 ≤ duration i ∧ duration i ≤ H)
    (localBound : ∀ i < n, temporal i ≤ K * duration i ^ 2) :
    (∑ i ∈ Finset.range n, temporal i) ≤ K * H * ∑ i ∈ Finset.range n, duration i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i inside
  have hi := Finset.mem_range.mp inside
  obtain ⟨duration₀, durationH⟩ := mesh i hi
  calc
    _ ≤ K * duration i ^ 2 := localBound i hi
    _ ≤ K * (H * duration i) := mul_le_mul_of_nonneg_left
      (by simpa only [pow_two] using mul_le_mul_of_nonneg_right durationH duration₀) constant
    _ = _ := by ring

#print axioms Law.step_inventory
#print axioms Law.step_monotoneOn
#print axioms box_weighted_nonexpansive
#print axioms Law.step_gap_nonexpansive
#print axioms quadratic_soil_retention
#print axioms quadratic_soil_step_invariant
#print axioms trace_gap
#print axioms temporal_sum_le_max_step

end GeoLean.Numerics.NonlinearCompartmentStability
