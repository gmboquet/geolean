import GeoLean.OneStrata.R01.FusionExponential

/-! Exact rational guards for captured global logs, normalized fused logs and
emitted probabilities. Masked bins contribute zero to the shared denominator. -/
namespace GeoLean.OneStrata.R01.FusionProbabilities

open GeoLean.OneStrata.R01.FusionExponential

/-- Invert two exponential comparisons to enclose a logarithm. -/
def checkLog (reported allowance : ℚ) (target : Band) : Option Unit := do
  guard (0 ≤ allowance)
  let left ← expBand (reported - allowance)
  let right ← expBand (reported + allowance)
  guard (left.upper ≤ target.lower ∧ target.upper ≤ right.lower)

theorem checkLog_sound {reported allowance : ℚ} {target : Band} {actual : ℝ}
    (positive : 0 < actual) (enclosed : Encloses target actual)
    (accepted : checkLog reported allowance target = some ()) :
    (reported : ℝ) - (allowance : ℝ) ≤ Real.log actual ∧ Real.log actual ≤ (reported : ℝ) + (allowance : ℝ) := by
  unfold checkLog at accepted
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨left, lower, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨right, upper, endCheck⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨leftGuard, rightGuard⟩ := (Option.guard_eq_some' ()).mp endCheck
  have leftCast : (left.upper : ℝ) ≤ (target.lower : ℝ) := by exact_mod_cast leftGuard
  have rightCast : (target.upper : ℝ) ≤ (right.lower : ℝ) := by exact_mod_cast rightGuard
  have leftBound := ((expBand_sound lower).2.2.trans leftCast).trans enclosed.2.1
  have rightBound := (enclosed.2.2.trans rightCast).trans (expBand_sound upper).2.1
  have forward := Real.log_le_log (Real.exp_pos _) leftBound
  have backward := Real.log_le_log positive rightBound
  simpa only [Real.log_exp, Rat.cast_sub, Rat.cast_add] using And.intro forward backward

def checkEmitted (reportedLog reportedProbability allowance : ℚ) : Option Unit := do
  guard (0 ≤ reportedProbability ∧ reportedProbability ≤ 1 ∧ 0 ≤ allowance)
  let expected ← expBand reportedLog
  guard (reportedProbability - allowance ≤ expected.lower ∧ expected.upper ≤ reportedProbability + allowance)

theorem checkEmitted_sound {reportedLog reportedProbability allowance : ℚ}
    (accepted : checkEmitted reportedLog reportedProbability allowance = some ()) :
    (reportedProbability : ℝ) - (allowance : ℝ) ≤ Real.exp (reportedLog : ℝ) ∧
      Real.exp (reportedLog : ℝ) ≤ (reportedProbability : ℝ) + (allowance : ℝ) := by
  unfold checkEmitted at accepted
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, computed, endCheck⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨lower, upper⟩ := (Option.guard_eq_some' ()).mp endCheck
  have lowerCast : ((reportedProbability - allowance : ℚ) : ℝ) ≤ (bounds.lower : ℝ) := by exact_mod_cast lower
  have upperCast : (bounds.upper : ℝ) ≤ ((reportedProbability + allowance : ℚ) : ℝ) := by exact_mod_cast upper
  have valid := expBand_sound computed
  simpa only [Rat.cast_sub, Rat.cast_add] using And.intro (lowerCast.trans valid.2.1) (valid.2.2.trans upperCast)

private def exact (value : ℚ) : Band := ⟨value, value⟩

def checkGlobalLog (floor : ℚ) (reported : Option ℚ) (allowance : ℚ) : Option Unit := do
  guard (0 ≤ allowance ∧ floor ≤ 1)
  if floor = 0 then
    guard (reported = none)
  else
    guard (0 < floor)
    let some log := reported | none
    checkLog log allowance (exact floor)

theorem checkGlobalLog_sound {floor log allowance : ℚ} (positive : 0 < floor)
    (accepted : checkGlobalLog floor (some log) allowance = some ()) :
    (log : ℝ) - (allowance : ℝ) ≤ Real.log (floor : ℝ) ∧
      Real.log (floor : ℝ) ≤ (log : ℝ) + (allowance : ℝ) := by
  unfold checkGlobalLog at accepted
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
  rw [if_neg positive.ne'] at checked
  obtain ⟨_, _, admitted⟩ := Option.bind_eq_some_iff.mp checked
  have castPositive : (0 : ℝ) < (floor : ℝ) := by exact_mod_cast positive
  apply checkLog_sound castPositive _ admitted
  exact ⟨castPositive.le, le_rfl, le_rfl⟩

def Band.add (left right : Band) : Band :=
  ⟨left.lower + right.lower, left.upper + right.upper⟩

theorem Band.add_sound {left right : Band} {a b : ℝ}
    (lhs : Encloses left a) (rhs : Encloses right b) : Encloses (Band.add left right) (a + b) := by
  simp only [Encloses, Band.add, Rat.cast_add]
  exact ⟨add_nonneg lhs.1 rhs.1, add_le_add lhs.2.1 rhs.2.1, add_le_add lhs.2.2 rhs.2.2⟩

def ratio (numerator denominator : Band) : Band :=
  ⟨numerator.lower / denominator.upper, numerator.upper / denominator.lower⟩

theorem ratio_sound {numerator denominator : Band} {n d : ℝ}
    (num : Encloses numerator n) (den : Encloses denominator d) (positive : 0 < denominator.lower) :
    Encloses (ratio numerator denominator) (n / d) := by
  have lowerPos : 0 < (denominator.lower : ℝ) := by exact_mod_cast positive
  have truePos : 0 < d := lowerPos.trans_le den.2.1
  have upperPos : 0 < (denominator.upper : ℝ) := truePos.trans_le den.2.2
  have nNonnegative := num.1.trans num.2.1
  simp only [ratio, Encloses, Rat.cast_div]
  refine ⟨div_nonneg num.1 upperPos.le, ?_, ?_⟩
  · exact (div_le_div_of_nonneg_left num.1 truePos den.2.2).trans
      (div_le_div_of_nonneg_right num.2.1 truePos.le)
  · exact (div_le_div_of_nonneg_right num.2.2 truePos.le).trans
      (div_le_div_of_nonneg_left (nNonnegative.trans num.2.2) lowerPos den.2.1)

structure Cell where
  logit : Option ℚ
  normalizedLog : Option ℚ
  probability : ℚ
  deriving DecidableEq, Repr

noncomputable def exactWeight (pivot : ℚ) : Option ℚ → ℝ
  | none => 0
  | some value => Real.exp ((value : ℝ) - (pivot : ℝ))

private def weightBand (pivot : ℚ) : Option ℚ → Option Band
  | none => some (exact 0)
  | some value => expBand (value - pivot)

private theorem weightBand_sound {pivot : ℚ} {input : Option ℚ} {bounds : Band}
    (checked : weightBand pivot input = some bounds) : Encloses bounds (exactWeight pivot input) := by
  cases input with
  | none =>
    cases Option.some.inj checked
    norm_num [Encloses, exact, exactWeight]
  | some value =>
    simpa only [exactWeight, Rat.cast_sub] using expBand_sound checked

private def weightTotal (bounds : List Band) : Band :=
  bounds.foldr Band.add (exact 0)

private theorem weightTotal_sound {pivot : ℚ} {logits : List (Option ℚ)} {bounds : List Band}
    (checked : logits.mapM (weightBand pivot) = some bounds) :
    Encloses (weightTotal bounds) ((logits.map (exactWeight pivot)).sum) := by
  induction logits generalizing bounds with
  | nil =>
    cases Option.some.inj checked
    norm_num [Encloses, exact, weightTotal]
  | cons first rest ih =>
    rw [List.mapM_cons] at checked
    obtain ⟨head, admittedHead, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨tail, admittedTail, actual⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj actual
    exact Band.add_sound (weightBand_sound admittedHead) (ih admittedTail)

def checkCell (total : Band) (allowanceLog allowanceProbability : ℚ) (cell : Cell) (weight : Band) : Option Unit := do
  if cell.logit.isNone then
    guard (cell.normalizedLog = none ∧ cell.probability = 0)
  else
    let some reported := cell.normalizedLog | none
    checkLog reported allowanceLog (ratio weight total)
    checkEmitted reported cell.probability allowanceProbability

/-- The claimed log corresponds to the true stabilized row normalization, and
the recorded probability corresponds to the represented normalized log. -/
def CellSound (pivot allowanceLog allowanceProbability : ℚ) (denominator : ℝ) (cell : Cell) : Prop :=
  match cell.logit with
  | none => cell.normalizedLog = none ∧ cell.probability = 0
  | some value => ∃ reported : ℚ, cell.normalizedLog = some reported ∧
      ((reported : ℝ) - (allowanceLog : ℝ) ≤ Real.log (exactWeight pivot (some value) / denominator) ∧
        Real.log (exactWeight pivot (some value) / denominator) ≤ (reported : ℝ) + (allowanceLog : ℝ)) ∧
      ((cell.probability : ℝ) - (allowanceProbability : ℝ) ≤ Real.exp (reported : ℝ) ∧
        Real.exp (reported : ℝ) ≤ (cell.probability : ℝ) + (allowanceProbability : ℝ))

private theorem checkCell_sound {pivot allowanceLog allowanceProbability : ℚ}
    {denominator : ℝ} {total weight : Band} {cell : Cell}
    (totalEnclosed : Encloses total denominator) (positive : 0 < total.lower)
    (cellEnclosed : Encloses weight (exactWeight pivot cell.logit))
    (accepted : checkCell total allowanceLog allowanceProbability cell weight = some ()) :
    CellSound pivot allowanceLog allowanceProbability denominator cell := by
  cases cell with
  | mk logit log probability =>
    cases logit with
    | none =>
      change log = none ∧ probability = 0
      exact (Option.guard_eq_some' ()).mp accepted
    | some value =>
      cases log with
      | none => contradiction
      | some reported =>
        obtain ⟨_, logChecked, probabilityChecked⟩ := Option.bind_eq_some_iff.mp accepted
        have lowerPositive : (0 : ℝ) < (total.lower : ℝ) := by exact_mod_cast positive
        have denominatorPositive := lowerPositive.trans_le totalEnclosed.2.1
        have ratioPositive : 0 < exactWeight pivot (some value) / denominator :=
          div_pos (Real.exp_pos _) denominatorPositive
        exact ⟨reported, rfl, checkLog_sound ratioPositive
          (ratio_sound cellEnclosed totalEnclosed positive) logChecked, checkEmitted_sound probabilityChecked⟩

private def checkCells (total : Band) (allowanceLog allowanceProbability : ℚ) :
    List Cell → List Band → Option Unit
  | [], [] => some ()
  | cell :: cells, weight :: weights => do
    checkCell total allowanceLog allowanceProbability cell weight
    checkCells total allowanceLog allowanceProbability cells weights
  | _, _ => none

private theorem checkCells_sound {pivot allowanceLog allowanceProbability : ℚ}
    {denominator : ℝ} {total : Band} {cells : List Cell} {weights : List Band}
    (totalEnclosed : Encloses total denominator) (positive : 0 < total.lower)
    (measured : (cells.map Cell.logit).mapM (weightBand pivot) = some weights)
    (accepted : checkCells total allowanceLog allowanceProbability cells weights = some ()) :
    ∀ cell ∈ cells, CellSound pivot allowanceLog allowanceProbability denominator cell := by
  induction cells generalizing weights with
  | nil => simp
  | cons first rest ih =>
    rw [List.map_cons, List.mapM_cons] at measured
    obtain ⟨head, headChecked, restMeasured⟩ := Option.bind_eq_some_iff.mp measured
    obtain ⟨tail, tailChecked, actual⟩ := Option.bind_eq_some_iff.mp restMeasured
    cases Option.some.inj actual
    obtain ⟨_, firstChecked, followingChecked⟩ := Option.bind_eq_some_iff.mp accepted
    intro cell member
    rcases List.mem_cons.mp member with equal | following
    · subst cell
      exact checkCell_sound totalEnclosed positive (weightBand_sound headChecked) firstChecked
    · exact ih tailChecked followingChecked cell following

def checkRow (pivot allowanceLog allowanceProbability : ℚ) (cells : List Cell) : Option Unit := do
  guard (0 ≤ allowanceLog ∧ 0 ≤ allowanceProbability)
  let weights ← (cells.map Cell.logit).mapM (weightBand pivot)
  let total := weightTotal weights
  guard (0 < total.lower)
  checkCells total allowanceLog allowanceProbability cells weights

theorem checkRow_sound {pivot allowanceLog allowanceProbability : ℚ} {cells : List Cell}
    (accepted : checkRow pivot allowanceLog allowanceProbability cells = some ()) :
    let denominator := (cells.map fun cell => exactWeight pivot cell.logit).sum
    0 < denominator ∧ ∀ cell ∈ cells, CellSound pivot allowanceLog allowanceProbability denominator cell := by
  unfold checkRow at accepted
  obtain ⟨_, _, weightsChecked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨weights, measured, rowChecked⟩ := Option.bind_eq_some_iff.mp weightsChecked
  obtain ⟨_, positive, cellsChecked⟩ := Option.bind_eq_some_iff.mp rowChecked
  have totalEnclosed : Encloses (weightTotal weights) ((cells.map fun cell => exactWeight pivot cell.logit).sum) := by
    simpa only [List.map_map, Function.comp_apply] using weightTotal_sound measured
  have lowerPositive := (Option.guard_eq_some' ()).mp positive
  have castPositive : (0 : ℝ) < ((weightTotal weights).lower : ℝ) := by exact_mod_cast lowerPositive
  exact ⟨castPositive.trans_le totalEnclosed.2.1, checkCells_sound totalEnclosed lowerPositive measured cellsChecked⟩

#print axioms checkLog_sound
#print axioms checkEmitted_sound
#print axioms checkGlobalLog_sound
#print axioms ratio_sound
#print axioms checkRow_sound

end GeoLean.OneStrata.R01.FusionProbabilities
