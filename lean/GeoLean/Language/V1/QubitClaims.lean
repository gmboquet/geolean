import GeoLean.Scientific.QubitInstrument
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-! Bounded, pure source claims for ideal single-qubit experiments. The canonical
source encoding and evaluator share the same typed program. A per-input theorem
relates the original bytes to the predicate on that program's exact law. -/
namespace GeoLean.Language.V1.QubitClaims

open GeoLean.Qubit

inductive Initial where
  | bloch (state : BlochVector)
  | density (matrix : HermitianEntries)

structure Rotation where
  row0 : BlochVector
  row1 : BlochVector
  row2 : BlochVector

inductive Operation where
  | discard (axis : BlochVector)
  | select (plus : Bool) (axis : BlochVector)
  | rotate (rotation : Rotation)

inductive Scope where
  | unconditional | conditional | joint

structure Claim where
  moduleName : String
  name : String
  initial : Initial
  operations : List Operation
  observable : BlochVector
  plus : Bool
  scope : Scope
  asserted : ℚ

structure Finding where
  selectionProbability : ℚ
  outcomeProbability : ℚ
  claimProbability : ℚ
  deriving DecidableEq

private def quoted (s : String) : String := "\"" ++ s ++ "\""

private def array (values : List String) : String :=
  "[" ++ String.intercalate ", " values ++ "]"

private def decimal : Int → String
  | .ofNat n => toString n
  | .negSucc n => String.mk ('-' :: (toString n.succ).toList)

private def rational (q : ℚ) : String := quoted (decimal q.num ++ "/" ++ toString q.den)

private def vector (v : BlochVector) : String := array [rational v.x, rational v.y, rational v.z]

private def Initial.source : Initial → String
  | .bloch v => "bloch(" ++ vector v ++ ")"
  | .density m => "density(" ++ array [rational m.diagonal00, rational m.diagonal11,
      rational m.real01, rational m.imag01] ++ ")"

private def Operation.source : Operation → String
  | .discard axis => "discard(" ++ vector axis ++ ")"
  | .select plus axis => (if plus then "select_plus(" else "select_minus(") ++ vector axis ++ ")"
  | .rotate r => "rotate(" ++ array [vector r.row0, vector r.row1, vector r.row2] ++ ")"

private def Scope.source : Scope → String
  | .unconditional => "unconditional"
  | .conditional => "conditional"
  | .joint => "joint"

def Claim.source (c : Claim) : String :=
  "language \"1.0\";\nmodule " ++ c.moduleName ++ " version \"1\";\n\nclaim " ++ c.name ++
  " {\n  initial = " ++ c.initial.source ++ ";\n  operations = " ++
  array (c.operations.map Operation.source) ++ ";\n  observable = " ++ vector c.observable ++
  ";\n  outcome = " ++ quoted (if c.plus then "plus" else "minus") ++
  ";\n  scope = " ++ quoted c.scope.source ++ ";\n  equals = " ++ rational c.asserted ++ ";\n}\n"

private def identifierStart (c : Char) : Bool :=
  c == '_' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def identifier (qualified : Bool) : Bool → List Char → Bool
  | start, [] => !start
  | true, c :: rest => identifierStart c && identifier qualified false rest
  | false, c :: rest =>
    if qualified && c == '.' then identifier qualified true rest
    else (identifierStart c || ('0' ≤ c && c ≤ '9')) && identifier qualified false rest

private def Initial.toState (i : Initial) : Option BlochVector := do
  let state ← match i with
    | .bloch v => some v
    | .density m => if m.trace == 1 then some (ofDensity m) else none
  if state.normSq ≤ 1 then some state else none

def Initial.Represents : Initial → BlochVector → Prop
  | .bloch vector, state => state = vector
  | .density matrix, state => toDensity state = matrix ∧ matrix.trace = 1 ∧ matrix.NonnegativePrincipalMinors

theorem Initial.toState_sound {initial : Initial} {state : BlochVector} (accepted : initial.toState = some state) :
    state.Valid ∧ initial.Represents state := by
  cases initial with
  | bloch vector =>
    change (if vector.normSq ≤ 1 then some vector else none) = some state at accepted
    split at accepted
    · cases accepted
      exact ⟨by assumption, rfl⟩
    · cases accepted
  | density matrix =>
    unfold Initial.toState at accepted
    by_cases normalized : matrix.trace = 1
    · simp only [beq_iff_eq, normalized, if_true] at accepted
      change (if (ofDensity matrix).normSq ≤ 1 then some (ofDensity matrix) else none) = some state at accepted
      split at accepted
      · cases accepted
        have physical : (ofDensity matrix).Valid := by assumption
        have representation := normalized_entries_roundtrip matrix normalized
        refine ⟨physical, representation, normalized, ?_⟩
        rw [← representation]
        exact (density_principal_minors_iff (ofDensity matrix)).mpr physical
      · cases accepted
    · simp [normalized] at accepted

def Rotation.determinant (rotation : Rotation) : ℚ :=
  let a := rotation.row0
  let b := rotation.row1
  let c := rotation.row2
  a.x * (b.y * c.z - b.z * c.y) - a.y * (b.x * c.z - b.z * c.x) +
    a.z * (b.x * c.y - b.y * c.x)

def Rotation.Valid (rotation : Rotation) : Prop :=
  rotation.row0.UnitAxis ∧ rotation.row1.UnitAxis ∧ rotation.row2.UnitAxis ∧
    rotation.row0.dot rotation.row1 = 0 ∧ rotation.row0.dot rotation.row2 = 0 ∧
    rotation.row1.dot rotation.row2 = 0 ∧ rotation.determinant = 1

instance (rotation : Rotation) : Decidable rotation.Valid := by
  unfold Rotation.Valid BlochVector.UnitAxis
  infer_instance

def Rotation.transform (rotation : Rotation) (state : BlochVector) : BlochVector :=
  ⟨rotation.row0.dot state, rotation.row1.dot state, rotation.row2.dot state⟩

private def coordinates (state : BlochVector) : Fin 3 → ℚ := ![state.x, state.y, state.z]

private theorem coordinates_dot (first second : BlochVector) :
    dotProduct (coordinates first) (coordinates second) = first.dot second := by
  simp only [dotProduct, Fin.sum_univ_three]
  rfl

private def Rotation.rows (rotation : Rotation) : Fin 3 → BlochVector :=
  ![rotation.row0, rotation.row1, rotation.row2]

private def Rotation.matrix (rotation : Rotation) : Matrix (Fin 3) (Fin 3) ℚ :=
  fun i => coordinates (rotation.rows i)

private theorem Rotation.rows_orthonormal {rotation : Rotation} (valid : rotation.Valid) :
    rotation.matrix * rotation.matrix.transpose = 1 := by
  ext i j
  change dotProduct (coordinates (rotation.rows i)) (coordinates (rotation.rows j)) =
    (1 : Matrix (Fin 3) (Fin 3) ℚ) i j
  rw [coordinates_dot]
  rcases valid with ⟨first, second, third, firstSecond, firstThird, secondThird, _⟩
  unfold BlochVector.UnitAxis BlochVector.normSq at first second third
  fin_cases i <;> fin_cases j <;>
    simp [Rotation.rows, BlochVector.dot, mul_comm] at * <;> assumption

private theorem Rotation.transformed_coordinates (rotation : Rotation) (state : BlochVector) :
    coordinates (rotation.transform state) = rotation.matrix.mulVec (coordinates state) := by
  funext component
  change coordinates (rotation.transform state) component =
    dotProduct (coordinates (rotation.rows component)) (coordinates state)
  rw [coordinates_dot]
  fin_cases component <;> rfl

theorem Rotation.transform_norm {rotation : Rotation} (valid : rotation.Valid) (state : BlochVector) :
    (rotation.transform state).normSq = state.normSq := by
  have orthogonal := Matrix.mul_eq_one_comm.mp (rotation.rows_orthonormal valid)
  unfold BlochVector.normSq
  rw [← coordinates_dot, rotation.transformed_coordinates, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, orthogonal, Matrix.one_mulVec, coordinates_dot]

private def Rotation.apply (rotation : Rotation) (state : BlochVector) : Option BlochVector :=
  if rotation.Valid then some (rotation.transform state) else none

def bornProbability (plus : Bool) (state axis : BlochVector) : ℚ :=
  if plus then plusProbability state axis else minusProbability state axis

/-- State and surviving mass along one deterministic ordered ideal path. -/
structure Run where
  state : BlochVector
  selectionProbability : ℚ := 1
  selected : Bool := false

private def Run.step (run : Run) : Operation → Option Run
  | .discard axis => do
    guard (axis.normSq == 1)
    return {run with state := unconditionalState run.state axis}
  | .select plus axis => do
    guard (axis.normSq == 1)
    let state ← conditionalState plus run.state axis
    return ⟨state, run.selectionProbability * bornProbability plus run.state axis, true⟩
  | .rotate rotation => do
    let state ← rotation.apply run.state
    return {run with state := state}

theorem born_bounds (plus : Bool) {state axis : BlochVector} (valid : state.Valid) (unit : axis.UnitAxis) :
    0 ≤ bornProbability plus state axis ∧ bornProbability plus state axis ≤ 1 := by
  obtain ⟨plus_nonnegative, minus_nonnegative, total⟩ := probability_law state axis valid unit
  cases plus
  · exact ⟨minus_nonnegative, by change minusProbability state axis ≤ 1; linarith⟩
  · exact ⟨plus_nonnegative, by change plusProbability state axis ≤ 1; linarith⟩

theorem born_complement (plus : Bool) (state axis : BlochVector) :
    bornProbability (!plus) state axis = 1 - bornProbability plus state axis := by
  cases plus <;> simp [bornProbability, minusProbability]

private theorem positive_conditioning {plus : Bool} {state axis next : BlochVector}
    (valid : state.Valid) (unit : axis.UnitAxis)
    (accepted : conditionalState plus state axis = some next) : 0 < bornProbability plus state axis := by
  have nonnegative := (born_bounds plus valid unit).1
  have nonzero : bornProbability plus state axis ≠ 0 := by
    intro zero
    cases plus <;> simp [conditionalState, bornProbability] at zero accepted
    all_goals simp [zero] at accepted
  exact lt_of_le_of_ne nonnegative (Ne.symm nonzero)

inductive Run.Step (before : Run) : Operation → Run → Prop where
  | discard (axis : BlochVector) (unit : axis.UnitAxis) :
    Step before (.discard axis) {before with state := unconditionalState before.state axis}
  | select (plus : Bool) (axis next : BlochVector) (unit : axis.UnitAxis)
      (supported : conditionalState plus before.state axis = some next) :
    Step before (.select plus axis) ⟨next, before.selectionProbability * bornProbability plus before.state axis, true⟩
  | rotate (rotation : Rotation) (proper : rotation.Valid) :
    Step before (.rotate rotation) {before with state := rotation.transform before.state}

theorem Run.step_sound {before after : Run} {operation : Operation}
    (accepted : before.step operation = some after) : before.Step operation after := by
  cases operation with
  | discard axis =>
    unfold Run.step at accepted
    by_cases unit : axis.UnitAxis
    · have exactAxis : axis.normSq = 1 := unit
      simp [guard, exactAxis] at accepted
      subst after
      exact .discard axis unit
    · have rejected : ¬ axis.normSq = 1 := unit
      simp [guard, rejected] at accepted
  | select plus axis =>
    unfold Run.step at accepted
    by_cases unit : axis.UnitAxis
    · have exactAxis : axis.normSq = 1 := unit
      simp [guard, exactAxis, Option.bind_eq_some_iff] at accepted
      obtain ⟨next, supported, exactStep⟩ := accepted
      subst after
      exact .select plus axis next unit supported
    · have rejected : ¬ axis.normSq = 1 := unit
      simp [guard, rejected] at accepted
  | rotate rotation =>
    unfold Run.step Rotation.apply at accepted
    by_cases proper : rotation.Valid
    · simp [proper] at accepted
      subst after
      exact .rotate rotation proper
    · simp [proper] at accepted

def Run.Valid (run : Run) : Prop :=
  run.state.Valid ∧ 0 < run.selectionProbability ∧ run.selectionProbability ≤ 1 ∧
    (run.selected = false → run.selectionProbability = 1)

theorem Run.Step.preserves_validity {before after : Run} {operation : Operation}
    (step : before.Step operation after) (valid : before.Valid) : after.Valid := by
  rcases valid with ⟨state, positive, bounded, unconditioned⟩
  cases step with
  | discard axis unit => exact ⟨unconditional_valid before.state axis state unit, positive, bounded, unconditioned⟩
  | select plus axis next unit supported =>
    have event := positive_conditioning state unit supported
    have mass := (born_bounds plus state unit).2
    refine ⟨conditional_valid plus before.state axis next unit supported, mul_pos positive event, ?_, by simp⟩
    exact (mul_le_mul_of_nonneg_left mass positive.le).trans (by simpa using bounded)
  | rotate rotation proper =>
    have preserved := rotation.transform_norm proper before.state
    refine ⟨?_, positive, bounded, unconditioned⟩
    change (rotation.transform before.state).normSq ≤ 1
    rw [preserved]
    exact state

inductive Run.Trace : Run → List Operation → Run → Prop where
  | done (run : Run) : Trace run [] run
  | next {before middle after : Run} {operation : Operation} {rest : List Operation}
      (step : before.Step operation middle) (continuation : Trace middle rest after) :
    Trace before (operation :: rest) after

theorem Run.Trace.of_fold {before after : Run} {operations : List Operation}
    (accepted : operations.foldlM Run.step before = some after) : Run.Trace before operations after := by
  induction operations generalizing before with
  | nil =>
    change some before = some after at accepted
    cases accepted
    exact .done _
  | cons operation rest ih =>
    change (before.step operation >>= rest.foldlM Run.step) = some after at accepted
    obtain ⟨middle, next, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    exact .next (Run.step_sound next) (ih remaining)

theorem Run.Trace.preserves_validity {before after : Run} {operations : List Operation}
    (trace : before.Trace operations after) (valid : before.Valid) : after.Valid := by
  induction trace with
  | done => exact valid
  | next step _ ih => exact ih (step.preserves_validity valid)

private def Scope.probability (scope : Scope) (run : Run) (born : ℚ) : Option ℚ :=
  match scope with
  | .unconditional => if run.selected then none else some born
  | .conditional => if run.selected then some born else none
  | .joint => if run.selected then some (born * run.selectionProbability) else none

def Scope.Holds (scope : Scope) (run : Run) (born asserted : ℚ) : Prop :=
  match scope with
  | .unconditional => run.selected = false ∧ asserted = born
  | .conditional => run.selected = true ∧ asserted = born
  | .joint => run.selected = true ∧ asserted = born * run.selectionProbability

theorem Scope.probability_sound {scope : Scope} {run : Run} {born asserted : ℚ}
    (accepted : scope.probability run born = some asserted) : scope.Holds run born asserted := by
  cases scope <;> cases selected : run.selected <;>
    simp [Scope.probability, Scope.Holds, selected, eq_comm] at accepted ⊢ <;> assumption

def Claim.evaluate (c : Claim) : Option Finding := do
  guard (identifier true true c.moduleName.toList && identifier false true c.name.toList &&
    c.operations.length ≤ 8 && c.observable.normSq == 1)
  let state ← c.initial.toState
  let run ← c.operations.foldlM Run.step {state := state}
  let p := bornProbability c.plus run.state c.observable
  let reported ← c.scope.probability run p
  return ⟨run.selectionProbability, p, reported⟩

def Claim.proves (c : Claim) (original : List UInt8) (finding : Finding) : Prop :=
  c.source.toUTF8.data.toList = original ∧ c.evaluate = some finding ∧
    finding.claimProbability = c.asserted

theorem Claim.evaluated_ideal_trace {claim : Claim} {finding : Finding}
    (accepted : claim.evaluate = some finding) :
    ∃ initial : BlochVector, ∃ run : Run,
      initial.Valid ∧ claim.initial.Represents initial ∧
      (Run.mk initial 1 false).Trace claim.operations run ∧ run.Valid ∧ claim.observable.UnitAxis ∧
      finding.selectionProbability = run.selectionProbability ∧
      finding.outcomeProbability = bornProbability claim.plus run.state claim.observable ∧
      claim.scope.Holds run finding.outcomeProbability finding.claimProbability := by
  by_cases allowed : ((identifier true true claim.moduleName.data = true ∧
      identifier false true claim.name.data = true) ∧ claim.operations.length ≤ 8) ∧ claim.observable.normSq = 1
  · have observable : claim.observable.UnitAxis := allowed.2
    simp [Claim.evaluate, guard, allowed, Option.bind_eq_some_iff] at accepted
    obtain ⟨initial, prepared, run, executed, reported, exactScope, final⟩ := accepted
    have initialMeaning := Initial.toState_sound prepared
    have trace := Run.Trace.of_fold executed
    have valid := trace.preserves_validity ⟨initialMeaning.1, by norm_num, le_rfl, fun _ => rfl⟩
    cases final
    exact ⟨initial, run, initialMeaning.1, initialMeaning.2, trace, valid, observable, rfl, rfl,
      Scope.probability_sound exactScope⟩
  · simp [Claim.evaluate, guard, allowed] at accepted

theorem Claim.admitted_probabilities {claim : Claim} {finding : Finding}
    (accepted : claim.evaluate = some finding) :
    0 < finding.selectionProbability ∧ finding.selectionProbability ≤ 1 ∧
      0 ≤ finding.outcomeProbability ∧ finding.outcomeProbability ≤ 1 ∧
      0 ≤ finding.claimProbability ∧ finding.claimProbability ≤ 1 := by
  obtain ⟨_, run, _, _, _, valid, axis, mass, outcome, outcomeScope⟩ :=
    claim.evaluated_ideal_trace accepted
  have born : 0 ≤ finding.outcomeProbability ∧ finding.outcomeProbability ≤ 1 := by
    rw [outcome]
    exact born_bounds claim.plus valid.1 axis
  refine ⟨mass.symm ▸ valid.2.1, mass.symm ▸ valid.2.2.1, born.1, born.2, ?_⟩
  cases selected : claim.scope <;> simp only [selected, Scope.Holds] at outcomeScope
  · exact outcomeScope.2.symm ▸ born
  · exact outcomeScope.2.symm ▸ born
  · rw [outcomeScope.2]
    exact ⟨mul_nonneg born.1 valid.2.1.le,
      (mul_le_mul_of_nonneg_right born.2 valid.2.1.le).trans (by simpa using valid.2.2.1)⟩

#print axioms Initial.toState_sound
#print axioms Rotation.transform_norm
#print axioms born_complement
#print axioms Run.Trace.of_fold
#print axioms Run.Trace.preserves_validity
#print axioms Claim.evaluated_ideal_trace
#print axioms Claim.admitted_probabilities

end GeoLean.Language.V1.QubitClaims
