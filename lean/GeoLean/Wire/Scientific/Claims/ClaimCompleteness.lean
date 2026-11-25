import GeoLean.Wire.Scientific.Claims.ClaimSyntax
import GeoLean.Wire.Fields
import GeoLean.Wire.GrammarCompleteness

namespace GeoLean.Scientific.Claims
open GeoLean.Wire GeoLean.Scientific.Objects

theorem decodeSymbol_complete (s : Symbol) : decodeSymbol s.name = some s := by cases s <;> decide
theorem decodeArgument_complete (a : Argument) (valid : ArgumentValid a) : decodeArgument (argumentValue a) = some a := by
  apply Graph.checkedDecode_complete _ rfl valid
  cases a with
  | object r =>
    change (Argument.object <$> Graph.decodeRef (Graph.refValue r)) = some (.object r)
    rw [Graph.decodeRef_complete r valid]
    rfl
  | term input => rfl

private theorem mapM_encoded {α β} (encode : α → β) (decode : β → Option α) (xs : List α)
    (complete : ∀ x ∈ xs,decode (encode x) = some x) : (xs.map encode).mapM decode = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head := complete x (by simp)
    have tail := ih (fun x hx => complete x (by simp [hx]))
    simp only [List.map_cons,List.mapM_cons,head,tail]
    rfl

def RawProposition.height : RawProposition → Nat
  | .truth | .falsity | .atom _ _ => 0
  | .conjunction items | .disjunction items =>
    (items.attach.map (fun p => p.val.height)).foldr max 0 + 1
  | .implication a b => max a.height b.height + 1
  | .universal _ body | .existential _ body => body.height + 1
termination_by p => sizeOf p
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem p.property; omega)

private theorem member_le_maximum {xs : List Nat} {n : Nat} (member : n ∈ xs) : n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with rfl | rest
    · exact Nat.le_max_left _ _
    · exact (ih rest).trans (Nat.le_max_right _ _)

theorem child_height {items : List RawProposition} {p : RawProposition} (member : p ∈ items) :
    p.height ≤ (items.attach.map (fun p => p.val.height)).foldr max 0 :=
  member_le_maximum (List.mem_map.mpr ⟨⟨p,member⟩,List.mem_attach _ _,rfl⟩)

theorem extractProposition_complete (p : RawProposition) (valid : rawValid p = true) (fuel : Nat)
    (enough : p.height < fuel) : extractProposition fuel (propositionValue p) = some p := by
  induction fuel generalizing p with
  | zero => omega
  | succ fuel ih =>
    cases p with
    | truth | falsity => simp only [propositionValue,extractProposition]
    | atom symbol args =>
      have allowed : SignatureValid symbol args := of_decide_eq_true (by simpa only [rawValid] using valid)
      have decoded := mapM_encoded argumentValue decodeArgument args
        (fun arg member => decodeArgument_complete arg (allowed.2.2.2 arg member))
      simp [propositionValue,extractProposition,decodeSymbol_complete,decoded,allowed]
    | conjunction items | disjunction items =>
      have allValid : items.all rawValid = true :=
        (Bool.and_eq_true_iff.mp (by simpa only [rawValid,rawItemsValid_eq] using valid)).2
      have children : ∀ p ∈ items,extractProposition fuel (propositionValue p) = some p := by
        intro p member
        have good : rawValid p = true := (List.all_eq_true.mp allValid) p member
        have bound := child_height member
        apply ih p good
        simp only [RawProposition.height] at enough
        omega
      have decoded := mapM_encoded propositionValue (extractProposition fuel) items children
      simp only [propositionValue,propositionValues_eq,extractProposition,decoded]
      rfl
    | implication a b =>
      obtain ⟨va,vb⟩ := Bool.and_eq_true_iff.mp (by simpa only [rawValid] using valid)
      simp only [RawProposition.height] at enough
      have da := ih a va (by omega)
      have db := ih b vb (by omega)
      simp only [propositionValue,extractProposition,da,db]
      rfl
    | universal binder body | existential binder body =>
      obtain ⟨vb,vbody⟩ := Bool.and_eq_true_iff.mp (by simpa only [rawValid] using valid)
      have allowed : BinderValid binder := of_decide_eq_true vb
      have db := decodeBinder_complete binder allowed
      have dbody := ih body vbody (by simp only [RawProposition.height] at enough; omega)
      simp only [propositionValue,extractProposition,db,dbody]
      rfl

theorem decodeProposition_complete (p : RawProposition) (valid : rawValid p = true) (fuel : Nat)
    (enough : p.height < fuel) : decodeProposition fuel (propositionValue p) = some p :=
  Graph.checkedDecode_complete (extractProposition_complete p valid fuel enough) rfl valid

private theorem mapM_same_inputs {α β : Type} (encode : α → β) (decode : β → Option α)
    (items : List α) (accepted : (items.map encode).mapM decode = some items) :
    ∀ item ∈ items, decode (encode item) = some item := by
  induction items with
  | nil => simp
  | cons head rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at accepted
    intro item member
    rcases List.mem_cons.mp member with rfl | tail
    · exact accepted.1
    · exact ih (by simpa using accepted.2) item tail

theorem foldrMaximum_lt {values : List Nat} {fuel : Nat} (positive : 0 < fuel)
    (bounded : ∀ height ∈ values, height < fuel) : values.foldr max 0 < fuel := by
  induction values with
  | nil => exact positive
  | cons head tail ih =>
    exact max_lt (bounded head (by simp)) (ih (fun height member => bounded height (by simp [member])))

theorem extractProposition_height (p : RawProposition) (fuel : Nat)
    (valid : rawValid p = true) (accepted : extractProposition fuel (propositionValue p) = some p) :
    p.height < fuel := by
  induction fuel generalizing p with
  | zero => simp [extractProposition] at accepted
  | succ fuel ih =>
    cases p with
    | truth | falsity | atom => simp [RawProposition.height]
    | conjunction items | disjunction items =>
      have checked : (items.map propositionValue).mapM (extractProposition fuel) = some items := by
        simpa [propositionValue, propositionValues_eq, extractProposition, Option.map_eq_some_iff] using accepted
      have validItems : (decide (2 ≤ items.length) && items.all rawValid) = true := by
        simpa only [rawValid, rawItemsValid_eq] using valid
      obtain ⟨arity, every⟩ := Bool.and_eq_true_iff.mp validItems
      have childHeight (p : RawProposition) (member : p ∈ items) : p.height < fuel :=
        ih p (List.all_eq_true.mp every p member)
          (mapM_same_inputs propositionValue (extractProposition fuel) items checked p member)
      have positive : 0 < fuel := by
        cases items with
        | nil => simp at arity
        | cons first rest => exact Nat.zero_lt_of_lt (childHeight first (by simp))
      have maximum : (items.attach.map (fun p => p.val.height)).foldr max 0 < fuel := by
        apply foldrMaximum_lt positive
        intro height member
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
        exact childHeight p.val p.property
      simpa [RawProposition.height] using Nat.succ_lt_succ maximum
    | implication a b =>
      have both : rawValid a = true ∧ rawValid b = true := by
        simpa only [rawValid, Bool.and_eq_true] using valid
      simp [propositionValue, extractProposition, Option.bind_eq_some_iff] at accepted
      simpa [RawProposition.height] using Nat.succ_lt_succ
        (max_lt (ih a both.1 accepted.1) (ih b both.2 accepted.2))
    | universal binder body | existential binder body =>
      have both : decide (BinderValid binder) = true ∧ rawValid body = true := by
        simpa only [rawValid, Bool.and_eq_true] using valid
      have binderValid := of_decide_eq_true both.1
      have bodyRead : extractProposition fuel (propositionValue body) = some body := by
        simpa [propositionValue, extractProposition, decodeBinder_complete binder binderValid,
          Option.map_eq_some_iff, Option.bind_eq_some_iff] using accepted
      simpa [RawProposition.height] using Nat.succ_lt_succ (ih body both.2 bodyRead)

/-- A valid proposition decodes at precisely the strict upper bounds on its syntax height. -/
theorem decodeProposition_exact {fuel input p} :
    decodeProposition fuel input = some p ↔
      input = propositionValue p ∧ rawValid p = true ∧ p.height < fuel := by
  constructor
  · intro accepted
    obtain ⟨extracted, source, valid⟩ := Graph.checkedDecode_exact.mp accepted
    exact ⟨source, valid, extractProposition_height p fuel valid (source ▸ extracted)⟩
  · rintro ⟨rfl, valid, enough⟩
    exact decodeProposition_complete p valid fuel enough

/-- Statement decoding preserves the exact context and proposition, with a
    sufficient fuel bound for the proposition's original syntax. -/
theorem decodeStatement_exact {fuel input s} :
    decodeStatement fuel input = some s ↔
      input = statementValue s ∧ StatementValid s ∧ s.proposition.height < fuel := by
  cases s with
  | mk context proposition =>
    constructor
    · intro accepted
      obtain ⟨extracted, source, valid⟩ := Graph.checkedDecode_exact.mp accepted
      rw [source] at extracted
      have contextRead := decodeContext_complete context valid.1
      have propositionRead : decodeProposition fuel (propositionValue proposition) = some proposition := by
        simpa [statementValue, extractStatement, contextRead, Option.bind_eq_some_iff] using extracted
      exact ⟨source, valid, (decodeProposition_exact.mp propositionRead).2.2⟩
    · rintro ⟨rfl, valid, enough⟩
      have contextRead := decodeContext_complete context valid.1
      have propositionRead := decodeProposition_complete proposition valid.2 fuel enough
      apply Graph.checkedDecode_complete _ rfl valid
      simp [statementValue, extractStatement, contextRead, propositionRead]

/-- Byte admission spells the exact statement and checks both resource bounds. -/
theorem decodeStatementBytes_exact {fuel bytes limits statement} :
    Fields.decodeBytes (decodeStatement fuel) bytes limits = some statement ↔
      Grammar.ByteDocument bytes (statementValue statement) ∧
      Grammar.Admissible limits bytes (statementValue statement) ∧
      StatementValid statement ∧ statement.proposition.height < fuel := by
  constructor
  · intro accepted
    obtain ⟨input, document, admissible, decoded⟩ := Fields.decodeBytes_sound accepted
    obtain ⟨source, valid, enough⟩ := decodeStatement_exact.mp decoded
    subst input
    exact ⟨document, admissible, valid, enough⟩
  · rintro ⟨document, admissible, valid, enough⟩
    have source := Grammar.decoder_complete _ _ _ document admissible
    have decoded := decodeStatement_exact.mpr ⟨rfl, valid, enough⟩
    simpa [Fields.decodeBytes, source] using decoded

/-- Replaying the same admitted bytes with the same byte limits preserves
the selected statement exactly above its syntax height and refuses below it. -/
theorem decodeStatementBytes_replay_fuel_exact {fuel bytes limits statement}
    (admitted : Fields.decodeBytes (decodeStatement fuel) bytes limits = some statement)
    (replayFuel : Nat) :
    Fields.decodeBytes (decodeStatement replayFuel) bytes limits =
      if statement.proposition.height < replayFuel then some statement else none := by
  obtain ⟨document, admissible, valid, originalFuel⟩ := decodeStatementBytes_exact.mp admitted
  split
  · exact decodeStatementBytes_exact.mpr ⟨document, admissible, valid, by assumption⟩
  · rename_i tooShort
    cases replay : Fields.decodeBytes (decodeStatement replayFuel) bytes limits with
    | none => rfl
    | some other =>
      obtain ⟨otherDocument, otherAdmissible, otherValid, otherFuel⟩ := decodeStatementBytes_exact.mp replay
      let common := max fuel replayFuel
      have firstAtCommon : Fields.decodeBytes (decodeStatement common) bytes limits = some statement :=
        decodeStatementBytes_exact.mpr ⟨document, admissible, valid,
          lt_of_lt_of_le originalFuel (le_max_left fuel replayFuel)⟩
      have secondAtCommon : Fields.decodeBytes (decodeStatement common) bytes limits = some other :=
        decodeStatementBytes_exact.mpr ⟨otherDocument, otherAdmissible, otherValid,
          lt_of_lt_of_le otherFuel (le_max_right fuel replayFuel)⟩
      have same := Option.some.inj (firstAtCommon.symm.trans secondAtCommon)
      subst other
      exact (tooShort otherFuel).elim

/-- A predicate with the original registered name and exact valid argument
    signature round-trips at any positive proposition fuel. -/
theorem decodePredicate_iff {fuel name inputArgs symbol args} :
    decodeProposition (fuel + 1)
      (.object [("args", .array inputArgs), ("symbol", .string name), ("tag", .string "predicate")]) =
        some (.atom symbol args) ↔
      inputArgs = args.map argumentValue ∧ name = symbol.name ∧ SignatureValid symbol args := by
  constructor
  · intro decoded
    obtain ⟨source, valid⟩ := decodeProposition_source decoded
    simp [propositionValue] at source
    exact ⟨source.1, source.2, of_decide_eq_true (by simpa only [rawValid] using valid)⟩
  · rintro ⟨rfl, rfl, valid⟩
    exact decodeProposition_complete (.atom symbol args) (decide_eq_true valid) (fuel + 1)
      (by simp [RawProposition.height])

theorem decodePredicate_unknown {fuel name inputArgs} (unknown : ∀ symbol : Symbol, symbol.name ≠ name) :
    decodeProposition fuel (.object [("args", .array inputArgs), ("symbol", .string name), ("tag", .string "predicate")]) =
      none := by
  cases decoded : decodeProposition fuel
      (.object [("args", .array inputArgs), ("symbol", .string name), ("tag", .string "predicate")]) with
  | none => rfl
  | some raw =>
    have source := (decodeProposition_source decoded).1
    cases raw <;> simp [propositionValue] at source
    case atom symbol args => exact (unknown symbol source.2.symm).elim

#print axioms decodeSymbol_complete
#print axioms decodeArgument_complete
#print axioms extractProposition_complete
#print axioms decodeProposition_complete
#print axioms extractProposition_height
#print axioms decodeProposition_exact
#print axioms decodeStatement_exact
#print axioms decodeStatementBytes_exact
#print axioms decodeStatementBytes_replay_fuel_exact
#print axioms decodePredicate_iff
#print axioms decodePredicate_unknown
end GeoLean.Scientific.Claims
