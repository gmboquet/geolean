import GeoLean.Wire.Scientific.Claims.ClaimSyntax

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

private theorem child_height {items : List RawProposition} {p : RawProposition} (member : p ∈ items) :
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
#print axioms decodePredicate_iff
#print axioms decodePredicate_unknown
end GeoLean.Scientific.Claims
