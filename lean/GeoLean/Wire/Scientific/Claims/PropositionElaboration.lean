import GeoLean.Wire.Scientific.Claims.ClaimCompleteness
import GeoLean.Wire.Scientific.Claims.ScientificPropositions

namespace GeoLean.Scientific.Claims
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates

def elaborateChildren {entries Γ}
    (child : ∀ p : RawProposition, Option (TypedProposition entries Γ (propositionValue p))) :
    (items : List RawProposition) → Option (TypedPropositions entries Γ (items.map propositionValue))
  | [] => some .nil
  | p::ps => do
    let head ← child p
    let tail ← elaborateChildren child ps
    some (.cons head tail)

theorem elaborateChildren_accepts_iff {entries Γ}
    (child : ∀ p : RawProposition, Option (TypedProposition entries Γ (propositionValue p)))
    (items : List RawProposition) :
    (elaborateChildren child items).isSome = true ↔ ∀ p ∈ items, (child p).isSome = true := by
  induction items with
  | nil => simp [elaborateChildren]
  | cons head tail ih =>
    rw [List.forall_mem_cons, ← ih]
    cases headRead : child head with
    | none => simp [elaborateChildren, headRead]
    | some typing =>
      cases tailRead : elaborateChildren child tail <;> simp [elaborateChildren, headRead, tailRead]

def elaborateEvents {entries} (fuel : Nat)
    (child : ∀ Γ p,Option (TypedProposition entries Γ (propositionValue p)))
    (experiment : TypedRef "experiment") (parameterScope : TypedRef "statement") (count : Nat) :
    (references : List (TypedRef "event")) → Option (TypedEvents entries experiment parameterScope count references)
  | [] => some .nil
  | reference::rest => do
    let event ← readEvent fuel entries reference
    if sameExperiment : event.object.payload.value.experiment = experiment then
      if sameScope : event.object.payload.value.parameterScope = parameterScope then
        if sameCount : event.experiment.object.payload.value.count.val = count then
          let scope ← child (parameterContext event.experiment) event.scope.data.proposition
          let predicate ← child (observationContext event.experiment) event.predicate.data.proposition
          let tail ← elaborateEvents fuel child experiment parameterScope count rest
          some (.cons reference event sameExperiment sameScope sameCount scope predicate tail)
        else none
      else none
    else none

def buildProposition (fuel : Nat) (entries : List Graph.Entry)
    (child : ∀ Γ p,Option (TypedProposition entries Γ (propositionValue p)))
    (Γ : Context) (raw : RawProposition) : Option ((input : Json) × TypedProposition entries Γ input) :=
  match raw with
  | .truth => some ⟨_,.truth⟩
  | .falsity => some ⟨_,.falsity⟩
  | .conjunction items => do
    if arity : 2 ≤ (items.map propositionValue).length then
      let children ← elaborateChildren (child Γ) items
      some ⟨_,.conjunction arity children⟩
    else none
  | .disjunction items => do
    if arity : 2 ≤ (items.map propositionValue).length then
      let children ← elaborateChildren (child Γ) items
      some ⟨_,.disjunction arity children⟩
    else none
  | .implication a b => do
    let a ← child Γ a
    let b ← child Γ b
    some ⟨_,.implication a b⟩
  | .universal binder body =>
    if valid : BinderValid binder then do
      let body ← child (binder::Γ) body
      some ⟨_,.universal binder valid body⟩
    else none
  | .existential binder body =>
    if valid : BinderValid binder then do
      let body ← child (binder::Γ) body
      some ⟨_,.existential binder valid body⟩
    else none
  | .atom .falseAcceptance [source,threshold,risk] => do
    let origin ← readCoverageOrigin fuel entries source
    let threshold ← readTerm fuel Γ (.quantity (coverageUnit origin.claim)) threshold
    let risk ← readTerm fuel Γ (.quantity dimensionless) risk
    some ⟨_,.falseAcceptance origin threshold risk⟩
  | .atom .eventFailure [event,risk] => do
    let reference ← readObject "event" event
    let event ← readEvent fuel entries reference
    let scope ← child (parameterContext event.experiment) event.scope.data.proposition
    let predicate ← child (observationContext event.experiment) event.predicate.data.proposition
    let risk ← readTerm fuel Γ (.quantity dimensionless) risk
    some ⟨_,.eventFailure reference event scope predicate risk⟩
  | .atom .eventInclusion [a,b] => do
    let ar ← readObject "event" a
    let br ← readObject "event" b
    let a ← readEvent fuel entries ar
    let b ← readEvent fuel entries br
    if sameExperiment : b.object.payload.value.experiment = a.object.payload.value.experiment then
      if sameScope : b.object.payload.value.parameterScope = a.object.payload.value.parameterScope then
        if sameCount : b.experiment.object.payload.value.count.val = a.experiment.object.payload.value.count.val then
          let scope ← child (parameterContext a.experiment) a.scope.data.proposition
          let secondScope ← child (parameterContext b.experiment) b.scope.data.proposition
          let firstPredicate ← child (observationContext a.experiment) a.predicate.data.proposition
          let secondPredicate ← child (observationContext b.experiment) b.predicate.data.proposition
          some ⟨_,.eventInclusion ar br a b sameExperiment sameScope sameCount scope secondScope firstPredicate secondPredicate⟩
        else none
      else none
    else none
  | .atom .jointFailure args => do
    let riskArg ← args.getLast?
    let eventArgs := args.dropLast
    let references ← eventArgs.mapM (readObject "event")
    match references with
    | [] => none
    | firstRef::tail => do
      let first ← readEvent fuel entries firstRef
      let scope ← child (parameterContext first.experiment) first.scope.data.proposition
      let events ← elaborateEvents fuel child
        first.object.payload.value.experiment first.object.payload.value.parameterScope
        first.experiment.object.payload.value.count.val (firstRef::tail)
      let risk ← readTerm fuel Γ (.quantity dimensionless) riskArg
      some ⟨_,.jointFailure firstRef first scope tail events risk⟩
  | .atom _ _ => do
    let core ← buildCoreAtom fuel entries Γ raw
    some ⟨_,.core core.2⟩

def elaborateProposition : (fuel : Nat) → (entries : List Graph.Entry) → (Γ : Context) →
    (raw : RawProposition) → Option (TypedProposition entries Γ (propositionValue raw))
  | 0,_,_,_ => none
  | fuel+1,entries,Γ,raw => do
    let result ← buildProposition fuel entries (elaborateProposition fuel entries) Γ raw
    if original : result.1 = propositionValue raw then some (original ▸ result.2) else none

set_option maxHeartbeats 1500000 in
/-- Every constructed proposition retains the exact source index, including
    the order of the events and the final risk in a joint failure. -/
theorem buildProposition_source {fuel entries child Γ raw} {result : (input : Json) × TypedProposition entries Γ input}
    (built : buildProposition fuel entries child Γ raw = some result) : result.1 = propositionValue raw := by
  fun_cases buildProposition fuel entries child Γ raw
  all_goals simp [buildProposition, Option.bind_eq_some_iff] at built
  case case1 => cases built; rfl
  case case2 => cases built; rfl
  case case3 | case4 | case5 | case6 =>
    obtain ⟨_, _, _, rfl⟩ := built
    simp only [logicalInput, propositionValue, propositionValues_eq]
  case case7 =>
    obtain ⟨_, _, _, _, rfl⟩ := built
    rfl
  case case8 | case9 | case10 | case11 =>
    obtain ⟨_, _, _, rfl⟩ := built
    rfl
  case case12 =>
    obtain ⟨_, origin, _, threshold, _, risk, rfl⟩ := built
    simp only [atomInput, readCoverageOrigin_source origin, readTerm_source threshold, readTerm_source risk]
  case case13 =>
    obtain ⟨_, event, _, _, _, _, _, _, _, risk, rfl⟩ := built
    simp only [atomInput, readObject_source event, readTerm_source risk]
  case case14 =>
    obtain ⟨_, first, _, second, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := built
    simp only [atomInput, readObject_source first, readObject_source second]
  case case15 args =>
    obtain ⟨riskArg, last, references, ordered, checked⟩ := built
    cases references with
    | nil => cases checked
    | cons first rest =>
      simp [Option.bind_eq_some_iff] at checked
      obtain ⟨_, _, _, _, _, _, bound, risk, rfl⟩ := checked
      have original : (first :: rest).map objectArgument ++ [termArgument bound] = args := by
        rw [← readObject_list_source ordered, ← readTerm_source risk]
        exact List.dropLast_append_getLast? riskArg (by simp [last])
      exact congrArg (atomInput .jointFailure) original
  case case16 =>
    obtain ⟨source, atom, core, rfl⟩ := built
    exact buildCoreAtom_source core

/-- For a positive fuel budget, source checking preserves the builder's verdict. -/
theorem elaborateProposition_accepts {fuel entries Γ raw} :
    (elaborateProposition (fuel + 1) entries Γ raw).isSome =
      (buildProposition fuel entries (elaborateProposition fuel entries) Γ raw).isSome := by
  cases built : buildProposition fuel entries (elaborateProposition fuel entries) Γ raw with
  | none => simp [elaborateProposition, built]
  | some value => simp [elaborateProposition, built, buildProposition_source built]

/-- The truth, falsity, connective, and quantified binder fragment. -/
inductive LogicalProposition : RawProposition → Prop where
  | truth : LogicalProposition .truth
  | falsity : LogicalProposition .falsity
  | conjunction {items} (children : ∀ p ∈ items, LogicalProposition p) : LogicalProposition (.conjunction items)
  | disjunction {items} (children : ∀ p ∈ items, LogicalProposition p) : LogicalProposition (.disjunction items)
  | implication {a b} (premise : LogicalProposition a) (conclusion : LogicalProposition b) :
      LogicalProposition (.implication a b)
  | universal {binder body} (child : LogicalProposition body) : LogicalProposition (.universal binder body)
  | existential {binder body} (child : LogicalProposition body) : LogicalProposition (.existential binder body)

/-- Valid logical syntax elaborates at the same sufficient fuel as decoding. -/
theorem elaborateLogical_complete {entries Γ raw fuel} (logical : LogicalProposition raw)
    (valid : rawValid raw = true) (enough : raw.height < fuel) :
    (elaborateProposition fuel entries Γ raw).isSome = true := by
  induction fuel generalizing Γ raw with
  | zero => omega
  | succ fuel ih =>
    rw [elaborateProposition_accepts]
    cases logical with
    | truth | falsity => rfl
    | @conjunction items children | @disjunction items children =>
      have validItems : (decide (2 ≤ items.length) && items.all rawValid) = true := by
        simpa only [rawValid, rawItemsValid_eq] using valid
      obtain ⟨arity, every⟩ := Bool.and_eq_true_iff.mp validItems
      have branchArity := of_decide_eq_true arity
      have childMaximum : (items.attach.map (fun p => p.val.height)).foldr max 0 < fuel :=
        Nat.lt_of_succ_lt_succ (by simpa [RawProposition.height] using enough)
      have each : ∀ p ∈ items, (elaborateProposition fuel entries Γ p).isSome = true := by
        intro p member
        exact ih (children p member) (List.all_eq_true.mp every p member)
          ((child_height member).trans_lt childMaximum)
      obtain ⟨_, childrenRead⟩ := Option.isSome_iff_exists.mp
        ((elaborateChildren_accepts_iff _ items).mpr each)
      simp [buildProposition, branchArity, childrenRead]
    | @implication a b premise conclusion =>
      have both : rawValid a = true ∧ rawValid b = true := by simpa only [rawValid, Bool.and_eq_true] using valid
      have childMaximum : max a.height b.height < fuel :=
        Nat.lt_of_succ_lt_succ (by simpa [RawProposition.height] using enough)
      obtain ⟨_, premiseRead⟩ := Option.isSome_iff_exists.mp
        (ih (Γ := Γ) premise both.1 ((Nat.le_max_left _ _).trans_lt childMaximum))
      obtain ⟨_, conclusionRead⟩ := Option.isSome_iff_exists.mp
        (ih (Γ := Γ) conclusion both.2 ((Nat.le_max_right _ _).trans_lt childMaximum))
      simp [buildProposition, premiseRead, conclusionRead]
    | @universal binder body logicalBody | @existential binder body logicalBody =>
      have both : decide (BinderValid binder) = true ∧ rawValid body = true := by
        simpa only [rawValid, Bool.and_eq_true] using valid
      have binderValid := of_decide_eq_true both.1
      have bodyEnough : body.height < fuel := Nat.lt_of_succ_lt_succ (by simpa [RawProposition.height] using enough)
      obtain ⟨_, bodyRead⟩ := Option.isSome_iff_exists.mp (ih (Γ := binder :: Γ) logicalBody both.2 bodyEnough)
      simp [buildProposition, binderValid, bodyRead]

/-- A successful logical elaboration preserves validity and has sufficient syntax fuel. -/
theorem elaborateLogical_sound {entries Γ raw fuel} (logical : LogicalProposition raw)
    (accepted : (elaborateProposition fuel entries Γ raw).isSome = true) :
    rawValid raw = true ∧ raw.height < fuel := by
  induction fuel generalizing Γ raw with
  | zero => simp [elaborateProposition] at accepted
  | succ fuel ih =>
    rw [elaborateProposition_accepts] at accepted
    cases logical with
    | truth | falsity => simp [rawValid, RawProposition.height]
    | @conjunction items children | @disjunction items children =>
      by_cases arity : 2 ≤ items.length
      · have checked : (elaborateChildren (elaborateProposition fuel entries Γ) items).isSome = true := by
          cases childRead : elaborateChildren (elaborateProposition fuel entries Γ) items with
          | none => simp [buildProposition, arity, childRead] at accepted
          | some _ => rfl
        have each (p : RawProposition) (member : p ∈ items) :=
          ih (children p member) ((elaborateChildren_accepts_iff _ items).mp checked p member)
        have positive : 0 < fuel := by
          cases items with
          | nil => simp at arity
          | cons first rest => exact Nat.zero_lt_of_lt (each first (by simp)).2
        have maximum : (items.attach.map (fun p => p.val.height)).foldr max 0 < fuel := by
          apply foldrMaximum_lt positive
          intro height member
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp member
          exact (each p.val p.property).2
        have validItems := List.all_eq_true.mpr (fun p member => (each p member).1)
        exact ⟨by simp [rawValid, rawItemsValid_eq, arity, validItems],
          by simpa [RawProposition.height] using Nat.succ_lt_succ maximum⟩
      · simp [buildProposition, arity] at accepted
    | @implication a b premise conclusion =>
      have checked : (elaborateProposition fuel entries Γ a).isSome = true ∧
          (elaborateProposition fuel entries Γ b).isSome = true := by
        cases premiseRead : elaborateProposition fuel entries Γ a with
        | none => simp [buildProposition, premiseRead] at accepted
        | some _ =>
          cases conclusionRead : elaborateProposition fuel entries Γ b with
          | none => simp [buildProposition, premiseRead, conclusionRead] at accepted
          | some _ => exact ⟨rfl, rfl⟩
      have aBounds := ih premise checked.1
      have bBounds := ih conclusion checked.2
      exact ⟨by simp [rawValid, aBounds.1, bBounds.1],
        by simpa [RawProposition.height] using Nat.succ_lt_succ (max_lt aBounds.2 bBounds.2)⟩
    | @universal binder body logicalBody | @existential binder body logicalBody =>
      by_cases valid : BinderValid binder
      · have checked : (elaborateProposition fuel entries (binder :: Γ) body).isSome = true := by
          cases bodyRead : elaborateProposition fuel entries (binder :: Γ) body with
          | none => simp [buildProposition, valid, bodyRead] at accepted
          | some _ => rfl
        have bodyBounds := ih logicalBody checked
        exact ⟨by simp [rawValid, valid, bodyBounds.1],
          by simpa [RawProposition.height] using Nat.succ_lt_succ bodyBounds.2⟩
      · simp [buildProposition, valid] at accepted

/-- Logical elaboration admits exactly the valid original syntax below the fuel bound. -/
theorem elaborateLogical_exact {entries Γ raw fuel} (logical : LogicalProposition raw) :
    (elaborateProposition fuel entries Γ raw).isSome = true ↔ rawValid raw = true ∧ raw.height < fuel :=
  ⟨elaborateLogical_sound logical, fun ⟨valid, enough⟩ => elaborateLogical_complete logical valid enough⟩

structure TypedStatement (entries : List Graph.Entry) (reference : TypedRef "statement") where
  source : StatementView entries reference
  proposition : TypedProposition entries source.data.context (propositionValue source.data.proposition)
def elaborateStatement (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "statement") :
    Option (TypedStatement entries reference) := do
  let source ← readStatement fuel entries reference
  let proposition ← elaborateProposition fuel entries source.data.context source.data.proposition
  some ⟨source,proposition⟩

/-- A graph-selected logical statement elaborates at the exact syntax fuel. -/
theorem elaborateStatement_logical_exact {fuel entries reference entry data}
    (logical : LogicalProposition data.proposition) :
    (elaborateStatement fuel entries reference).map
          (fun result => (result.source.entry, result.source.data)) = some (entry, data) ↔
      Graph.resolve entries reference.raw = some entry ∧
        entry.object.payload = statementValue data ∧ StatementValid data ∧ data.proposition.height < fuel := by
  rw [← readStatement_exact]
  cases read : readStatement fuel entries reference with
  | none => simp [elaborateStatement, read]
  | some view =>
    constructor
    · intro accepted
      cases typed : elaborateProposition fuel entries view.data.context view.data.proposition with
      | none => simp [elaborateStatement, read, typed] at accepted
      | some _ => simpa [elaborateStatement, read, typed] using accepted
    · intro selected
      have projected :
          (readStatement fuel entries reference).map (fun result => (result.entry, result.data)) =
            some (entry, data) := by simpa [read] using selected
      have dataEq : view.data = data := by simpa using congrArg (Option.map Prod.snd) selected
      have enough : view.data.proposition.height < fuel := by
        simpa [dataEq] using (readStatement_exact.mp projected).2.2.2
      have typed : (elaborateProposition fuel entries view.data.context view.data.proposition).isSome = true :=
        elaborateLogical_complete (by simpa [dataEq] using logical) view.valid.2 enough
      obtain ⟨_, checked⟩ := Option.isSome_iff_exists.mp typed
      simpa [elaborateStatement, read, checked] using selected

/-- Every elaborated statement retains the exact graph lookup and syntax admission. -/
theorem elaborateStatement_selected_source {fuel entries reference} {result : TypedStatement entries reference}
    (accepted : elaborateStatement fuel entries reference = some result) :
    Graph.resolve entries reference.raw = some result.source.entry ∧
      result.source.entry.object.payload = statementValue result.source.data ∧
      StatementValid result.source.data ∧ result.source.data.proposition.height < fuel := by
  apply readStatement_exact.mp
  cases read : readStatement fuel entries reference with
  | none => simp [elaborateStatement, read] at accepted
  | some view =>
    cases typed : elaborateProposition fuel entries view.data.context view.data.proposition with
    | none => simp [elaborateStatement, read, typed] at accepted
    | some proposition =>
      simp [elaborateStatement, read, typed] at accepted
      cases accepted
      rfl

theorem typedStatement_exact_source {entries reference} (s : TypedStatement entries reference) :
    s.source.entry.object.payload = statementValue s.source.data ∧
    Nonempty (TypedProposition entries s.source.data.context (propositionValue s.source.data.proposition)) :=
  ⟨s.source.source,⟨s.proposition⟩⟩

#print axioms buildProposition_source
#print axioms elaborateChildren_accepts_iff
#print axioms elaborateProposition_accepts
#print axioms elaborateLogical_complete
#print axioms elaborateLogical_exact
#print axioms elaborateStatement_logical_exact
#print axioms elaborateStatement_selected_source
#print axioms typedStatement_exact_source
end GeoLean.Scientific.Claims
