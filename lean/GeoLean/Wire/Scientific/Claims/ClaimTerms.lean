import GeoLean.Wire.Scientific.Claims.ClaimCompleteness
import GeoLean.Wire.Scientific.Claims.ClaimObjects
import GeoLean.Wire.Scientific.Guards.Discharge
import GeoLean.Wire.Scientific.Predicates.Certificate

namespace GeoLean.Scientific.Claims
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates

structure CheckedTerm (Γ : Context) (τ : Ty) where
  input : Json
  term : Term Γ τ
  source : WireTerm input (erase term)
  safe : Guards.GuardCertificate term

def termArgument {Γ τ} (t : CheckedTerm Γ τ) : Argument := .term t.input
noncomputable def quantityDenote {Γ u} (ρ : Env realModel Γ) (t : CheckedTerm Γ (.quantity u)) : ℝ :=
  denote ρ t.term

def readTerm (fuel : Nat) (Γ : Context) (τ : Ty) : Argument → Option (CheckedTerm Γ τ)
  | .term input => do
    let result ← decodeTerm fuel Γ input
    if same : result.type = τ then
      let safe ← Guards.discharge result.term
      some (same ▸ (⟨input,result.term,result.source,safe.down⟩ : CheckedTerm Γ result.type))
    else none
  | _ => none

/-- A typed and guarded argument preserves the original term wire value. -/
theorem readTerm_source {fuel Γ τ arg} {checked : CheckedTerm Γ τ}
    (decoded : readTerm fuel Γ τ arg = some checked) : arg = termArgument checked := by
  cases arg with
  | object reference => cases decoded
  | term input =>
    cases recovered : decodeTerm fuel Γ input with
    | none => simp [readTerm, recovered] at decoded
    | some result =>
      by_cases expected : result.type = τ
      · subst τ
        cases guard : Guards.discharge result.term with
        | none => simp [readTerm, recovered, guard] at decoded
        | some certificate =>
          simp [readTerm, recovered, guard] at decoded
          cases decoded
          rfl
      · simp [readTerm, recovered, expected] at decoded

/-- Argument admission checks the decoded type and requires a checked guard certificate. -/
theorem readTerm_accepts_iff {fuel Γ τ input} :
    (readTerm fuel Γ τ (.term input)).isSome = true ↔
      ∃ decoded : TypedWire Γ input, decodeTerm fuel Γ input = some decoded ∧ decoded.type = τ ∧
        (Guards.discharge decoded.term).isSome = true := by
  cases recovered : decodeTerm fuel Γ input with
  | none => simp [readTerm, recovered]
  | some result =>
    by_cases expected : result.type = τ
    · subst τ
      cases checked : Guards.discharge result.term <;> simp [readTerm, recovered, checked]
    · simp [readTerm, recovered, expected]

def readObject (kind : String) : Argument → Option (TypedRef kind)
  | .object reference => if valid : Graph.RefValid reference then
    if same : reference.kind = kind then some ⟨reference,valid,same⟩ else none
    else none
  | _ => none

def objectArgument {kind} (r : TypedRef kind) : Argument := .object r.raw

theorem readObject_source {kind arg} {reference : TypedRef kind}
    (checked : readObject kind arg = some reference) : arg = objectArgument reference := by
  cases arg with
  | term input => cases checked
  | object original =>
    by_cases valid : Graph.RefValid original
    · by_cases matched : original.kind = kind
      · simp [readObject, valid, matched] at checked
        cases checked
        rfl
      · simp [readObject, valid, matched] at checked
    · simp [readObject, valid] at checked

theorem readObject_complete {kind} (reference : TypedRef kind) :
    readObject kind (objectArgument reference) = some reference := by
  obtain ⟨wire, valid, matched⟩ := reference
  simp [readObject, objectArgument, valid, matched]

theorem readObject_list_source {kind args} {references : List (TypedRef kind)}
    (checked : args.mapM (readObject kind) = some references) : args = references.map objectArgument := by
  induction args generalizing references with
  | nil =>
    simp at checked
    cases checked
    rfl
  | cons source rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at checked
    obtain ⟨_, head, _, tail, rfl⟩ := checked
    simp only [List.map_cons, readObject_source head, ih tail]

def readCandidate {entries reference} (m : ModelView entries reference) (arg : Argument) : Option (AlignedCandidate m) := do
  let reference ← readObject "vector" arg
  let vector ← resolveVector entries reference
  if same : vector.object.payload.value.space = m.matrix.object.payload.value.space then some ⟨reference,vector,same⟩
  else none

theorem readCandidate_source {entries reference} {model : ModelView entries reference} {arg}
    {candidate : AlignedCandidate model} (checked : readCandidate model arg = some candidate) :
    arg = objectArgument candidate.reference := by
  cases resolved : readObject "vector" arg with
  | none => simp [readCandidate, resolved] at checked
  | some ref =>
    cases vectorFound : resolveVector entries ref with
    | none => simp [readCandidate, resolved, vectorFound] at checked
    | some vector =>
      by_cases aligned : vector.object.payload.value.space = model.matrix.object.payload.value.space
      · simp [readCandidate, resolved, vectorFound, aligned] at checked
        cases checked
        exact readObject_source resolved
      · simp [readCandidate, resolved, vectorFound, aligned] at checked

structure MeanModel (entries : List Graph.Entry) (reference : TypedRef "model") where
  model : ModelView entries reference
  stable : MatrixStability model.matrix
def readMeanModel (entries : List Graph.Entry) (reference : TypedRef "model") : Option (MeanModel entries reference) := do
  let model ← resolveModel entries reference
  let stable ← certifyMatrix model.matrix
  some ⟨model,stable⟩

structure MeanProcedure (entries : List Graph.Entry) (reference : TypedRef "procedure") where
  procedure : ProcedureView entries reference
  stable : MatrixStability procedure.experiment.model.matrix
def readMeanProcedure (entries : List Graph.Entry) (reference : TypedRef "procedure") : Option (MeanProcedure entries reference) := do
  let procedure ← resolveProcedure entries reference
  let stable ← certifyMatrix procedure.experiment.model.matrix
  some ⟨procedure,stable⟩

inductive CoordinateTerm (Γ : Context) (extent : Extent) where
  | natural (value : Nat) (bound : value < extent.val) (wireBound : value ≤ 9223372036854775807)
  | finite (term : CheckedTerm Γ (.index extent))
def coordinateArgument {Γ extent} : CoordinateTerm Γ extent → Argument
  | .natural n _ _ => .term (.object [("tag",.string "nat"),("value",.integer (Int.ofNat n))])
  | .finite t => termArgument t
noncomputable def coordinateDenote {Γ extent} (ρ : Env realModel Γ) : CoordinateTerm Γ extent → Fin extent.val
  | .natural n h _ => ⟨n,h⟩
  | .finite t => denote ρ t.term
def readCoordinate (fuel : Nat) (Γ : Context) (extent : Extent) (arg : Argument) : Option (CoordinateTerm Γ extent) :=
  match arg with
  | .term (.object [("tag",.string "nat"),("value",.integer (Int.ofNat n))]) =>
    if bound : n < extent.val then
      if wireBound : n ≤ 9223372036854775807 then some (.natural n bound wireBound) else none
    else none
  | _ => CoordinateTerm.finite <$> readTerm fuel Γ (.index extent) arg

theorem readCoordinate_source {fuel Γ extent arg} {coordinate : CoordinateTerm Γ extent}
    (checked : readCoordinate fuel Γ extent arg = some coordinate) : arg = coordinateArgument coordinate := by
  unfold readCoordinate at checked
  split at checked
  · split at checked <;> try contradiction
    split at checked <;> try contradiction
    cases checked
    rfl
  · cases decoded : readTerm fuel Γ (.index extent) arg with
    | none => simp [decoded] at checked
    | some term =>
      simp [decoded] at checked
      cases checked
      exact readTerm_source decoded

structure StatementView (entries : List Graph.Entry) (reference : TypedRef "statement") where
  entry : Graph.Entry
  member : entry ∈ entries
  identity : Graph.entryRef entry = reference.raw
  data : StatementData
  source : entry.object.payload = statementValue data
  valid : StatementValid data
def readStatement (fuel : Nat) (entries : List Graph.Entry) (reference : TypedRef "statement") :
    Option (StatementView entries reference) := do
  match found : Graph.resolve entries reference.raw with
  | none => none
  | some entry =>
    match parsed : decodeStatement fuel entry.object.payload with
    | none => none
    | some data => some ⟨entry,(Graph.resolve_sound found).1,(Graph.resolve_sound found).2,
      data,(decodeStatement_source parsed).1,(decodeStatement_source parsed).2⟩

/-- The graph reader retains the resolver-selected entry and its exact valid statement. -/
theorem readStatement_exact {fuel entries reference entry data} :
    (readStatement fuel entries reference).map (fun result => (result.entry, result.data)) =
        some (entry, data) ↔
      Graph.resolve entries reference.raw = some entry ∧
        entry.object.payload = statementValue data ∧ StatementValid data ∧ data.proposition.height < fuel := by
  rw [← decodeStatement_exact]
  unfold readStatement
  split
  · rename_i missing
    simp [missing]
  · rename_i selected found
    split
    · rename_i refused
      constructor
      · simp
      · rintro ⟨same, checked⟩
        have original : selected = entry := Option.some.inj (found.symm.trans same)
        subst entry
        simp [refused] at checked
    · rename_i parsed decoded
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨found, decoded⟩
      · rintro ⟨same, checked⟩
        have original : selected = entry := Option.some.inj (found.symm.trans same)
        subst entry
        exact ⟨rfl, Option.some.inj (decoded.symm.trans checked)⟩

theorem checkedTerm_original_type_and_guard {Γ τ} (t : CheckedTerm Γ τ) :
    WireTerm t.input (erase t.term) ∧ ∀ ρ : Env realModel Γ, Safe ρ t.term := ⟨t.source,t.safe⟩
theorem statementView_original_source {entries reference} (s : StatementView entries reference) :
    s.entry ∈ entries ∧ Graph.entryRef s.entry = reference.raw ∧ s.entry.object.payload = statementValue s.data :=
  ⟨s.member,s.identity,s.source⟩

#print axioms readTerm_source
#print axioms readTerm_accepts_iff
#print axioms readObject_source
#print axioms readObject_complete
#print axioms readObject_list_source
#print axioms readCoordinate_source
#print axioms readCandidate_source
#print axioms checkedTerm_original_type_and_guard
#print axioms readStatement_exact
#print axioms statementView_original_source
end GeoLean.Scientific.Claims
