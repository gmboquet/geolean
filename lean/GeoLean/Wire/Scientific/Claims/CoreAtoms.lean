import GeoLean.Wire.Scientific.Claims.TermUniqueness

namespace GeoLean.Scientific.Claims
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Predicates

def atomInput (s : Symbol) (args : List Argument) : Json := propositionValue (.atom s args)

def observationType {entries reference} (e : ExperimentView entries reference) : Ty :=
  .vector e.object.payload.value.count dimensionless reference.raw.digest reference.raw.digest

/- The constructors are typing rules, not proof constructors. Every nominal
   object/space/experiment/unit/finite coordinate and term guard is explicit.
   A mathematical proof of an atom is a separate rule-DAG obligation. -/
inductive CoreAtom (entries : List Graph.Entry) (Γ : Context) : Json → Type where
  | matrixStable (reference : TypedRef "matrix") (matrix : MatrixView entries reference)
      (bound : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .matrixStable [objectArgument reference,termArgument bound])
  | vectorError (reference : TypedRef "model") (model : ModelView entries reference)
      (candidate rhs : AlignedCandidate model) (error : CheckedTerm Γ (.quantity model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .vectorError [objectArgument reference,objectArgument candidate.reference,
        objectArgument rhs.reference,termArgument error])
  | qoiError (reference : TypedRef "model") (model : ModelView entries reference)
      (candidate rhs : AlignedCandidate model) (coordinate : CoordinateTerm Γ model.matrix.space.payload.value.dimension)
      (error : CheckedTerm Γ (.quantity model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .qoiError [objectArgument reference,objectArgument candidate.reference,
        objectArgument rhs.reference,coordinateArgument coordinate,termArgument error])
  | pointwise (reference : TypedRef "model") (model : MeanModel entries reference)
      (candidate : AlignedCandidate model.model) (error : CheckedTerm Γ (.quantity model.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .pointwiseEnclosure [objectArgument reference,objectArgument candidate.reference,termArgument error])
  | expLower (argument lower : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .expLower [termArgument argument,termArgument lower])
  | meanCoverage (reference : TypedRef "procedure") (p : MeanProcedure entries reference) :
      CoreAtom entries Γ (atomInput .meanCoverage [objectArgument p.procedure.object.payload.value.experiment,objectArgument reference])
  | physicalCoverage (reference : TypedRef "procedure") (p : MeanProcedure entries reference)
      (targetRef : TypedRef "physical-target") (target : BoundObject entries "physical-target" targetCodec targetRef)
      (unit : target.payload.value.unit = p.procedure.experiment.model.object.payload.value.outputUnit)
      (discrepancy : CheckedTerm Γ (.quantity p.procedure.experiment.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .physicalMeanCoverage [objectArgument reference,objectArgument targetRef,termArgument discrepancy])
  | discrepancy (reference : TypedRef "model") (m : MeanModel entries reference)
      (targetRef : TypedRef "physical-target") (target : BoundObject entries "physical-target" targetCodec targetRef)
      (unit : target.payload.value.unit = m.model.object.payload.value.outputUnit)
      (discrepancy : CheckedTerm Γ (.quantity m.model.object.payload.value.outputUnit)) :
      CoreAtom entries Γ (atomInput .meanDiscrepancy [objectArgument reference,objectArgument targetRef,termArgument discrepancy])
  | parameterNonempty (reference : TypedRef "experiment") (experiment : ExperimentView entries reference) :
      CoreAtom entries Γ (atomInput .parameterNonempty [objectArgument reference])
  | parameterInClass (reference : TypedRef "experiment") (experiment : ExperimentView entries reference)
      (parameter : CheckedTerm Γ (.quantity dimensionless)) :
      CoreAtom entries Γ (atomInput .parameterInClass [objectArgument reference,termArgument parameter])
  | coverageMembership (reference : TypedRef "procedure") (p : MeanProcedure entries reference)
      (parameter : CheckedTerm Γ (.quantity dimensionless))
      (observations : CheckedTerm Γ (observationType p.procedure.experiment)) :
      CoreAtom entries Γ (atomInput .coverageMembership [objectArgument p.procedure.object.payload.value.experiment,
        objectArgument reference,termArgument parameter,termArgument observations])

def buildCoreAtom (fuel : Nat) (entries : List Graph.Entry) (Γ : Context) :
    RawProposition → Option ((input : Json) × CoreAtom entries Γ input)
  | .atom .matrixStable [m,s] => do
    let r ← readObject "matrix" m
    let m ← resolveMatrix entries r
    let s ← readTerm fuel Γ (.quantity dimensionless) s
    some ⟨_,.matrixStable r m s⟩
  | .atom .vectorError [m,v,b,e] => do
    let r ← readObject "model" m
    let m ← resolveModel entries r
    let v ← readCandidate m v
    let b ← readCandidate m b
    let e ← readTerm fuel Γ (.quantity m.object.payload.value.outputUnit) e
    some ⟨_,.vectorError r m v b e⟩
  | .atom .qoiError [m,v,b,j,e] => do
    let r ← readObject "model" m
    let m ← resolveModel entries r
    let v ← readCandidate m v
    let b ← readCandidate m b
    let j ← readCoordinate fuel Γ m.matrix.space.payload.value.dimension j
    let e ← readTerm fuel Γ (.quantity m.object.payload.value.outputUnit) e
    some ⟨_,.qoiError r m v b j e⟩
  | .atom .pointwiseEnclosure [m,v,e] => do
    let r ← readObject "model" m
    let m ← readMeanModel entries r
    let v ← readCandidate m.model v
    let e ← readTerm fuel Γ (.quantity m.model.object.payload.value.outputUnit) e
    some ⟨_,.pointwise r m v e⟩
  | .atom .expLower [z,l] => do
    let z ← readTerm fuel Γ (.quantity dimensionless) z
    let l ← readTerm fuel Γ (.quantity dimensionless) l
    some ⟨_,.expLower z l⟩
  | .atom .meanCoverage [e,p] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let e ← readObject "experiment" e
    if e = p.procedure.object.payload.value.experiment then some ⟨_,.meanCoverage r p⟩ else none
  | .atom .physicalMeanCoverage [p,t,d] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let tr ← readObject "physical-target" t
    let t ← resolveObject entries "physical-target" targetCodec tr
    if unit : t.payload.value.unit = p.procedure.experiment.model.object.payload.value.outputUnit then
      let d ← readTerm fuel Γ (.quantity p.procedure.experiment.model.object.payload.value.outputUnit) d
      some ⟨_,.physicalCoverage r p tr t unit d⟩
    else none
  | .atom .meanDiscrepancy [m,t,d] => do
    let r ← readObject "model" m
    let m ← readMeanModel entries r
    let tr ← readObject "physical-target" t
    let t ← resolveObject entries "physical-target" targetCodec tr
    if unit : t.payload.value.unit = m.model.object.payload.value.outputUnit then
      let d ← readTerm fuel Γ (.quantity m.model.object.payload.value.outputUnit) d
      some ⟨_,.discrepancy r m tr t unit d⟩
    else none
  | .atom .parameterNonempty [e] => do
    let r ← readObject "experiment" e
    let e ← resolveExperiment entries r
    some ⟨_,.parameterNonempty r e⟩
  | .atom .parameterInClass [e,t] => do
    let r ← readObject "experiment" e
    let e ← resolveExperiment entries r
    let t ← readTerm fuel Γ (.quantity dimensionless) t
    some ⟨_,.parameterInClass r e t⟩
  | .atom .coverageMembership [e,p,t,v] => do
    let r ← readObject "procedure" p
    let p ← readMeanProcedure entries r
    let e ← readObject "experiment" e
    if e = p.procedure.object.payload.value.experiment then
      let t ← readTerm fuel Γ (.quantity dimensionless) t
      let v ← readTerm fuel Γ (observationType p.procedure.experiment) v
      some ⟨_,.coverageMembership r p t v⟩
    else none
  | _ => none

def elaborateCoreAtom (fuel : Nat) (entries : List Graph.Entry) (Γ : Context) (p : RawProposition) :
    Option (CoreAtom entries Γ (propositionValue p)) := do
  let result ← buildCoreAtom fuel entries Γ p
  if source : result.1 = propositionValue p then some (source ▸ result.2) else none

theorem elaborateCoreAtom_typed {fuel entries Γ p} {result : CoreAtom entries Γ (propositionValue p)}
    (_ : elaborateCoreAtom fuel entries Γ p = some result) : Nonempty (CoreAtom entries Γ (propositionValue p)) := ⟨result⟩

private theorem expLower_source_of_terms {fuel Γ first second}
    {a b : CheckedTerm Γ (.quantity dimensionless)}
    (firstTerm : readTerm fuel Γ (.quantity dimensionless) first = some a)
    (secondTerm : readTerm fuel Γ (.quantity dimensionless) second = some b) :
    atomInput .expLower [termArgument a, termArgument b] = propositionValue (.atom .expLower [first, second]) := by
  rw [readTerm_source firstTerm, readTerm_source secondTerm]
  rfl

theorem buildExpLower_source {fuel entries Γ first second} {result : (input : Json) × CoreAtom entries Γ input}
    (built : buildCoreAtom fuel entries Γ (.atom .expLower [first, second]) = some result) :
    result.1 = propositionValue (.atom .expLower [first, second]) := by
  cases firstTerm : readTerm fuel Γ (.quantity dimensionless) first with
  | none => simp [buildCoreAtom, firstTerm] at built
  | some a =>
    cases secondTerm : readTerm fuel Γ (.quantity dimensionless) second with
    | none => simp [buildCoreAtom, firstTerm, secondTerm] at built
    | some b =>
      simp [buildCoreAtom, firstTerm, secondTerm] at built
      cases built
      exact expLower_source_of_terms firstTerm secondTerm

theorem elaborateExpLower_accepts_iff {fuel entries Γ first second} :
    (elaborateCoreAtom fuel entries Γ (.atom .expLower [first, second])).isSome = true ↔
      (readTerm fuel Γ (.quantity dimensionless) first).isSome = true ∧
        (readTerm fuel Γ (.quantity dimensionless) second).isSome = true := by
  cases firstTerm : readTerm fuel Γ (.quantity dimensionless) first with
  | none => simp [elaborateCoreAtom, buildCoreAtom, firstTerm]
  | some a =>
    cases secondTerm : readTerm fuel Γ (.quantity dimensionless) second with
    | none => simp [elaborateCoreAtom, buildCoreAtom, firstTerm, secondTerm]
    | some b =>
      simp [elaborateCoreAtom, buildCoreAtom, firstTerm, secondTerm, expLower_source_of_terms firstTerm secondTerm]

/-- Both original dimensionless terms need sufficient fuel and a checked guard. -/
theorem elaborateExpLower_fuel_exact {fuel entries Γ argumentInput lowerInput}
    (argument lower : Term Γ (.quantity dimensionless))
    (argumentSource : WireTerm argumentInput (erase argument))
    (lowerSource : WireTerm lowerInput (erase lower)) :
    (elaborateCoreAtom fuel entries Γ
      (.atom .expLower [.term argumentInput, .term lowerInput])).isSome = true ↔
      ((erase argument).height < fuel ∧ (Guards.discharge argument).isSome = true) ∧
      ((erase lower).height < fuel ∧ (Guards.discharge lower).isSome = true) := by
  rw [elaborateExpLower_accepts_iff, readTerm_fuel_exact argument argumentSource,
    readTerm_fuel_exact lower lowerSource]

theorem buildCoreAtom_source {fuel entries Γ raw} {result : (input : Json) × CoreAtom entries Γ input}
    (built : buildCoreAtom fuel entries Γ raw = some result) : result.1 = propositionValue raw := by
  fun_cases buildCoreAtom fuel entries Γ raw <;> simp_all [buildCoreAtom, Option.bind_eq_some_iff]
  case case1 =>
    rcases built with ⟨_, matrix, _, _, _, bound, rfl⟩
    simp only [atomInput, readObject_source matrix, readTerm_source bound]
  case case2 =>
    rcases built with ⟨_, model, _, _, _, candidate, _, rhs, _, error, rfl⟩
    simp only [atomInput, readObject_source model, readCandidate_source candidate, readCandidate_source rhs,
      readTerm_source error]
  case case3 =>
    rcases built with ⟨_, model, _, _, _, candidate, _, rhs, _, coordinate, _, error, rfl⟩
    simp only [atomInput, readObject_source model, readCandidate_source candidate, readCandidate_source rhs,
      readCoordinate_source coordinate, readTerm_source error]
  case case4 =>
    rcases built with ⟨_, model, _, _, _, candidate, _, error, rfl⟩
    simp only [atomInput, readObject_source model, readCandidate_source candidate, readTerm_source error]
  case case5 =>
    rcases built with ⟨_, argument, _, lower, rfl⟩
    simp only [atomInput, readTerm_source argument, readTerm_source lower]
  case case6 =>
    rcases built with ⟨_, procedure, _, _, experiment, rfl⟩
    simp only [atomInput, readObject_source procedure, readObject_source experiment]
  case case7 =>
    rcases built with ⟨_, procedure, _, _, _, target, _, _, _, _, discrepancy, rfl⟩
    simp only [atomInput, readObject_source procedure, readObject_source target, readTerm_source discrepancy]
  case case8 =>
    rcases built with ⟨_, model, _, _, _, target, _, _, _, _, discrepancy, rfl⟩
    simp only [atomInput, readObject_source model, readObject_source target, readTerm_source discrepancy]
  case case9 =>
    rcases built with ⟨_, experiment, _, _, rfl⟩
    simp only [atomInput, readObject_source experiment]
  case case10 =>
    rcases built with ⟨_, experiment, _, _, _, parameter, rfl⟩
    simp only [atomInput, readObject_source experiment, readTerm_source parameter]
  case case11 =>
    rcases built with ⟨_, procedure, _, _, experiment, _, parameter, _, observations, rfl⟩
    simp only [atomInput, readObject_source procedure, readObject_source experiment,
      readTerm_source parameter, readTerm_source observations]

/-- Once the branch constructs a typed core atom, its source index already matches. -/
theorem elaborateCoreAtom_accepts {fuel entries Γ raw} :
    (elaborateCoreAtom fuel entries Γ raw).isSome = (buildCoreAtom fuel entries Γ raw).isSome := by
  cases built : buildCoreAtom fuel entries Γ raw with
  | none => simp [elaborateCoreAtom, built]
  | some value => simp [elaborateCoreAtom, built, buildCoreAtom_source built]

#print axioms elaborateCoreAtom_typed
#print axioms buildExpLower_source
#print axioms elaborateExpLower_accepts_iff
#print axioms elaborateExpLower_fuel_exact
#print axioms buildCoreAtom_source
#print axioms elaborateCoreAtom_accepts
end GeoLean.Scientific.Claims
