import GeoLean.Scientific.TypedFEM
import GeoLean.Statistics.FEMMeanSource
import GeoLean.Scientific.DimensionSource

namespace GeoLean.Scientific.TypedFEMSource
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Scientific.TypedFEM

abbrev exponents? := DimensionSource.exponents?

def declaration? (bits : Nat) (value : Value) : Option Declaration := do
  let f ← object? ["format","coordinate_system","frame","signature"] value
  literal? "scicert-fem-reference-context/0.1" (← field? f "format")
  literal? "normalized-cartesian/v1" (← field? f "coordinate_system")
  let frame ← match ← field? f "frame" with | .string text => some text | _ => none
  if frame.toList.take 7 == ['s','h','a','2','5','6',':'] && frame.toList.length == 71 &&
      (frame.toList.drop 7).all (fun c => ('0'≤c && c≤'9') || ('a'≤c && c≤'f')) then
    let s ← object? ["spatial_dimension","length","state","diffusion","density"] (← field? f "signature")
    let dimension ← natural? 3 (← field? s "spatial_dimension")
    if dimension=2 ∨ dimension=3 then
      some ⟨⟨dimension,← exponents? bits (← field? s "length"),← exponents? bits (← field? s "state"),
        ← exponents? bits (← field? s "diffusion"),← exponents? bits (← field? s "density")⟩,frame⟩
    else none
  else none

def signatureDimensions (signature : Dimensions.Elliptic) : List (String × Dimensions.Exponents) :=
  [("length", signature.length), ("state", signature.state),
    ("diffusion", signature.diffusion), ("density", signature.density)]

set_option maxHeartbeats 1500000 in
/-- Every decoded FEM reference context retains its original frame and dimensional fields. -/
theorem declaration_axes_sound {bits input result}
    (accepted : declaration? bits input = some result) :
    ∃ fields signatureValue signatureFields,
      object? ["format", "coordinate_system", "frame", "signature"] input = some fields ∧
      field? fields "frame" = some (.string result.frame) ∧
      field? fields "signature" = some signatureValue ∧
      object? ["spatial_dimension", "length", "state", "diffusion", "density"] signatureValue =
        some signatureFields ∧
      ∀ name exponents, (name, exponents) ∈ signatureDimensions result.signature →
        ∃ original, field? signatureFields name = some original ∧
          DimensionSource.ExactExponents bits original exponents := by
  unfold declaration? at accepted
  obtain ⟨fields, fieldsRead, checked⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨frameValue, frameRead, checked⟩ := Option.bind_eq_some_iff.mp checked
  cases frameValue <;> try contradiction
  case string frame =>
    change (if _ then _ else none) = some result at checked
    split at checked
    · obtain ⟨signatureValue, signatureRead, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨signatureFields, listed, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
      obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp checked
      split at checked
      · obtain ⟨length, lengthRead, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, lengthDecoded, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨state, stateRead, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, stateDecoded, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨diffusion, diffusionRead, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, diffusionDecoded, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨density, densityRead, checked⟩ := Option.bind_eq_some_iff.mp checked
        obtain ⟨_, densityDecoded, checked⟩ := Option.bind_eq_some_iff.mp checked
        cases checked
        refine ⟨fields, signatureValue, signatureFields, fieldsRead, frameRead,
          signatureRead, listed, ?_⟩
        intro name exponents member
        simp only [signatureDimensions, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with same | same | same | same
        all_goals cases same
        · exact ⟨length, lengthRead, DimensionSource.exponents_exact.mp lengthDecoded⟩
        · exact ⟨state, stateRead, DimensionSource.exponents_exact.mp stateDecoded⟩
        · exact ⟨diffusion, diffusionRead, DimensionSource.exponents_exact.mp diffusionDecoded⟩
        · exact ⟨density, densityRead, DimensionSource.exponents_exact.mp densityDecoded⟩
      · contradiction
    · contradiction

def type? (bits : Nat) (kind : String) (value : Value) : Option Dimensions.Exponents := do
  let f ← object? ["kind","dimension"] value
  literal? kind (← field? f "kind")
  exponents? bits (← field? f "dimension")

/-- A FEM quantity type is bound to its original kind and seven-axis dimension field. -/
def ExactQuantityType (bits : Nat) (kind : String) (input : Value) (result : Dimensions.Exponents) : Prop :=
  ∃ fields, input = .object fields ∧ List.Perm (fields.map Prod.fst) ["kind", "dimension"] ∧
    field? fields "kind" = some (.string kind) ∧
    ∃ dimension, field? fields "dimension" = some dimension ∧
      DimensionSource.ExactExponents bits dimension result

private theorem literal_exact {kind : String} {input : Value} {result : Unit} :
    literal? kind input = some result ↔ input = .string kind := by
  cases result
  cases input <;> simp [literal?, eq_comm]

theorem quantityType_exact {bits kind input result} :
    type? bits kind input = some result ↔ ExactQuantityType bits kind input result := by
  cases input with
  | object fields =>
    by_cases keys : List.Perm (fields.map Prod.fst) ["kind", "dimension"]
    · simp [type?, ExactQuantityType, object?, keys, Option.bind_eq_some_iff, literal_exact,
        DimensionSource.exponents_exact]
    · simp [type?, ExactQuantityType, object?, keys]
  | _ => simp [type?, ExactQuantityType, object?]

def integral? (bits d : Nat) (value : Value) : Option IntegralClaim := do
  let f ← object? ["format","base","context","energy_type","output_type"] value
  literal? "scicert-fem-typed-integral-claim/0.1" (← field? f "format")
  some ⟨← GeoLean.FEM.Source.Integral.Wire.claim? bits d (← field? f "base"),
    ← declaration? bits (← field? f "context"),← type? bits "magnitude" (← field? f "energy_type"),
    ← type? bits "difference" (← field? f "output_type")⟩

def mean? (bits d : Nat) (value : Value) : Option MeanClaim := do
  let f ← object? ["format","procedure","context","energy_type","output_type"] value
  literal? "scicert-fem-typed-mean-claim/0.1" (← field? f "format")
  some ⟨← GeoLean.Statistics.FEMMeanSource.boxClaim? bits d (← field? f "procedure"),
    ← declaration? bits (← field? f "context"),← type? bits "magnitude" (← field? f "energy_type"),
    ← type? bits "difference" (← field? f "output_type")⟩

def dimension? (value : Value) : Option Nat := do
  let f ← object? ["format","base","context","energy_type","output_type"] value
  let b ← field? f "base"
  let fields ← object? ["format","family","density","output_radius"] b
  let family ← object? ["format","model","candidate_coefficients","energy_radius"] (← field? fields "family")
  let model ← object? ["dimension","coordinate_system","points","cells","diffusion","parameter_count","load_coefficients","parameter_box"] (← field? family "model")
  natural? 3 (← field? model "dimension")

def meanDimension? (value : Value) : Option Nat := do
  let f ← object? ["format","procedure","context","energy_type","output_type"] value
  GeoLean.Statistics.FEMMeanSource.boxDimension? (← field? f "procedure")

#print axioms declaration_axes_sound
#print axioms quantityType_exact

end GeoLean.Scientific.TypedFEMSource
