import GeoLean.Coupling.WaterCarbonFeedbackStock

/-! Decode the exact vector field for registered Water–Carbon feedback.
The authenticated model defines the ODE used for each endpoint enclosure. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackDynamics

open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Original decodeUsing)
open GeoLean.Coupling.WaterCarbonFeedbackStock (Trial)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Wire GeoLean.Wire.Fields Set

private def waterName := "receiving-water-volume"
private def carbonName := "dissolved-carbon-stock"
private def waterUnit : List Int := [3, 0, 0, 0, 0, 0, 0]
private def carbonUnit : List Int := [0, 1, 0, 0, 0, 0, 0]
private def timeUnit : List Int := [0, 0, 1, 0, 0, 0, 0]

structure Coordinate where
  domain : Band
  scale : ℚ
  deriving DecidableEq

structure Term where
  waterPower : Nat
  carbonPower : Nat
  coefficient : ℚ
  deriving DecidableEq

structure Model where
  water : Coordinate
  carbon : Coordinate
  waterTerms : List Term
  carbonTerms : List Term
  deriving DecidableEq

private def coordinate? (name : String) (unit : List Int) (value : Value) : Option Coordinate := do
  let fields ← object? ["name", "unit", "domain", "error_scale"] value
  field? fields "name" >>= literal? name
  guard (field? fields "unit" = some (.array (unit.map Value.integer)))
  let .array [lower, upper] ← field? fields "domain" | none
  let lo ← rational? 48 lower
  let hi ← rational? 48 upper
  let scale ← field? fields "error_scale" >>= rational? 48
  guard (0 ≤ lo ∧ lo < hi ∧ 0 < scale)
  return ⟨(lo, hi), scale⟩

private def term? (targetUnit : List Int) (value : Value) : Option Term := do
  let fields ← object? ["coefficient", "unit", "powers"] value
  let .array [water, carbon] ← field? fields "powers" | none
  let w ← natural? 5 water
  let c ← natural? 5 carbon
  guard (w + c ≤ 5)
  let derivative := List.zipWith (· - ·) targetUnit timeUnit
  let monomial := List.zipWith (fun a b => (w : Int) * a + (c : Int) * b) waterUnit carbonUnit
  let unit := List.zipWith (· - ·) derivative monomial
  guard (unit.all (fun exponent => decide (-127 ≤ exponent ∧ exponent ≤ 127)))
  guard (field? fields "unit" = some (.array (unit.map Value.integer)))
  let coefficient ← field? fields "coefficient" >>= rational? 48
  guard (coefficient ≠ 0)
  return ⟨w, c, coefficient⟩

private def equation? (name : String) (unit : List Int) (peerPower : Term → Nat)
    (value : Value) : Option (List Term) := do
  let fields ← object? ["derivative_of", "terms"] value
  field? fields "derivative_of" >>= literal? name
  let .array originalTerms ← field? fields "terms" | none
  guard (originalTerms.length ≤ 32)
  let terms ← originalTerms.mapM (term? unit)
  guard ((terms.map fun term => (term.waterPower, term.carbonPower)).Nodup)
  guard (terms.any fun term => decide (0 < peerPower term))
  return terms

def decodeModel (datum : String) (value : Value) : Option Model := do
  guard (Graph.digestSyntax datum)
  let fields ← object? ["format", "spatial_scope", "time_datum", "time_unit", "states", "rhs"] value
  field? fields "format" >>= literal? "scicert-nonlinear-coupled-ode/1"
  field? fields "spatial_scope" >>= literal? "lumped-no-spatial-discretization"
  field? fields "time_datum" >>= literal? datum
  field? fields "time_unit" >>= literal? "s"
  let .array [water, carbon] ← field? fields "states" | none
  let .array [waterRate, carbonRate] ← field? fields "rhs" | none
  return ⟨← coordinate? waterName waterUnit water, ← coordinate? carbonName carbonUnit carbon,
    ← equation? waterName waterUnit Term.carbonPower waterRate,
    ← equation? carbonName carbonUnit Term.waterPower carbonRate⟩

def Term.eval (term : Term) (point : ℚ × ℚ) : ℚ :=
  term.coefficient * point.1 ^ term.waterPower * point.2 ^ term.carbonPower

noncomputable def Term.evalReal (term : Term) (point : ℝ × ℝ) : ℝ :=
  (term.coefficient : ℝ) * point.1 ^ term.waterPower * point.2 ^ term.carbonPower

def Model.rhs (model : Model) (point : ℚ × ℚ) : ℚ × ℚ :=
  ((model.waterTerms.map (·.eval point)).sum, (model.carbonTerms.map (·.eval point)).sum)

noncomputable def Model.rhsReal (model : Model) (point : ℝ × ℝ) : ℝ × ℝ :=
  ((model.waterTerms.map (·.evalReal point)).sum, (model.carbonTerms.map (·.evalReal point)).sum)

private theorem eval_sum_cast (terms : List Term) (w c : ℚ) :
    (((terms.map (·.eval (w, c))).sum : ℚ) : ℝ) =
      (terms.map (·.evalReal ((w : ℝ), (c : ℝ)))).sum := by
  induction terms with
  | nil => simp
  | cons term rest ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]
    simp [Term.eval, Term.evalReal]

theorem Model.rhs_cast (model : Model) (w c : ℚ) :
    model.rhsReal ((w : ℝ), (c : ℝ)) = (((model.rhs (w, c)).1 : ℝ), ((model.rhs (w, c)).2 : ℝ)) := by
  exact Prod.ext (eval_sum_cast model.waterTerms w c).symm (eval_sum_cast model.carbonTerms w c).symm

def Model.inDomain (model : Model) (point : ℝ × ℝ) : Prop :=
  point.1 ∈ realBand model.water.domain ∧ point.2 ∈ realBand model.carbon.domain

def selectedDatum? (value : Value) : Option String := do
  let .object fields := value | none
  let .string datum ← field? fields "time_datum" | none
  return datum

structure Checked (selectedPin datum : String) (original : Original) (limits : Limits) where
  model : Model
  identity : original.measuredDigest = selectedPin
  decoded : decodeBytes (decodeModel datum) original.bytes limits = some model

inductive Failure where
  | modelIdentity | selectedDatum | modelRejected
  deriving DecidableEq, Repr

def check (selectedPin datum : String) (original : Original) (limits : Limits) :
    Except Failure (Checked selectedPin datum original limits) :=
  if identity : original.measuredDigest = selectedPin ∧ Graph.digestSyntax selectedPin = true then
    match decoded : decodeBytes (decodeModel datum) original.bytes limits with
    | none => .error .modelRejected
    | some model => .ok ⟨model, identity.1, decoded⟩
  else .error .modelIdentity

/-- Reuse the exact vector-field parse at the registered time datum. -/
def Checked.fromValue {selectedPin datum : String} {original : Original} {limits : Limits}
    {value : Value} {model : Model}
    (identity : original.measuredDigest = selectedPin)
    (decoded : decodeBytes some original.bytes limits = some value)
    (projection : decodeModel datum value = some model) : Checked selectedPin datum original limits :=
  ⟨model, identity, (decodeUsing decoded (decodeModel datum)).trans projection⟩

theorem Checked.exact {selectedPin datum original limits}
    (admitted : Checked selectedPin datum original limits) (syntaxOk : Graph.digestSyntax selectedPin = true) :
    check selectedPin datum original limits = .ok admitted := by
  cases admitted with
  | mk model identity decoded =>
    simp only [check, dif_pos (And.intro identity syntaxOk)]
    split
    · rename_i missing
      rw [decoded] at missing
      contradiction
    · rename_i actual found
      have equal : actual = model := Option.some.inj (found.symm.trans decoded)
      subst actual
      rfl

theorem Checked.original {selectedPin datum : String} {original : Original} {limits : Limits}
    (checked : Checked selectedPin datum original limits) :
    original.measuredDigest = selectedPin ∧ ∃ value, Grammar.ByteDocument original.bytes value ∧
      Grammar.Admissible limits original.bytes value ∧ decodeModel datum value = some checked.model :=
  ⟨checked.identity, decodeBytes_sound checked.decoded⟩

structure TrialDynamics (trial : Trial) (original : Original) where
  datum : String
  fieldDatum : selectedDatum? trial.field.selectedValue = some datum
  checked : Checked trial.selected.model datum original trial.limits

def checkTrial (trial : Trial) (original : Original) : Except Failure (TrialDynamics trial original) := do
  match fieldDatum : selectedDatum? trial.field.selectedValue with
  | none => .error .selectedDatum
  | some datum =>
    let checked ← check trial.selected.model datum original trial.limits
    return ⟨datum, fieldDatum, checked⟩

theorem TrialDynamics.exact {trial original} (admitted : TrialDynamics trial original)
    (syntaxOk : Graph.digestSyntax trial.selected.model = true) :
    checkTrial trial original = .ok admitted := by
  cases admitted with
  | mk datum fieldDatum checked =>
    unfold checkTrial
    split
    · rename_i missing
      rw [fieldDatum] at missing
      contradiction
    · rename_i actual found
      have equal : actual = datum := Option.some.inj (found.symm.trans fieldDatum)
      subst actual
      simp only [checked.exact syntaxOk, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Retain the original document and the vector-field projection at the
datum of this checked trial. -/
def TrialDynamics.fromOriginal (trial : Trial) (original : Original) :
    Option {admitted : TrialDynamics trial original // checkTrial trial original = .ok admitted} := do
  let ⟨datum, fieldDatum⟩ ← (selectedDatum? trial.field.selectedValue).attach
  if pin : original.measuredDigest = trial.selected.model ∧ Graph.digestSyntax trial.selected.model = true then
    let ⟨value, decoded⟩ ← (decodeBytes some original.bytes trial.limits).attach
    let ⟨_, projected⟩ ← (decodeModel datum value).attach
    let checked := Checked.fromValue pin.1 decoded projected
    let admitted : TrialDynamics trial original := ⟨datum, fieldDatum, checked⟩
    return ⟨admitted, admitted.exact pin.2⟩
  else none

end GeoLean.Coupling.WaterCarbonFeedbackDynamics
