import GeoLean.Dynamics.ShallowWaterFlux
import GeoLean.Language.V1.Parser
import GeoLean.Proof.OneStrataDecimal
import GeoLean.Wire.Fields
import GeoLean.Wire.CanonicalValue
import GeoLean.Wire.ValueEquality

/-! Check the registered typed model, finite volume request, mesh and witness.
The explicit source check recognizes the closed SI surface-water program fragment.
Both routes rely on host measurements of the selected original bytes. -/
namespace GeoLean.Dynamics.ShallowWaterOriginals

open GeoLean.Wire
open ShallowWaterFlux

private abbrev Object := List (String × Value)
private abbrev Dimension := List Int

private def depthDim : Dimension := [1, 0, 0, 0, 0, 0, 0]
private def timeDim : Dimension := [0, 0, 1, 0, 0, 0, 0]
private def dischargeDim : Dimension := [2, 0, -1, 0, 0, 0, 0]
private def momentumDim : Dimension := [3, 0, -2, 0, 0, 0, 0]
private def gravityDim : Dimension := [1, 0, -2, 0, 0, 0, 0]
private def speedDim : Dimension := [1, 0, -1, 0, 0, 0, 0]
private def scalarDim : Dimension := [0, 0, 0, 0, 0, 0, 0]
private def totalMomentumDim : Dimension := [3, 0, -1, 0, 0, 0, 0]

private def q? := Fields.rational? 1024
private def wirePrefix := "scicert-physical-shallow-water-"
private def failurePrefix := "PHYSICAL_SHALLOW_WATER_"

structure Pins where
  source : String
  model : String
  request : String
  mesh : String
  witness : String

private def text? : Value → Option String
  | .string value => if value.isEmpty then none else some value
  | _ => none

private def label (row : Object) (key : String) : Option String :=
  Fields.field? row key >>= text?

private def named (row : Object) (key expected : String) : Option Unit :=
  Fields.field? row key >>= Fields.literal? expected

private def same (first second : Value) : Bool :=
  Canonical.valueEq (Canonical.normalize first) (Canonical.normalize second)

private def dimensions (dim : Dimension) : Value := .array (dim.map Value.integer)

/-- Retain the signed digits in kernel-reducible form throughout the
1024-bit admitted rational range. -/
private def encodeQ (q : ℚ) : Value :=
  let sign := if q.num < 0 then ['-'] else []
  let digits (value : Nat) := Nat.toDigitsCore 10 309 value []
  .string (String.mk (sign ++ digits q.num.natAbs ++ '/' :: digits q.den))
private def encodeNumbers (values : List ℚ) : Value := .array (values.map encodeQ)
private def encodeCell (c : Cell) : Value := encodeNumbers [c.depth, c.discharge]

private def quantity (n : ℚ) (dim : Dimension) : Value :=
  .object [("value", encodeQ n), ("dimension", dimensions dim)]

private def valueOf (value : Value) (dim : Dimension) : Option ℚ := do
  let row ← Fields.object? ["value", "dimension"] value
  guard (same (← Fields.field? row "dimension") (dimensions dim))
  Fields.field? row "value" >>= q?

private def quantityAt (row : Object) (key : String) (dim : Dimension) : Option ℚ :=
  Fields.field? row key >>= fun value => valueOf value dim

private def ref (name : String) : Value :=
  .object [("kind", .string "reference"), ("name", .string name)]

private def constant (n : ℚ) (dim : Dimension) : Value :=
  .object [("kind", .string "constant"), ("value", quantity n dim)]

private def derivative (state axis : String) : Value :=
  .object [("kind", .string "derivative"), ("state", .string state), ("variable", .string axis), ("order", .integer 1)]

private def binary (kind : String) (a b : Value) : Value :=
  .object [("kind", .string kind), ("left", a), ("right", b)]

private def divide (a b : Value) : Value :=
  .object [("kind", .string "divide"), ("numerator", a), ("denominator", b)]

private def negate (a : Value) : Value :=
  .object [("kind", .string "negate"), ("value", a)]

private def momentum : Value :=
  let depth := ref "depth"
  let discharge := ref "discharge"
  let pressure := binary "multiply" (binary "multiply" (ref "gravity") depth) depth
  binary "subtract" (ref "momentum_flux")
    (binary "add" (divide (binary "multiply" discharge discharge) depth) (divide pressure (constant 2 scalarDim)))

private def pde (field flow : String) : Value :=
  binary "subtract" (derivative field "t") (negate (derivative flow "x"))

private def stateDimensions : List (String × Dimension) :=
  [("depth", depthDim), ("discharge", dischargeDim), ("momentum_flux", momentumDim)]

private def state? (value : Value) : Option String := do
  let row ← Fields.object? ["name", "dimension"] value
  let name ← label row "name"
  let dim ← stateDimensions.lookup name
  guard (same (← Fields.field? row "dimension") (dimensions dim))
  return name

private def residualClass (value : Value) : Option Nat := do
  let row ← Fields.object? ["name", "family", "expression"] value
  let _ ← label row "name"
  let family ← label row "family"
  let expr ← Fields.field? row "expression"
  if family = "constitutive" ∧ same expr momentum then
    return 2
  guard (family = "pde")
  if same expr (pde "depth" "discharge") then return 0
  if same expr (pde "discharge" "momentum_flux") then return 1
  none

private def domain (value : Value) : Option (String × (ℚ × ℚ)) := do
  let row ← Fields.object? ["name", "variable", "dimension", "lower", "upper"] value
  let _ ← label row "name"
  let axis ← label row "variable"
  guard (axis = "x" ∨ axis = "t")
  let dim := if axis = "x" then depthDim else timeDim
  guard (same (← Fields.field? row "dimension") (dimensions dim))
  let left ← quantityAt row "lower" dim
  let right ← quantityAt row "upper" dim
  guard (left < right)
  return (axis, (left, right))

private def fixedState (expression : Value) (name : String) (dim : Dimension) : Option ℚ := do
  let row ← Fields.object? ["kind", "left", "right"] expression
  named row "kind" "subtract"
  guard (same (← Fields.field? row "left") (ref name))
  let literal ← Fields.field? row "right" >>= Fields.object? ["kind", "value"]
  named literal "kind" "constant"
  quantityAt literal "value" dim

private inductive Constraint where
  | openingDepth (depth : ℚ)
  | openingDischarge (discharge : ℚ)
  | leftWall
  | rightWall

private def condition (start : ℚ) (space : ℚ × ℚ) (value : Value) : Option Constraint := do
  let row ← Fields.object? ["name", "kind", "expression", "at", "tolerance"] value
  guard (same (← Fields.field? row "tolerance") .null)
  let kind ← label row "kind"
  let name ← label row "name"
  let expr ← Fields.field? row "expression"
  let point ← Fields.field? row "at"
  if kind = "initial" then
    guard (same point (.object [("t", quantity start timeDim)]))
    if name = "initial_depth" then return .openingDepth (← fixedState expr "depth" depthDim)
    guard (name = "initial_discharge")
    return .openingDischarge (← fixedState expr "discharge" dischargeDim)
  guard (kind = "boundary" ∧ (← fixedState expr "discharge" dischargeDim) = 0)
  if same point (.object [("x", quantity space.1 depthDim)]) then return .leftWall
  guard (same point (.object [("x", quantity space.2 depthDim)]))
  return .rightWall

private structure Model where
  id : String
  space : ℚ × ℚ
  time : ℚ × ℚ
  gravity : ℚ
  speed : ℚ
  opening : Cell

private def model? (pins : Pins) (value : Value) : Option Model := do
  let row ← Fields.object? ["format", "model_id", "source_sha256", "states", "parameters",
    "domains", "residuals", "constraints", "couplings", "time_variable", "shallow_water_grid"] value
  named row "format" "scicert-language-physical-model/1"
  let id ← label row "model_id"
  named row "source_sha256" pins.source
  named row "time_variable" "t"
  let .array [] ← Fields.field? row "couplings" | none
  let states ← Fields.field? row "states" >>= Fields.array? state?
  guard (List.Perm states (stateDimensions.map Prod.fst))
  let .array [parameter] ← Fields.field? row "parameters" | none
  let parameter ← Fields.object? ["name", "dimension", "value"] parameter
  named parameter "name" "gravity"
  guard (same (← Fields.field? parameter "dimension") (dimensions gravityDim))
  let gravity ← quantityAt parameter "value" gravityDim
  let domains ← Fields.field? row "domains" >>= Fields.array? domain
  guard (List.Perm (domains.map Prod.fst) ["x", "t"])
  let space ← domains.lookup "x"
  let time ← domains.lookup "t"
  let residuals ← Fields.field? row "residuals" >>= Fields.array? residualClass
  guard (List.Perm residuals [0, 1, 2])
  let conditions ← Fields.field? row "constraints" >>= Fields.array? (condition time.1 space)
  let [height] := conditions.filterMap (fun c => match c with | .openingDepth q => some q | _ => none) | none
  let [flow] := conditions.filterMap (fun c => match c with | .openingDischarge q => some q | _ => none) | none
  let [()] := conditions.filterMap (fun c => match c with | .leftWall => some () | _ => none) | none
  let [()] := conditions.filterMap (fun c => match c with | .rightWall => some () | _ => none) | none
  let grid ← Fields.field? row "shallow_water_grid" >>= Fields.object? ["mesh_sha256", "signal_speed"]
  named grid "mesh_sha256" pins.mesh
  let speed ← quantityAt grid "signal_speed" speedDim
  guard (0 < height ∧ 0 < gravity ∧ 0 < speed)
  return ⟨id, space, time, gravity, speed, ⟨height, flow⟩⟩

private def sourceLimits : GeoLean.Language.V1.Parser.Limits :=
  { GeoLean.Language.V1.Parser.defaultLimits with
    maxSourceBytes := 65536, maxTokens := 4096, maxNumericDigits := 72 }

private abbrev Kind := GeoLean.Language.V1.Parser.TokenKind

/-- The admitted closed SI expression forms, with exact typed parameters substituted during comparison. -/
private def sourceTemplate : String := r#"
    domain = {x: {start: __x0 [m], end: __x1 [m]}, t: {start: __t0 [s], end: __t1 [s]}};
    state depth: Quantity<"m">;
    state discharge: Quantity<"m^2/s">;
    state momentum_flux: Quantity<"m^3/s^2">;
    parameter gravity: Quantity<"m/s^2"> = __gravity [m/s^2];
    equation water = dt(depth) == -partial(discharge, x);
    equation momentum = dt(discharge) == -partial(momentum_flux, x);
    constitutive_laws = {hydrostatic: {field: "momentum_flux",
        value: (discharge * discharge) / depth + gravity * depth * depth / 2}};
    initial = {depth: __depth [m], discharge: __flow [m^2/s]};
    boundaries = {left: {at: {x: __x0 [m]}, residual: discharge - __zero [m^2/s]},
                   right: {at: {x: __x1 [m]}, residual: discharge - __zero [m^2/s]}};
    shallow_water = {mesh_sha256: __mesh, signal_speed: __speed [m/s]};
}
"#

private def decimal := GeoLean.Proof.OneStrataDecimal.decimalText?

private def takeSourceNumber : List Kind → Option (ℚ × List Kind)
  | .number text :: rest => (decimal text).map (·, rest)
  | .symbol "-" :: .number text :: rest => (decimal text).map (fun q => (-q, rest))
  | .symbol "+" :: .number text :: rest => (decimal text).map (·, rest)
  | _ => none

private def matchesTokens (numbers : List (String × ℚ)) (mesh : String) :
    List Kind → List Kind → Bool
  | [], actual => actual.isEmpty
  | token :: rest, actual =>
    let selected := match token with
      | .word name => numbers.lookup name
      | _ => none
    match selected with
    | some expected =>
      match takeSourceNumber actual with
      | some (value, tail) => value == expected && matchesTokens numbers mesh rest tail
      | none => false
    | none =>
      let expected := if token == .word "__mesh" then .text mesh else token
      match actual with
      | head :: tail => head == expected && matchesTokens numbers mesh rest tail
      | [] => false

private def members : List Kind → List Kind → List (List Kind) → Option (List (List Kind))
  | [.symbol "}", .eof], [], seen => some seen.reverse
  | .symbol ";" :: rest, member, seen => do
    guard (!member.isEmpty)
    members rest [] (member.reverse :: seen)
  | token :: rest, member, seen => members rest (token :: member) seen
  | [], _, _ => none

private def consumeMembers (numbers : List (String × ℚ)) (mesh : String) :
    List (List Kind) → List (List Kind) → Bool
  | [], remaining => remaining.isEmpty
  | pattern :: rest, remaining =>
    match remaining.partition (matchesTokens numbers mesh pattern) with
    | ([_], others) => consumeMembers numbers mesh rest others
    | _ => false

private def sourceBody : List Kind → Option (String × List Kind)
  | .word "model" :: .word name :: .symbol "{" :: rest => some (name, rest)
  | .word "let" :: .word "result" :: .symbol "=" :: rest => do
    let (_, .symbol ";" :: .word "model" :: .word name :: .symbol "{" :: body) ← takeSourceNumber rest | none
    return (name, body)
  | _ => none

/-- Independently bind the original authored equations, units, domain, initial and reflecting data
to the typed shallow-water model in the explicit closed SI fragment. -/
def sourceMatches (pins : Pins) (original : List UInt8) (typed : Value) : Bool := (do
  let model ← model? pins typed
  let tokens ← GeoLean.Language.V1.Parser.lex sourceLimits original
  let (header, rest) ← GeoLean.Language.V1.Parser.parseHeader tokens
  guard (header.language = "1.0" ∧ !header.version.isEmpty)
  let (name, body) ← sourceBody (rest.map (·.kind))
  guard (name = model.id ∧ !GeoLean.Language.V1.Parser.keyword name)
  let expected ← GeoLean.Language.V1.Parser.lex sourceLimits sourceTemplate.toUTF8.data.toList
  let patterns ← members (expected.map (·.kind)) [] []
  let observed ← members body [] []
  let numbers := [("__x0", model.space.1), ("__x1", model.space.2), ("__t0", model.time.1),
    ("__t1", model.time.2), ("__gravity", model.gravity), ("__depth", model.opening.depth),
    ("__flow", model.opening.discharge), ("__speed", model.speed), ("__zero", 0)]
  guard (consumeMembers numbers pins.mesh patterns observed)
  pure () : Option Unit).isSome

private def pairwiseIncreasing : List ℚ → Bool
  | [] | [_] => true
  | first :: second :: tail => decide (first < second) && pairwiseIncreasing (second :: tail)

private def roster (maximum : Nat) (span : ℚ × ℚ) (value : Value) : Option (List ℚ) := do
  let coordinates ← Fields.array? q? value
  guard (2 ≤ coordinates.length ∧ coordinates.length ≤ maximum ∧ pairwiseIncreasing coordinates)
  guard (coordinates.head? = some span.1 ∧ coordinates.getLast? = some span.2)
  return coordinates

private def cell? (value : Value) : Option Cell := do
  let .array [h, q] := value | none
  return ⟨← q? h, ← q? q⟩

private abbrev exact (q : ℚ) : Prop := q.num.natAbs < 2 ^ 1024 ∧ q.den < 2 ^ 1024

private def boundedCells (cells : List Cell) : Option Unit := do
  for cell in cells do
    guard (exact cell.depth ∧ exact cell.discharge)

private def sub (a b : Cell) : Cell := ⟨a.depth - b.depth, a.discharge - b.discharge⟩
private def scale (factor : ℚ) (a : Cell) : Cell := ⟨factor * a.depth, factor * a.discharge⟩
private def add (a b : Cell) : Cell := ⟨a.depth + b.depth, a.discharge + b.discharge⟩

private def inventory (widths : List ℚ) (row : List Cell) : Option Cell :=
  (widths.zip row).foldlM (fun previous (width, cell) => do
    let contribution := scale width cell
    let next := add previous contribution
    boundedCells [contribution, next]
    return next) ⟨0, 0⟩

private structure Step where
  interval : ℚ × ℚ
  courant : ℚ
  faces : List Cell
  residuals : List Cell
  boundary : Cell
  change : Cell

private def step (model : Model) (widths : List ℚ) (interval : ℚ × ℚ) (old new : List Cell)
    (oldTotal newTotal : Cell) : Option Step := do
  let first ← old.head?
  let last ← old.getLast?
  let velocities := old.map (fun cell => |cell.discharge| / cell.depth)
  let maxVelocity := velocities.foldl max 0
  let maxDepth := (old.map (·.depth)).foldl max 0
  let margin := model.speed - maxVelocity
  guard (velocities.all (fun value => decide (exact value)) ∧
    exact margin ∧ exact (margin * margin) ∧ exact (model.gravity * maxDepth))
  guard (0 ≤ margin ∧ model.gravity * maxDepth ≤ margin * margin)
  let minimumWidth := widths.foldl min (← widths.head?)
  let duration := interval.2 - interval.1
  let courant := duration * model.speed / minimumWidth
  guard (courant ≤ 1 ∧ exact duration ∧ exact (duration * model.speed) ∧ exact courant)
  let states := first.reflected :: (old ++ [last.reflected])
  let faces := (states.zip states.tail).map (fun (left, right) => rusanov model.gravity model.speed left right)
  let changes := (widths.zip (old.zip new)).map (fun (width, (before, after)) => scale width (sub after before))
  let left ← faces.head?
  let right ← faces.getLast?
  let faceChanges := faces.tail.zip changes
  let depthResiduals := signedRowResiduals duration left.depth
    (faceChanges.map (fun (face, change) => (face.depth, change.depth)))
  let momentumResiduals := signedRowResiduals duration left.discharge
    (faceChanges.map (fun (face, change) => (face.discharge, change.discharge)))
  let residuals := (depthResiduals.zip momentumResiduals).map (fun (h, q) => (⟨h, q⟩ : Cell))
  let boundary := scale duration (sub left right)
  let change := sub newTotal oldTotal
  boundedCells (faces ++ changes ++ residuals ++ [boundary, change])
  return ⟨interval, courant, faces, residuals, boundary, change⟩

private def encodeStep (step : Step) : Value := .object [
  ("interval_s", encodeNumbers [step.interval.1, step.interval.2]),
  ("maximum_courant_number", encodeQ step.courant),
  ("face_flux_depth_discharge_si", .array (step.faces.map encodeCell)),
  ("cell_depth_discharge_residuals_si", .array (step.residuals.map encodeCell)),
  ("signed_wall_change_si", encodeCell step.boundary),
  ("inventory_change_si", encodeCell step.change)]

private def issue (code : String) : Value :=
  .object [("code", .string (failurePrefix ++ code))]

private def badBalance (index : Nat) : Value :=
  .object [("code", .string (failurePrefix ++ "BALANCE")), ("step", .integer index)]

private def body (pins : Pins) (model : Model) (totals : List Cell)
    (steps : List Step) (violations : List Value) : Value := .object [
  ("format", .string (wirePrefix ++ "review/1")),
  ("profile", .string "cartesian-fully-wet-shallow-water-rusanov/v1"),
  ("mesh_sha256", .string pins.mesh), ("witness_sha256", .string pins.witness),
  ("gravity_m_per_s2", encodeQ model.gravity), ("signal_speed_m_per_s", encodeQ model.speed),
  ("inventory_dimensions", .array [dimensions [2, 0, 0, 0, 0, 0, 0], dimensions totalMomentumDim]),
  ("face_flux_dimensions", .array [dimensions dischargeDim, dimensions momentumDim]),
  ("inventory_si", .array (totals.map encodeCell)),
  ("steps", .array (steps.map encodeStep)), ("violations", .array violations),
  ("candidate_verified", .bool violations.isEmpty), ("discrete_balance_established", .bool violations.isEmpty),
  ("native_proof_established", .bool false), ("continuous_dynamics_enclosure_established", .bool false),
  ("discretization_error_bound_established", .bool false), ("physical_qualification_established", .bool false)]

/-- Compute the exact signed review on the original whole rectangular grid.
Dry values return a reported rejection with no evaluated flux steps. -/
def assess (pins : Pins) (modelOriginal requestOriginal meshOriginal witnessOriginal : Value) : Option Value := do
  let model ← model? pins modelOriginal
  let request ← Fields.object? ["format", "model", "model_source_sha256", "model_digest",
    "mesh_sha256", "witness_sha256", "time_levels_s"] requestOriginal
  named request "format" (wirePrefix ++ "request/1")
  for (role, expected) in [("model", model.id), ("model_source_sha256", pins.source), ("model_digest", pins.model),
                           ("mesh_sha256", pins.mesh), ("witness_sha256", pins.witness)] do
    named request role expected
  guard (pins.mesh ≠ pins.witness)
  let mesh ← Fields.object? ["format", "faces_m"] meshOriginal
  named mesh "format" (wirePrefix ++ "mesh/1")
  let coordinates ← Fields.field? mesh "faces_m" >>= roster 129 model.space
  let schedule ← Fields.field? request "time_levels_s"
  let time ← roster 64 model.time schedule
  let witness ← Fields.object? ["format", "model_digest", "mesh_sha256", "time_levels_s", "cell_depth_discharge_si"]
    witnessOriginal
  named witness "format" (wirePrefix ++ "witness/1")
  named witness "model_digest" pins.model
  named witness "mesh_sha256" pins.mesh
  guard (same (← Fields.field? witness "time_levels_s") schedule)
  let widths := (coordinates.zip coordinates.tail).map (fun (left, right) => right - left)
  guard (widths.all (fun width => decide (exact width)))
  let rows ← Fields.field? witness "cell_depth_discharge_si" >>= Fields.array? (Fields.array? cell?)
  guard (rows.length = time.length ∧ rows.all (fun row => row.length == widths.length))
  let opening ← rows.head?
  let totals ← rows.mapM (inventory widths)
  let initialized := opening.all (fun cell => decide (cell = model.opening))
  let startIssues := if initialized then [] else [issue "INITIAL"]
  let (steps, violations) ← if rows.any (fun row => row.any (fun cell => decide (cell.depth ≤ 0))) then
      pure ([], startIssues ++ [issue "WET_SUPPORT"])
    else do
      let inputs := (time.zip time.tail).zip ((rows.zip rows.tail).zip (totals.zip totals.tail))
      let steps ← inputs.mapM fun (interval, ((old, new), (oldTotal, newTotal))) =>
        step model widths interval old new oldTotal newTotal
      let bad := steps.zipIdx.filterMap fun (record, index) =>
        if record.residuals.all (fun residual => decide (residual = (⟨0, 0⟩ : Cell))) &&
            decide (record.boundary = record.change) then none
        else some (badBalance index)
      pure (steps, startIssues ++ bad)
  return .object [
    ("status", .string (if violations.isEmpty then "LOCAL_DECISION_VERIFIED" else "REJECTED")),
    ("verification_scope", .string "exact-balance-of-the-declared-fully-wet-flat-bed-finite-volume-witness"),
    ("request_sha256", .string pins.request), ("physical_model_digest", .string pins.model),
    ("shallow_water", body pins model totals steps violations)]

/-- Relate the independently selected SciCert report to the full original
kernel calculation, including every signed local and global residual. -/
def matchesReview (pins : Pins) (model request mesh witness expected : Value) : Bool :=
  ((assess pins model request mesh witness).map (fun value => same value expected)).getD false

end GeoLean.Dynamics.ShallowWaterOriginals
