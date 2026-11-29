import GeoLean.RiverFormation.R03.MigrationOriginals
import Mathlib.Data.Nat.Sqrt

/-! Replay the projected migration comparison with exact rational bounds.
The caller supplies measured original identities and an independently selected receipt.
Signature verification and field qualification belong to the enclosing case. -/
namespace GeoLean.RiverFormation.R03.MigrationReceipt

open GeoLean.Wire MigrationGate MigrationPolyline MigrationOriginals

private def roundingScale : Nat := 1000000

private def rootSteps (n : Nat) : Nat → Nat → Nat
  | 0, guess => guess
  | fuel + 1, guess =>
    let next := (guess + n / guess) / 2
    if next < guess then rootSteps n fuel next else guess

private theorem rootSteps_eq (n fuel guess : Nat) (enough : guess ≤ fuel) :
    rootSteps n fuel guess = Nat.sqrt.iter n guess := by
  induction fuel generalizing guess with
  | zero =>
    have zeroGuess : guess = 0 := Nat.eq_zero_of_le_zero enough
    subst guess
    rw [rootSteps, Nat.sqrt.iter]
    simp
  | succ fuel ih =>
    rw [rootSteps, Nat.sqrt.iter]
    split
    · exact ih _ (by omega)
    · rfl

/-- A structurally recursive form of the same integer root permits closed kernel checks. -/
def floorRoot (n : Nat) : Nat :=
  if n ≤ 1 then n else
    let guess := 1 <<< (n.log2 / 2 + 1)
    rootSteps n guess guess

theorem floorRoot_exact (n : Nat) : floorRoot n = n.sqrt := by
  unfold floorRoot Nat.sqrt
  split
  · rfl
  · exact rootSteps_eq _ _ _ (Nat.le_refl _)

/-- Use the exact rational root when it exists and the enclosing micrometre cell otherwise. -/
def lengthBand (gate : Gate) : Band :=
  let squared := gate.squaredLength
  let numerator := squared.num.toNat
  let denominator := squared.den
  let a := floorRoot numerator
  let b := floorRoot denominator
  if a ^ 2 = numerator ∧ b ^ 2 = denominator then
    let exactLength := mkRat a b
    ⟨exactLength, exactLength⟩
  else
    let lower := floorRoot (numerator * roundingScale ^ 2 / denominator)
    ⟨mkRat lower roundingScale, mkRat (lower + 1) roundingScale⟩

def checkedLength (gate : Gate) : Option Band :=
  let band := lengthBand gate
  if 0 ≤ band.lower ∧ 0 < band.upper ∧
      band.lower ^ 2 ≤ gate.squaredLength ∧ gate.squaredLength ≤ band.upper ^ 2 then some band
  else none

theorem checkedLength_contains {gate : Gate} {band : Band} {length : ℝ}
    (accepted : checkedLength gate = some band) (nonnegative : 0 ≤ length)
    (squared : length ^ 2 = (gate.squaredLength : ℝ)) : band.Contains length := by
  unfold checkedLength at accepted
  dsimp only at accepted
  split at accepted
  · next checked =>
    cases accepted
    exact length_contains nonnegative checked.1 squared checked.2.2 checked.2.1.le
  · contradiction

def station? (row : GateRow) (length : Band) (placement : Placement) : Option Band :=
  (stationFraction row.gate placement.lines).bind fun fraction =>
  (placement.radii.lookup row.id).join.bind fun radius =>
  let band := station length fraction radius
  if 0 < band.lower ∧ band.upper < length.lower then some band else none

theorem station_from_placement {row : GateRow} {placement : Placement} {length band : Band}
    (accepted : station? row length placement = some band) :
    ∃ fraction radius, stationFraction row.gate placement.lines = some fraction ∧
      placement.radii.lookup row.id = some (some radius) ∧ 0 < fraction ∧ fraction < 1 ∧
      band = station length fraction radius ∧ 0 < band.lower ∧ band.upper < length.lower := by
  simp only [station?, Option.bind_eq_some_iff] at accepted
  obtain ⟨fraction, support, radius, radiusFound, interior⟩ := accepted
  have fractionInside := (station_exact.mp support).2
  cases found : placement.radii.lookup row.id with
  | none => simp [found] at radiusFound
  | some foundRadius =>
    have radiusExact : foundRadius = some radius := by simpa only [found, Option.join] using radiusFound
    split at interior
    · next within =>
      cases interior
      exact ⟨fraction, radius, support, congrArg some radiusExact, fractionInside.1, fractionInside.2.1,
        rfl, within.1, within.2⟩
    · contradiction

theorem station_from_placement_contains {row : GateRow} {placement : Placement} {length band : Band}
    {physicalLength error : ℝ} {fraction radius : ℚ}
    (accepted : station? row length placement = some band) (measured : length.Contains physicalLength)
    (support : stationFraction row.gate placement.lines = some fraction)
    (radiusInput : placement.radii.lookup row.id = some (some radius))
    (errorBound : -(radius : ℝ) ≤ error ∧ error ≤ radius) :
    band.Contains (physicalLength * (fraction : ℝ) + error) := by
  obtain ⟨f', r', derived, checkedRadius, positive, _, equation, _, _⟩ := station_from_placement accepted
  have sameFraction := Option.some.inj (derived.symm.trans support)
  have sameRadius := Option.some.inj (Option.some.inj (checkedRadius.symm.trans radiusInput))
  subst f'
  subst r'
  rw [equation]
  exact station_contains measured positive.le errorBound

structure Stations where
  baseline : Option Band
  forecast : Option Band
  followup : Option Band

def Stations.entries (stations : Stations) : List (String × Option Band) :=
  [("baseline", stations.baseline), ("forecast", stations.forecast), ("followup", stations.followup)]

def Stations.unresolved (stations : Stations) : List String :=
  stations.entries.filterMap fun (role, band) => if band.isSome then none else some role

def gateStations (prepared : Prepared) (row : GateRow) (length : Band) : Stations :=
  ⟨station? row length prepared.baseline.placement, station? row length prepared.forecast.placement,
    station? row length prepared.followup.placement⟩

inductive Status where
  | unresolved | overlap | within | adverse
  deriving DecidableEq, Repr

structure Metrics where
  observedDisplacement : Band
  forecastDisplacement : Band
  forecastError : Band
  persistenceError : Band
  improvement : Band
  normalized : Band
  relative : Option Band
  decision : Decision

def metrics (row : GateRow) (baseline forecast followup : Band) : Metrics :=
  let candidate := absoluteError forecast followup
  let persistence := absoluteError baseline followup
  ⟨followup.sub baseline, forecast.sub baseline, candidate, persistence, persistence.sub candidate,
    candidate.normalized row.scale,
    if 0 < persistence.lower then some (relativeGain candidate persistence) else none,
    compare baseline forecast followup row.scale row.maximumError row.minimumImprovement⟩

def gateMetrics (row : GateRow) (stations : Stations) : Option Metrics := do
  let baseline ← stations.baseline
  let forecast ← stations.forecast
  let followup ← stations.followup
  return metrics row baseline forecast followup

def status : Option Metrics → Status
  | none => .unresolved
  | some result => match result.decision with
    | .within => .within
    | .adverse => .adverse
    | .openEvidence => .overlap

inductive Outcome where
  | openEvidence | within | adverse
  deriving DecidableEq, Repr

def outcome (gates : List Status) : Outcome :=
  if gates.contains .adverse then .adverse
  else if gates.all (· == .within) then .within
  else .openEvidence

theorem outcome_within_exact {gates : List Status} :
    outcome gates = .within ↔ ∀ gate ∈ gates, gate = .within := by
  constructor
  · intro accepted
    unfold outcome at accepted
    split at accepted
    · contradiction
    · split at accepted
      · next all => simpa [List.all_eq_true] using all
      · contradiction
  · intro all
    have noAdverse : Status.adverse ∉ gates := by
      intro found
      have := all .adverse found
      contradiction
    have allWithin : gates.all (· == Status.within) = true := by simpa [List.all_eq_true] using all
    simp [outcome, noAdverse, allWithin]

theorem metrics_within_sound {row : GateRow} {baseline forecast followup : Band} {b f o : ℝ}
    (base : baseline.Contains b) (pred : forecast.Contains f) (after : followup.Contains o)
    (scalePositive : 0 < row.scale) (admitted : status (some (metrics row baseline forecast followup)) = .within) :
    |f - o| / (row.scale : ℝ) ≤ (row.maximumError : ℝ) ∧
      0 < |b - o| ∧ (row.minimumImprovement : ℝ) ≤ 1 - |f - o| / |b - o| := by
  have decision : compare baseline forecast followup row.scale row.maximumError row.minimumImprovement = .within := by
    unfold status metrics at admitted
    dsimp only at admitted
    split at admitted
    · assumption
    all_goals contradiction
  exact compare_within_sound base pred after scalePositive decision

theorem metrics_adverse_sound {row : GateRow} {baseline forecast followup : Band} {b f o : ℝ}
    (base : baseline.Contains b) (pred : forecast.Contains f) (after : followup.Contains o)
    (scalePositive : 0 < row.scale) (rejected : status (some (metrics row baseline forecast followup)) = .adverse) :
    (row.maximumError : ℝ) < |f - o| / (row.scale : ℝ) ∨
      (0 < |b - o| ∧ 1 - |f - o| / |b - o| < (row.minimumImprovement : ℝ)) := by
  have decision : compare baseline forecast followup row.scale row.maximumError row.minimumImprovement = .adverse := by
    unfold status metrics at rejected
    dsimp only at rejected
    split at rejected <;> first | assumption | contradiction
  exact compare_adverse_sound base pred after scalePositive decision

theorem metrics_enclose {row : GateRow} {baseline forecast followup : Band} {b f o : ℝ}
    (base : baseline.Contains b) (pred : forecast.Contains f) (after : followup.Contains o)
    (scalePositive : 0 < row.scale) :
    let result := metrics row baseline forecast followup
    result.observedDisplacement.Contains (o - b) ∧ result.forecastDisplacement.Contains (f - b) ∧
      result.forecastError.Contains |f - o| ∧ result.persistenceError.Contains |b - o| ∧
      result.improvement.Contains (|b - o| - |f - o|) ∧ result.normalized.Contains (|f - o| / (row.scale : ℝ)) ∧
      (∀ relative, result.relative = some relative →
        0 < |b - o| ∧ relative.Contains (1 - |f - o| / |b - o|)) := by
  have forecastError := Band.absolute_contains (Band.sub_contains pred after)
  have persistenceError := Band.absolute_contains (Band.sub_contains base after)
  refine ⟨Band.sub_contains after base, Band.sub_contains pred base, forecastError, persistenceError,
    Band.sub_contains persistenceError forecastError, Band.normalized_contains forecastError scalePositive, ?_⟩
  intro relative selected
  unfold metrics at selected
  dsimp only at selected
  split at selected
  · next nonzero =>
    have positive : (0 : ℝ) < (absoluteError baseline followup).lower := by exact_mod_cast nonzero
    cases selected
    exact ⟨positive.trans_le persistenceError.1,
      relativeGain_contains forecastError persistenceError (le_max_left _ _) nonzero⟩
  · contradiction

private def rationalValue (q : ℚ) : Value :=
  let sign := if q.num < 0 then ['-'] else []
  .string (String.mk (sign ++ Canonical.decimal q.num.natAbs ++ '/' :: Canonical.decimal q.den))

private def bandValue (band : Band) : Value :=
  .array [rationalValue band.lower, rationalValue band.upper]

private def strings (items : List String) : Value := .array (items.map Value.string)

private def statusName : Status → String
  | .unresolved => "OPEN_UNRESOLVED_GATE_SUPPORT"
  | .overlap => "OPEN_CRITERIA_OVERLAP"
  | .within => "CONDITIONAL_WITHIN_LIMITS"
  | .adverse => "ADVERSE"

private def outcomeName : Outcome → String
  | .openEvidence => "OPEN"
  | .within => "CONDITIONAL_WITHIN_LIMITS"
  | .adverse => "ADVERSE"

private def metricFields (stations : Stations) : Option Metrics → List (String × Value)
  | none => [("unresolved_roles", strings stations.unresolved)]
  | some result =>
    [("observed_displacement_m", bandValue result.observedDisplacement),
      ("forecast_displacement_m", bandValue result.forecastDisplacement),
      ("forecast_absolute_error_m", bandValue result.forecastError),
      ("persistence_absolute_error_m", bandValue result.persistenceError),
      ("persistence_improvement_m", bandValue result.improvement),
      ("normalized_forecast_error", bandValue result.normalized),
      ("relative_persistence_improvement", (result.relative.map bandValue).getD .null)]

def gateValue (row : GateRow) (stations : Stations) (result : Option Metrics) : Value :=
  .object ([("gate_id", .string row.id), ("normalization_m", rationalValue row.scale),
    ("maximum_normalized_error", rationalValue row.maximumError),
    ("minimum_relative_improvement", rationalValue row.minimumImprovement),
    ("station_intervals_m", .object (stations.entries.filterMap fun (role, band) =>
      band.map fun bounds => (role, bandValue bounds))),
    ("status", .string (statusName (status result)))] ++ metricFields stations result)

def compareGate (prepared : Prepared) (row : GateRow) : Option (Status × Value) := do
  let length ← checkedLength row.gate
  let stations := gateStations prepared row length
  let result := gateMetrics row stations
  return (status result, gateValue row stations result)

private def originsValue (placement : Placement) : Value :=
  strings (Canonical.sortSteps (fun a b => decide (a ≤ b)) placement.origins.length placement.origins)

def comparisonValue (doc : Documents) (prepared : Prepared) : Option Value := do
  let gates ← prepared.chart.gates.mapM (compareGate prepared)
  return .object [
    ("format", .string "scicert-river-r03-migration-comparison/1"),
    ("status", .string (outcomeName (outcome (gates.map Prod.fst)))),
    ("reach_id", .string prepared.chart.reach), ("projected_crs", .string prepared.chart.crs),
    ("request_sha256", .string doc.request.measuredDigest),
    ("originals", .object ([("chart", doc.chart), ("baseline", doc.baseline),
      ("forecast", doc.forecast), ("followup", doc.followup)].map fun (role, original) =>
        (role, .string original.measuredDigest))),
    ("origin_sha256s", .object [("baseline", originsValue prepared.baseline.placement),
      ("forecast", originsValue prepared.forecast.placement), ("followup", originsValue prepared.followup.placement)]),
    ("forecast_issued_s", .integer prepared.forecast.issue), ("forecast_horizon_s", .integer prepared.forecast.horizon),
    ("followup_acquired_s", .array [.integer prepared.followup.first, .integer prepared.followup.last]),
    ("followup_available_s", .integer prepared.followup.available), ("gates", .array (gates.map Prod.snd)),
    ("forecast_issue_authenticated", .bool false), ("registration_and_stage_validated", .bool false),
    ("outlet_switch_established", .bool false), ("field_qualification_established", .bool false)]

/-- Match the independently selected receipt to the complete canonical report of the original geometry. -/
def replay (doc : Documents) (expected : List String) (archive : String)
    (receipt : Original) (expectedReceipt : String) (limits : Limits) : Option Prepared :=
  if receipt.measuredDigest ≠ expectedReceipt ∨ !Graph.digestSyntax expectedReceipt ∨
      expectedReceipt ∈ doc.pins ∨ expectedReceipt = archive ∨
      (doc.all.map (·.bytes.length)).sum + receipt.bytes.length > limits.bytes then none
  else
    (reopen doc expected archive limits).bind fun prepared =>
    (comparisonValue doc prepared).bind fun value =>
    (Canonical.canonicalEncode value limits).toOption.bind fun bytes =>
    if receipt.bytes = bytes then some prepared else none

theorem receipt_exact {doc : Documents} {expected : List String} {archive expectedReceipt : String}
    {receipt : Original} {limits : Limits} {prepared : Prepared}
    (accepted : replay doc expected archive receipt expectedReceipt limits = some prepared) :
    reopen doc expected archive limits = some prepared ∧ receipt.measuredDigest = expectedReceipt ∧
    ∃ value, comparisonValue doc prepared = some value ∧ receipt.bytes = Canonical.candidate value ∧
      parseBytes receipt.bytes limits = .ok (Canonical.normalize value) := by
  unfold replay at accepted
  split at accepted
  · contradiction
  · next valid =>
    simp only [Option.bind_eq_some_iff] at accepted
    obtain ⟨actual, original, value, compared, bytes, encoded, matched⟩ := accepted
    split at matched
    · next identical =>
      cases matched
      have recodes : Canonical.canonicalEncode value limits = .ok bytes := by
        cases enc : Canonical.canonicalEncode value limits <;> simp_all [Except.toOption]
      have canonical := Canonical.canonicalEncode_sound recodes
      exact ⟨original, by by_contra mismatch; exact valid (.inl mismatch), value, compared,
        identical.trans canonical.1, identical ▸ canonical.2⟩
    · contradiction

end GeoLean.RiverFormation.R03.MigrationReceipt
