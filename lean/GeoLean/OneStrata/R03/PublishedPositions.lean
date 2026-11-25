import GeoLean.OneStrata.R03.PriorContradiction

/-! OneStrata R03 displayed position rows, checked against the original
decimal producer outputs and the verifier-selected chart and prior. -/
namespace GeoLean.OneStrata.R03.PublishedPositions

open GeoLean.Wire
open GeoLean.Proof.OneStrataUseSource (CheckedSection Interval Position)
open PriorContradiction (Originals CheckedInputs CheckedEnvelope EnvelopeFields
  AblationRequest ablationLimits calendarDomain effective roster?)

structure Display where
  depth : ℚ
  weight : ℚ
  raw : ℚ
  adjusted : ℚ
  producerInterval : Interval
  adoptedWindow : Option Interval
  effectiveBounds : Interval
  deriving DecidableEq

abbrev Roster := List (Nat × Display)

private def number? := Fields.rational? 8192

private def endpoints? : Value → Option Interval
  | .array [lower, upper] => do return ⟨← number? lower, ← number? upper⟩
  | _ => none

private def display? (value : Value) : Option Display := do
  let fields ← Fields.object? ["depth_m", "weight", "raw_bp_years", "producer_monotone_bp_years",
    "producer_interval_bp_years", "registered_prior_window_bp_years", "effective_prior_bounds_bp_years"] value
  let adopted ← fields.lookup "registered_prior_window_bp_years"
  let window ← match adopted with
    | .null => some none
    | band => some <$> endpoints? band
  return ⟨← fields.lookup "depth_m" >>= number?, ← fields.lookup "weight" >>= number?,
    ← fields.lookup "raw_bp_years" >>= number?, ← fields.lookup "producer_monotone_bp_years" >>= number?,
    ← fields.lookup "producer_interval_bp_years" >>= endpoints?, window,
    ← fields.lookup "effective_prior_bounds_bp_years" >>= endpoints?⟩

def published? (envelope : EnvelopeFields) : Option Roster :=
  envelope.1.lookup "positions" >>= roster? display?

def originalRows? (request : AblationRequest) (modelDomain : Interval) (windows : List (Nat × Interval))
    (positions : List Position) : Option Roster := do
  let domain := calendarDomain request.chart modelDomain
  positions.mapM fun source => do
    let weight ← request.weights.lookup source.index
    let ages := request.chart.calendarPosition source
    let point := effective request.chart domain windows source
    return (source.index, ⟨point.depth, weight, ages.rawAge, ages.adjustedAge,
      ages.reportedInterval, windows.lookup source.index, point.band⟩)

structure Checked {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    {inputs : CheckedInputs producer original} (_envelope : CheckedEnvelope inputs) where
  published : Roster
  reconstructed : Roster
  reportRead : Fields.decodeBytes (fun value => inputs.envelope? value >>= published?)
    original.report ablationLimits = some published
  originalRowsRead : originalRows? inputs.ablation producer.producer.domain inputs.windows
    producer.observed.positions = some reconstructed
  sameRows : published.Perm reconstructed

private def before (first second : Nat × Display) : Bool :=
  decide (first.1 ≤ second.1)

/-- A display keeps both endpoints even for an empty clipped prior window.
The independent arithmetic check determines its effect on feasibility. -/
def check {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    {inputs : CheckedInputs producer original} (envelope : CheckedEnvelope inputs) : Option (Checked envelope) := do
  let ⟨published, reportRead⟩ ← envelope.select published?
  let ⟨reconstructed, originalRowsRead⟩ ←
    (originalRows? inputs.ablation producer.producer.domain inputs.windows producer.observed.positions).attach
  if same : published.mergeSort before = reconstructed.mergeSort before then
    have fromSorted : (published.mergeSort before).Perm reconstructed := by
      rw [same]
      exact List.mergeSort_perm reconstructed before
    return ⟨published, reconstructed, reportRead, originalRowsRead,
      (List.mergeSort_perm published before).symm.trans fromSorted⟩
  else none

end GeoLean.OneStrata.R03.PublishedPositions
