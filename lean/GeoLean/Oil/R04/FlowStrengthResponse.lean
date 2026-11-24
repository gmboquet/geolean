import GeoLean.Coupling.ReactionConstitutiveBalance
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Mechanical strength on one registered affine branch under a flow-only
control. Continuous solver enclosures and chart applicability are premises
from the authenticated coupling report, separate from field deformation. -/
namespace GeoLean.Oil.R04.FlowStrengthResponse

open GeoLean.Coupling.ReactionConstitutiveBalance (Band Affine)
open GeoLean.Wire GeoLean.Wire.Fields

inductive Direction where
  | increase
  | decrease
  | unresolved
  deriving DecidableEq, Repr

def direction (difference : Band) : Direction :=
  if 0 < difference.lower then .increase
  else if difference.upper < 0 then .decrease
  else .unresolved

private theorem direction_decrease {difference : Band}
    (accepted : direction difference = .decrease) : difference.upper < 0 := by
  unfold direction at accepted
  split at accepted
  · contradiction
  · split at accepted
    · assumption
    · contradiction

structure Run where
  initial : Band
  final : Band
  initialFlow : ℚ
  tube : List Band

def Run.InBranch (run : Run) (domain : Band) : Prop :=
  run.initial.Inside domain ∧ run.final.Inside domain ∧ run.tube ≠ [] ∧
    ∀ step ∈ run.tube, step.Inside domain

instance (run : Run) (domain : Band) : Decidable (run.InBranch domain) := by
  unfold Run.InBranch
  infer_instance

structure Effects where
  baselineStrength : Band
  flowStrength : Band
  response : Band
  decision : Direction
  deriving DecidableEq

def effects (law : Affine) (baseline flow : Run) : Effects :=
  let before := law.range baseline.final
  let after := law.range flow.final
  let response := after.sub before
  ⟨before, after, response, direction response⟩

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  protocol : Original
  chart : Original
  law : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.protocol.measuredDigest, documents.chart.measuredDigest,
    documents.law.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  material : String

structure Parsed where
  law : Affine
  domain : Band
  baseline : Run
  flow : Run
  flowShift : ℚ
  report : Effects
  sourceStatus : String

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def matchField (first second : Value) (name : String) : Option Unit := do
  let expected ← at? first name
  let actual ← at? second name
  same (expected = actual)

private def band? (bits : Nat) : Value → Option Band
  | .array [lo, hi] => do
    let low ← rational? bits lo
    let high ← rational? bits hi
    same (low ≤ high)
    return ⟨low, high⟩
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  same (Graph.digestSyntax digest = true)
  return digest

private def direction? : Value → Option Direction
  | .string "INCREASE" => some .increase
  | .string "DECREASE" => some .decrease
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def context := ["source_case", "destination_case", "material_id", "time_datum"]
private def modelPins := ["model_sha256", "law_sha256", "balances_sha256", "chart_sha256"]
private def runPins := ["request_sha256", "trajectory_sha256"]
private def roles := ["baseline", "reaction", "flow"]

private def run? (protocol roster enclosures : Value) (role : String) : Option Run := do
  let selected ← at? roster role
  let source ← at? enclosures role
  let _ ← runPins.mapM (matchField selected source)
  let solver ← at? source "solver_report"
  matchField protocol solver "horizon"
  same (at? solver "continuous_enclosure_established" = some (.bool true))
  let initial ← at? source "initial"
  let extent ← at? initial "reaction_extent" >>= band? 4096
  let flow ← at? initial "flow_m3_s" >>= band? 4096
  same (extent.lower = extent.upper ∧ flow.lower = flow.upper)
  let final ← at? source "final" >>= fun state => at? state "reaction_extent" >>= band? 4096
  let tube ← at? source "reaction_tube" >>= array? (band? 4096)
  same (at? solver "stages_checked" = some (.integer (Int.ofNat tube.length)))
  return ⟨extent, final, flow.lower, tube⟩

private def strength? (runs : Value) (role : String) : Option Band := do
  let projected ← at? runs role
  at? projected "projection_status" >>= literal? "ENCLOSED"
  let checks ← at? projected "domain_checks" >>= object? ["initial", "final", "reaction_tube"]
  let _ ← ["initial", "final", "reaction_tube"].mapM fun name => field? checks name >>= literal? "WITHIN_DOMAIN"
  at? projected "final_properties" >>= fun values => at? values "strength_pa" >>= band? 8192

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes some documents.request.bytes limits
  let protocol ← decodeBytes some documents.protocol.bytes limits
  let chart ← decodeBytes some documents.chart.bytes limits
  let law ← decodeBytes some documents.law.bytes limits
  let report ← decodeBytes some documents.report.bytes limits
  let _ ← object? ["format", "protocol_sha256", "runs"] request
  at? request "format" >>= literal? "scicert-reaction-properties-request/1"
  at? request "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  let roster ← at? request "runs"
  let ordered ← object? roles roster
  let otherPins ← ordered.flatMapM fun (_, row) => do
    let fields ← object? runPins row
    fields.mapM fun (_, value) => digest? value
  at? protocol "format" >>= literal? "scicert-reaction-properties-protocol/1"
  at? protocol "destination_case" >>= literal? "OIL"
  let sourceCase ← at? protocol "source_case" >>= text?
  same (sourceCase ∈ ["CARBON", "OIL", "MINERALS"])
  at? protocol "material_id" >>= literal? selected.material
  at? protocol "law_sha256" >>= literal? documents.law.measuredDigest
  at? protocol "chart_sha256" >>= literal? documents.chart.measuredDigest
  let external ← ["model_sha256", "balances_sha256", "time_datum"].mapM (fun key => at? protocol key >>= digest?)
  same ((documents.pins ++ otherPins ++ external).Nodup)
  let horizon ← at? protocol "horizon" >>= band? 96
  same (horizon.lower < horizon.upper)
  let branch ← at? protocol "branch" >>= text?
  same (branch ∈ ["loading", "unloading"])
  let shift ← at? protocol "shifts" >>= fun shifts => at? shifts "flow_m3_s" >>= rational? 4096
  same (shift ≠ 0)
  let _ ← object? (["format", "control_volume_id", "frame", "volume_m3"] ++ context) chart
  at? chart "format" >>= literal? "scicert-reaction-properties-chart/1"
  let _ ← context.mapM (matchField protocol chart)
  let volume ← at? chart "volume_m3" >>= rational? 96
  same (0 < volume)
  let _ ← object? ["format", "material_id", "chart_sha256", "branches"] law
  at? law "format" >>= literal? "scicert-reaction-properties-constitutive/1"
  let _ ← ["material_id", "chart_sha256"].mapM (matchField protocol law)
  let branches ← at? law "branches" >>= object? ["loading", "unloading"]
  let body ← field? branches branch
  let domain ← at? body "domain" >>= band? 96
  same (0 ≤ domain.lower ∧ domain.lower < domain.upper ∧ domain.upper ≤ 1)
  let strength ← at? body "observables" >>= fun fields => at? fields "strength_pa" >>= object? ["intercept", "slope"]
  let calibrated : Affine := ⟨← field? strength "intercept" >>= rational? 96,
    ← field? strength "slope" >>= rational? 96⟩
  same (0 < (calibrated.range domain).lower)
  at? report "format" >>= literal? "scicert-reaction-properties-result/1"
  at? report "link_id" >>= literal? "L-REACTION-PROPERTIES"
  at? report "request_sha256" >>= literal? documents.request.measuredDigest
  at? report "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  let _ ← (context ++ modelPins ++ ["branch", "horizon"]).mapM (matchField protocol report)
  same ((at? report "chart").map Canonical.normalize = some (Canonical.normalize chart) ∧
    (at? report "run_originals").map Canonical.normalize = some (Canonical.normalize roster))
  let status ← at? report "status" >>= text?
  same (status ∈ ["OPEN", "REJECTED"])
  let enclosures ← at? report "coupled_runs"
  at? enclosures "format" >>= literal? "scicert-reaction-flow-run-enclosures/1"
  let _ ← ["model_sha256", "time_datum", "horizon"].mapM (matchField protocol enclosures)
  let enclosureRuns ← at? enclosures "runs"
  let baseline ← run? protocol roster enclosureRuns "baseline"
  let flow ← run? protocol roster enclosureRuns "flow"
  let properties ← at? report "constitutive"
  at? properties "format" >>= literal? "scicert-reaction-properties-projection-result/1"
  let _ ← ["law_sha256", "branch", "material_id", "chart_sha256", "time_datum", "horizon",
    "balances_sha256"].mapM (matchField protocol properties)
  let reportDomain ← at? properties "branch_domain" >>= band? 96
  same (reportDomain = domain)
  let runs ← at? properties "runs"
  let before ← strength? runs "baseline"
  let after ← strength? runs "flow"
  let responses ← at? report "responses" >>= fun fields => at? fields "flow_on_material_properties"
  let response ← at? responses "strength_pa" >>= object? ["enclosure", "direction"]
  return ⟨calibrated, domain, baseline, flow, shift,
    ⟨before, after, ← field? response "enclosure" >>= band? 8192, ← field? response "direction" >>= direction?⟩, status⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  fields_exact : decodeScope selected documents limits = some parsed
  control_exact : parsed.flow.initial = parsed.baseline.initial ∧
    parsed.flow.initialFlow = parsed.baseline.initialFlow + parsed.flowShift
  tubes_on_branch : parsed.baseline.InBranch parsed.domain ∧ parsed.flow.InBranch parsed.domain
  effects_exact : parsed.report = effects parsed.law parsed.baseline parsed.flow

inductive Failure where
  | originalMismatch
  | scopeRejected
  | flowControlMismatch
  | tubeOutsideBranch
  | responseMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if control : parsed.flow.initial = parsed.baseline.initial ∧
            parsed.flow.initialFlow = parsed.baseline.initialFlow + parsed.flowShift then
          if support : parsed.baseline.InBranch parsed.domain ∧ parsed.flow.InBranch parsed.domain then
            if exact : parsed.report = effects parsed.law parsed.baseline parsed.flow then
              .ok ⟨parsed, original, decoded, control, support, exact⟩
            else .error .responseMismatch
          else .error .tubeOutsideBranch
        else .error .flowControlMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.strengthResponse_enclosed {selected documents limits}
    (checked : Checked selected documents limits) {baseline flow : ℚ}
    (before : checked.parsed.baseline.final.Contains baseline) (after : checked.parsed.flow.final.Contains flow) :
    checked.parsed.report.response.Contains
      (checked.parsed.law.atExtent flow - checked.parsed.law.atExtent baseline) := by
  rw [checked.effects_exact]
  exact Band.sub_contains (checked.parsed.law.range_encloses after) (checked.parsed.law.range_encloses before)

/-- The original declared decrease is strict over all admitted rational endpoints. -/
theorem Checked.strictDecrease_sound {selected documents limits}
    (checked : Checked selected documents limits) {baseline flow : ℚ}
    (before : checked.parsed.baseline.final.Contains baseline) (after : checked.parsed.flow.final.Contains flow)
    (decrease : checked.parsed.report.decision = .decrease) :
    checked.parsed.law.atExtent flow < checked.parsed.law.atExtent baseline := by
  have enclosed := checked.strengthResponse_enclosed before after
  rw [checked.effects_exact] at enclosed decrease
  exact sub_neg.mp (enclosed.2.trans_lt (direction_decrease decrease))

#print axioms Checked.strengthResponse_enclosed
#print axioms Checked.strictDecrease_sound
end GeoLean.Oil.R04.FlowStrengthResponse
