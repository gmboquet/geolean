import GeoLean.Coupling.WaterCarbonFeedbackModel

/-! Bind the feedback opening stock to the selected receiver configuration and
require both registered controls to use the same original baseline. This
projection does not validate the stock ledger or a continuous trajectory. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackStock

open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Approved Original)
open GeoLean.Wire GeoLean.Wire.Fields

inductive State where
  | water
  | carbon
  deriving DecidableEq, Repr

structure Opening where
  controlled : State
  initialCarbon : ℚ

private def at? (value : Value) (name : String) : Option Value := do
  let .object fields := value | none
  field? fields name

private def controlled? : Value → Option State
  | .string "receiving-water-volume" => some .water
  | .string "dissolved-carbon-stock" => some .carbon
  | _ => none

def decodeOpening (selected : Value) (receiver : String) (value : Value) : Option Opening := do
  let .string format ← at? value "format" | none
  let gross := format == "scicert-water-carbon-stock-configuration/3"
  let byCell := gross || format == "scicert-water-carbon-stock-configuration/2"
  guard (byCell || format == "scicert-water-carbon-stock-configuration/1")
  let scheduled := (at? value "balance_schedule").isSome
  guard (!scheduled || gross)
  let concentration := if byCell then "dissolved_carbon_concentrations_kg_c_m3"
    else "dissolved_carbon_concentration_kg_c_m3"
  let exchange := if gross then "gross_nonlateral_fluxes" else "other_net_exchange_kg_c"
  let fields ← object? (["format", "compartment", "receiving_cells", "receiver_input_sha256",
    "time_datum", "window", "initial_stock_kg_c", concentration, exchange] ++
    if scheduled then ["balance_schedule"] else []) value
  field? fields "receiver_input_sha256" >>= literal? receiver
  let _ ← ["compartment", "time_datum", "window"].mapM fun name => do
    let original ← at? selected name
    let configured ← field? fields name
    guard (original = configured)
  let controlled ← at? selected "perturbed_state" >>= controlled?
  let amount ← field? fields "initial_stock_kg_c" >>= rational? 4096
  guard (0 ≤ amount)
  return ⟨controlled, amount⟩

def carbonOpening (controlled : State) (operands : WaterCarbonFeedbackModel.Operands) : ℚ :=
  match controlled with
  | .water => operands.peerOpening
  | .carbon => operands.controlOpening

def waterOpening (controlled : State) (operands : WaterCarbonFeedbackModel.Operands) : ℚ :=
  match controlled with
  | .water => operands.controlOpening
  | .carbon => operands.peerOpening

structure Checked {approved : Approved} {selection measurement : Original} {limits : Limits}
    {field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits}
    {selected : WaterCarbonFeedbackModel.Selection} {sources : WaterCarbonFeedbackModel.Originals}
    (model : WaterCarbonFeedbackModel.Checked field selected sources) (configuration : Original) where
  opening : Opening
  configurationPin : configuration.measuredDigest = selected.configuration
  decoded : decodeBytes (decodeOpening field.selectedValue selected.receiver) configuration.bytes limits =
    some opening
  agrees : opening.initialCarbon = carbonOpening opening.controlled model.operands

inductive Failure where
  | configurationIdentity | configurationRejected | openingMismatch
  deriving DecidableEq, Repr

def check {approved : Approved} {selection measurement : Original} {limits : Limits}
    {field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits}
    {selected : WaterCarbonFeedbackModel.Selection} {sources : WaterCarbonFeedbackModel.Originals}
    (model : WaterCarbonFeedbackModel.Checked field selected sources) (configuration : Original) :
    Except Failure (Checked model configuration) :=
  if pin : configuration.measuredDigest = selected.configuration then
    match decoded : decodeBytes (decodeOpening field.selectedValue selected.receiver) configuration.bytes limits with
    | none => .error .configurationRejected
    | some opening =>
      if agrees : opening.initialCarbon = carbonOpening opening.controlled model.operands then
        .ok ⟨opening, pin, decoded, agrees⟩
      else .error .openingMismatch
  else .error .configurationIdentity

/-- Reuse the configuration's original parse equation when admitting the
opening. The old and staged checkers share the same value projection. -/
def Checked.fromValue {approved : Approved} {selection measurement : Original} {limits : Limits}
    {field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits}
    {selected : WaterCarbonFeedbackModel.Selection} {sources : WaterCarbonFeedbackModel.Originals}
    {model : WaterCarbonFeedbackModel.Checked field selected sources} {configuration : Original}
    {value : Value} {opening : Opening}
    (pin : configuration.measuredDigest = selected.configuration)
    (decoded : decodeBytes some configuration.bytes limits = some value)
    (projected : decodeOpening field.selectedValue selected.receiver value = some opening)
    (agrees : opening.initialCarbon = carbonOpening opening.controlled model.operands) :
    Checked model configuration :=
  ⟨opening, pin, by
    unfold decodeBytes at decoded ⊢
    cases parsed : parseBytes configuration.bytes limits with
    | error reason =>
        simp only [parsed] at decoded
        contradiction
    | ok actual =>
        simp only [parsed, Option.some.injEq] at decoded
        simpa only [parsed, decoded] using projected,
    agrees⟩

theorem Checked.fromValue_exact {approved : Approved} {selection measurement : Original} {limits : Limits}
    {field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits}
    {selected : WaterCarbonFeedbackModel.Selection} {sources : WaterCarbonFeedbackModel.Originals}
    {model : WaterCarbonFeedbackModel.Checked field selected sources} {configuration : Original}
    {value : Value} {opening : Opening}
    (pin : configuration.measuredDigest = selected.configuration)
    (decoded : decodeBytes some configuration.bytes limits = some value)
    (projected : decodeOpening field.selectedValue selected.receiver value = some opening)
    (agrees : opening.initialCarbon = carbonOpening opening.controlled model.operands) :
    check model configuration = .ok (Checked.fromValue pin decoded projected agrees) := by
  let checked := Checked.fromValue pin decoded projected agrees
  have obtained : decodeBytes (decodeOpening field.selectedValue selected.receiver) configuration.bytes limits =
      some opening := checked.decoded
  simp only [check, dif_pos pin]
  split
  · rename_i missing
    rw [obtained] at missing
    contradiction
  · rename_i actual found
    have same : actual = opening := Option.some.inj (found.symm.trans obtained)
    subst actual
    simp only [dif_pos agrees, Checked.fromValue]

theorem Checked.original {approved : Approved} {selection measurement : Original} {limits : Limits}
    {field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits}
    {selected : WaterCarbonFeedbackModel.Selection} {sources : WaterCarbonFeedbackModel.Originals}
    {model : WaterCarbonFeedbackModel.Checked field selected sources} {configuration : Original}
    (checked : Checked model configuration) :
    ∃ value, Grammar.ByteDocument configuration.bytes value ∧
      Grammar.Admissible limits configuration.bytes value ∧
      decodeOpening field.selectedValue selected.receiver value = some checked.opening ∧
      checked.opening.initialCarbon = carbonOpening checked.opening.controlled model.operands := by
  obtain ⟨value, original, admissible, projection⟩ := decodeBytes_sound checked.decoded
  exact ⟨value, original, admissible, projection, checked.agrees⟩

structure Trial where
  approved : Approved
  selection : Original
  measurement : Original
  limits : Limits
  field : WaterCarbonFeedbackOriginals.Checked approved selection measurement limits
  selected : WaterCarbonFeedbackModel.Selection
  sources : WaterCarbonFeedbackModel.Originals
  model : WaterCarbonFeedbackModel.Checked field selected sources
  configuration : Original
  stock : Checked model configuration

structure Baseline where
  transfer : String
  receiver : String
  configuration : String
  model : String
  protocol : String
  request : String
  trajectory : String
  water : ℚ
  carbon : ℚ
  deriving DecidableEq

def Trial.baseline (trial : Trial) : Baseline :=
  ⟨trial.selected.transfer, trial.selected.receiver, trial.selected.configuration, trial.selected.model,
    trial.approved.protocol, trial.selected.baselineRequest, trial.selected.baselineTrajectory,
    waterOpening trial.stock.opening.controlled trial.model.operands, trial.stock.opening.initialCarbon⟩

def CommonBaseline (water carbon : Trial) : Prop :=
  water.stock.opening.controlled = .water ∧ carbon.stock.opening.controlled = .carbon ∧
  water.baseline = carbon.baseline ∧ water.configuration.bytes = carbon.configuration.bytes ∧
  water.sources.protocol.bytes = carbon.sources.protocol.bytes ∧
  water.sources.baselineRequest.bytes = carbon.sources.baselineRequest.bytes ∧
  water.sources.baselineTrajectory.bytes = carbon.sources.baselineTrajectory.bytes ∧
  water.selected.changedRequest ≠ carbon.selected.changedRequest ∧
  water.selected.changedTrajectory ≠ carbon.selected.changedTrajectory

instance (water carbon : Trial) : Decidable (CommonBaseline water carbon) := by
  unfold CommonBaseline
  infer_instance

def checkBoth (water carbon : Trial) : Option (PLift (CommonBaseline water carbon)) :=
  if same : CommonBaseline water carbon then some ⟨same⟩ else none

theorem checkBoth_accepts (water carbon : Trial) :
    (checkBoth water carbon).isSome = true ↔ CommonBaseline water carbon := by
  unfold checkBoth
  split <;> simp_all

theorem CommonBaseline.same_stock {water carbon : Trial} (same : CommonBaseline water carbon) :
    water.model.operands.peerOpening = carbon.model.operands.controlOpening := by
  have amount : water.stock.opening.initialCarbon = carbon.stock.opening.initialCarbon :=
    congrArg Baseline.carbon same.2.2.1
  have first := water.stock.agrees
  have second := carbon.stock.agrees
  rw [same.1] at first
  rw [same.2.1] at second
  exact first.symm.trans (amount.trans second)

end GeoLean.Coupling.WaterCarbonFeedbackStock
