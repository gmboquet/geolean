import GeoLean.Wire.Fields
import Mathlib.Algebra.Order.Field.Rat

/-! Exact steady saturated Darcy flow along a one-dimensional path of constant
area. Each layer has constant hydraulic conductivity and effective porosity.
The head boundary values determine the common signed Darcy flux. Transit times
are advective and describe flow through the full path. -/

namespace GeoLean.Hydrogeology.DarcyTravel

structure Layer where
  length : ℚ
  conductivity : ℚ
  porosity : ℚ
  deriving DecidableEq

def Layer.Valid (layer : Layer) : Prop :=
  0 < layer.length ∧ 0 < layer.conductivity ∧ 0 < layer.porosity ∧ layer.porosity ≤ 1

instance (layer : Layer) : Decidable layer.Valid := by
  unfold Layer.Valid
  infer_instance

def Layer.resistance (layer : Layer) : ℚ := layer.length / layer.conductivity

structure Model where
  startHead : ℚ
  endHead : ℚ
  layers : List Layer

def Model.resistance (model : Model) : ℚ := (model.layers.map Layer.resistance).sum

def Model.flux (model : Model) : ℚ := (model.startHead - model.endHead) / model.resistance

private theorem layerResistancePositive (layer : Layer) (valid : layer.Valid) :
    0 < layer.resistance :=
  div_pos valid.1 valid.2.1

private theorem seriesResistanceNonnegative (layers : List Layer)
    (valid : ∀ layer ∈ layers, layer.Valid) : 0 ≤ (layers.map Layer.resistance).sum := by
  induction layers with
  | nil => simp
  | cons layer rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (le_of_lt (layerResistancePositive layer (valid layer (by simp))))
      (ih (fun item member => valid item (by simp [member])))

theorem Model.resistance_positive (model : Model) (nonempty : model.layers ≠ [])
    (valid : ∀ layer ∈ model.layers, layer.Valid) : 0 < model.resistance := by
  unfold Model.resistance
  cases shape : model.layers with
  | nil => exact False.elim (nonempty shape)
  | cons layer rest =>
    simp only [List.map_cons, List.sum_cons]
    exact add_pos_of_pos_of_nonneg (layerResistancePositive layer (valid layer (by simp [shape])))
      (seriesResistanceNonnegative rest (fun item member => valid item (by simp [shape, member])))

theorem Model.head_balance (model : Model) (positive : 0 < model.resistance) :
    model.flux * model.resistance = model.startHead - model.endHead :=
  div_mul_cancel₀ _ (ne_of_gt positive)

theorem Model.unique_flux (model : Model) (positive : 0 < model.resistance)
    {flux : ℚ} (balance : flux * model.resistance = model.startHead - model.endHead) :
    flux = model.flux :=
  (eq_div_iff (ne_of_gt positive)).2 balance

def Layer.velocity (layer : Layer) (flux : ℚ) : ℚ := flux / layer.porosity

theorem Layer.velocity_balance (layer : Layer) (valid : layer.Valid) (flux : ℚ) :
    layer.velocity flux * layer.porosity = flux :=
  div_mul_cancel₀ _ (ne_of_gt valid.2.2.1)

inductive Direction where
  | forward
  | reverse
  | stagnant
  deriving DecidableEq

def direction (flux : ℚ) : Direction :=
  if 0 < flux then .forward else if flux < 0 then .reverse else .stagnant

structure LayerPrediction where
  endHead : ℚ
  headFallPerMetre : ℚ
  poreVelocity : ℚ
  travelTime : Option ℚ
  deriving DecidableEq

structure Prediction where
  flux : ℚ
  flowDirection : Direction
  travelTime : Option ℚ
  layers : List LayerPrediction
  deriving DecidableEq

def travelTime (flux poreLength : ℚ) : Option ℚ :=
  if flux = 0 then none else some (poreLength / |flux|)

def predictLayers (flux : ℚ) : ℚ → List Layer → List LayerPrediction
  | _, [] => []
  | head, layer :: rest =>
    let nextHead := head - flux * layer.resistance
    ⟨nextHead, flux / layer.conductivity, layer.velocity flux,
      travelTime flux (layer.length * layer.porosity)⟩ ::
      predictLayers flux nextHead rest

def predict (model : Model) : Option Prediction := do
  guard (!model.layers.isEmpty && model.layers.all (fun layer => decide layer.Valid))
  let flux := model.flux
  let poreLength := (model.layers.map (fun layer => layer.length * layer.porosity)).sum
  return ⟨flux, direction flux, travelTime flux poreLength, predictLayers flux model.startHead model.layers⟩

open GeoLean.Wire GeoLean.Wire.Fields

private def number (bits : Nat) (fields : List (String × Value)) (name : String) : Option ℚ :=
  field? fields name >>= rational? bits

private def maybeTime (bits : Nat) : Value → Option (Option ℚ)
  | .null => some none
  | value => some <$> rational? bits value

private def readDirection : Value → Option Direction
  | .string "start_to_end" => some .forward
  | .string "end_to_start" => some .reverse
  | .string "stagnant" => some .stagnant
  | _ => none

private def readLayer (bits : Nat) (value : Value) : Option Layer := do
  let fields ← object? ["length_m", "conductivity_m_s", "effective_porosity"] value
  return ⟨← number bits fields "length_m", ← number bits fields "conductivity_m_s",
    ← number bits fields "effective_porosity"⟩

def readModel (bits : Nat) (value : Value) : Option Model := do
  let fields ← object? ["format", "head_start_m", "head_end_m", "layers"] value
  field? fields "format" >>= literal? "scicert-darcy-path/1"
  let layers ← field? fields "layers" >>= array? (readLayer bits)
  guard (layers.length ≤ 32)
  return ⟨← number bits fields "head_start_m", ← number bits fields "head_end_m", layers⟩

private def readLayerPrediction (bits : Nat) (value : Value) : Option LayerPrediction := do
  let fields ← object? ["end_head_m", "head_fall_per_m", "pore_velocity_m_s", "travel_time_s"] value
  return ⟨← number bits fields "end_head_m", ← number bits fields "head_fall_per_m",
    ← number bits fields "pore_velocity_m_s", ← field? fields "travel_time_s" >>= maybeTime bits⟩

def readPrediction (bits : Nat) (inputDigest : String) (value : Value) : Option Prediction := do
  let fields ← object? ["format", "input_sha256", "darcy_flux_m_s", "flow_direction",
    "travel_time_s", "layers"] value
  field? fields "format" >>= literal? "scicert-darcy-path-result/1"
  field? fields "input_sha256" >>= literal? inputDigest
  return ⟨← number bits fields "darcy_flux_m_s", ← field? fields "flow_direction" >>= readDirection,
    ← field? fields "travel_time_s" >>= maybeTime bits,
    ← field? fields "layers" >>= array? (readLayerPrediction bits)⟩

/-- Decode both original documents and compare the reported quantities to the
exact solution. The caller supplies the independently computed input digest. -/
def checkOriginal (modelBytes reportBytes : List UInt8) (limits : Limits)
    (inputBits outputBits : Nat) (inputDigest : String) : Option Unit := do
  let model ← decodeBytes (readModel inputBits) modelBytes limits
  let report ← decodeBytes (readPrediction outputBits inputDigest) reportBytes limits
  guard (predict model = some report)

theorem checkOriginal_sound {modelBytes reportBytes limits inputBits outputBits inputDigest}
    (accepted : checkOriginal modelBytes reportBytes limits inputBits outputBits inputDigest = some ()) :
    ∃ model report, decodeBytes (readModel inputBits) modelBytes limits = some model ∧
      decodeBytes (readPrediction outputBits inputDigest) reportBytes limits = some report ∧
      predict model = some report := by
  simp [checkOriginal, Option.bind_eq_some_iff] at accepted
  obtain ⟨model, modelDecodes, report, reportDecodes, agrees⟩ := accepted
  exact ⟨model, report, modelDecodes, reportDecodes, agrees⟩

#print axioms Model.resistance_positive
#print axioms Model.unique_flux
#print axioms Layer.velocity_balance
#print axioms checkOriginal_sound

end GeoLean.Hydrogeology.DarcyTravel
