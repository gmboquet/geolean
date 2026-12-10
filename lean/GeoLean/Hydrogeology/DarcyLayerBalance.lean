import GeoLean.Hydrogeology.DarcyTravel
import Mathlib.Tactic.Linarith

/-! Local Darcy laws for the steady, saturated series path.

For each layer, steady incompressible volume balance without sources equates
incoming and outgoing volumetric flow. A constant positive cross section
then gives one signed specific discharge throughout the column. Perfect
hydraulic contact gives neighboring layers the same interface head. Within
each homogeneous layer the signed Darcy law is q L = (hLeft - hRight) K.
All heads refer to the same datum. -/

namespace GeoLean.Hydrogeology.DarcyTravel

/-- The layers, in order, connect the supplied boundary heads. Each interface
head is shared by its two neighboring layers. The orientation is fixed even
when the common flux is negative. -/
def LayerHeadPath (flux : ℚ) : List Layer → ℚ → ℚ → Prop
  | [], left, right => left = right
  | layer :: rest, left, right =>
    ∃ middle : ℚ, flux * layer.length = (left - middle) * layer.conductivity ∧
      LayerHeadPath flux rest middle right

/-- Summing the local drops cancels the internal heads. Conversely, taking
successive drops of q L/K constructs heads realizing the series balance. -/
theorem layerHeadPath_iff_balance (flux : ℚ) (layers : List Layer) :
    ∀ left right : ℚ, (∀ layer ∈ layers, layer.Valid) →
      (LayerHeadPath flux layers left right ↔
        flux * (layers.map Layer.resistance).sum = left - right) := by
  induction layers with
  | nil =>
    intro left right _
    change left = right ↔ flux * 0 = left - right
    rw [mul_zero]
    exact ⟨fun same => by rw [same, sub_self], fun balance => sub_eq_zero.mp balance.symm⟩
  | cons layer rest ih =>
    intro left right valid
    have layerValid : layer.Valid := valid layer (by simp)
    have restValid : ∀ item ∈ rest, item.Valid :=
      fun item member => valid item (by simp [member])
    have drop (middle : ℚ) :
        flux * layer.length = (left - middle) * layer.conductivity ↔
        flux * layer.resistance = left - middle := by
      rw [Layer.resistance, ← mul_div_assoc, div_eq_iff (ne_of_gt layerValid.2.1)]
    simp only [LayerHeadPath, List.map_cons, List.sum_cons, mul_add]
    constructor
    · rintro ⟨middle, localLaw, tail⟩
      rw [(drop middle).mp localLaw, (ih middle right restValid).mp tail]
      linarith
    · intro balance
      refine ⟨left - flux * layer.resistance, (drop _).mpr ?_, ?_⟩
      · simp
      · apply (ih _ right restValid).mpr
        linarith only [balance]

/-- Exactly one signed discharge permits the layer laws to join the two
boundary heads on a nonempty valid column, including equal heads. -/
theorem Model.layerHeadPath_iff_flux (model : Model) (nonempty : model.layers ≠ [])
    (valid : ∀ layer ∈ model.layers, layer.Valid) (flux : ℚ) :
    LayerHeadPath flux model.layers model.startHead model.endHead ↔ flux = model.flux := by
  rw [layerHeadPath_iff_balance flux model.layers model.startHead model.endHead valid]
  have positive := model.resistance_positive nonempty valid
  constructor
  · exact model.unique_flux positive
  · intro equal
    rw [equal]
    exact model.head_balance positive

/-- A column with independently supplied inlet discharge and layer outlet
discharges. Each layer receives the preceding outlet. Across that layer the
signed volume flow balances, and the local Darcy law relates its outlet
discharge to its head drop. Each supplied discharge is per unit area. -/
def SteadyLayerPath (area : ℚ) : List Layer → ℚ → List ℚ → ℚ → ℚ → Prop
  | [], _, [], left, right => left = right
  | layer :: rest, incoming, outgoing :: outlets, left, right =>
    area * incoming = area * outgoing ∧
      ∃ middle : ℚ, outgoing * layer.length = (left - middle) * layer.conductivity ∧
        SteadyLayerPath area rest outgoing outlets middle right
  | [], _, _ :: _, _, _ => False
  | _ :: _, _, [], _, _ => False

/-- Cancel the common positive area in each local volume balance. All layer
outlets equal the inlet and the shared heads obey the common-flux path. -/
theorem steadyLayerPath_iff_common_flux {area : ℚ} (positive : 0 < area)
    (layers : List Layer) : ∀ (incoming : ℚ) (outlets : List ℚ) (left right : ℚ),
      SteadyLayerPath area layers incoming outlets left right ↔
        LayerHeadPath incoming layers left right ∧
          outlets = List.replicate layers.length incoming := by
  induction layers with
  | nil =>
    intro incoming outlets left right
    cases outlets <;> simp [SteadyLayerPath, LayerHeadPath]
  | cons layer rest ih =>
    intro incoming outlets left right
    cases outlets with
    | nil => simp [SteadyLayerPath, List.replicate_succ]
    | cons outgoing tail =>
      simp only [SteadyLayerPath, LayerHeadPath, List.length_cons,
        List.replicate_succ, List.cons.injEq]
      constructor
      · rintro ⟨volumeBalance, middle, localLaw, tailPath⟩
        have equalDischarge : incoming = outgoing := mul_left_cancel₀ positive.ne' volumeBalance
        subst outgoing
        obtain ⟨tailHeads, tailFluxes⟩ := (ih incoming tail middle right).mp tailPath
        exact ⟨⟨middle, localLaw, tailHeads⟩, rfl, tailFluxes⟩
      · rintro ⟨⟨middle, localLaw, tailHeads⟩, equalDischarge, tailFluxes⟩
        subst outgoing
        exact ⟨rfl, middle, localLaw, (ih incoming tail middle right).mpr ⟨tailHeads, tailFluxes⟩⟩

/-- Local water-volume conservation and layer Darcy laws determine the
inlet and every interface discharge from the model's boundary heads. -/
theorem Model.steadyLayerPath_iff_flux (model : Model) {area : ℚ} (positive : 0 < area)
    (nonempty : model.layers ≠ []) (valid : ∀ layer ∈ model.layers, layer.Valid)
    (incoming : ℚ) (outlets : List ℚ) :
    SteadyLayerPath area model.layers incoming outlets model.startHead model.endHead ↔
      incoming = model.flux ∧ outlets = List.replicate model.layers.length model.flux := by
  rw [steadyLayerPath_iff_common_flux positive model.layers incoming outlets,
    model.layerHeadPath_iff_flux nonempty valid incoming]
  constructor
  · rintro ⟨h, outletsEq⟩
    exact ⟨h, h ▸ outletsEq⟩
  · rintro ⟨h, outletsEq⟩
    exact ⟨h, h.symm ▸ outletsEq⟩

#print axioms layerHeadPath_iff_balance
#print axioms Model.layerHeadPath_iff_flux
#print axioms steadyLayerPath_iff_common_flux
#print axioms Model.steadyLayerPath_iff_flux

end GeoLean.Hydrogeology.DarcyTravel
