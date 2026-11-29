import GeoLean.Oil.R03.WellControlVolumes
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Conditional inorganic elemental carbon accounting for a fixed vessel
window. The adopter supplies the whole-window flow-weighted measurements
and their physical supports. -/
namespace GeoLean.Oil.R04.ProducedWaterCarbon

open GeoLean.Oil.R03.WellControlVolumes
open MeasureTheory

variable {S : Type*} [MeasurableSpace S]

/-- The flow-weighted assay is formed from the same carrier and window. -/
theorem positive_carrier_recovers_load (window : Measure S) (flow assay : S → ℝ)
    (conversion : ℝ) (positive : 0 < ∫ t, flow t ∂window) :
    (∫ t, flow t ∂window) * ((∫ t, flow t * assay t ∂window) / (∫ t, flow t ∂window)) *
      conversion = (∫ t, flow t * assay t ∂window) * conversion := by
  rw [mul_comm (∫ t, flow t ∂window), div_mul_cancel₀ _ positive.ne']

/-- With exactly zero nonnegative carrier no weighted assay is needed. -/
theorem zero_carrier_zero_load (window : Measure S) (flow assay : S → ℝ)
    (nonnegative : 0 ≤ᵐ[window] flow) (integrable : Integrable flow window)
    (noCarrier : (∫ t, flow t ∂window) = 0) :
    (∫ t, flow t * assay t ∂window) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae nonnegative integrable).mp noCarrier]
    with t noFlow
  change flow t = 0 at noFlow
  simp [noFlow]

structure Lanes (α : Type) where
  feed : α
  discharged : α
  vented : α
  recovered : α
  deriving DecidableEq

def Lanes.values (lanes : Lanes α) : List α :=
  [lanes.feed, lanes.discharged, lanes.vented, lanes.recovered]

structure Stocks (α : Type) where
  aqueous : α
  gas : α
  deriving DecidableEq

structure Measurement where
  carrier : Band
  composition : Option Band
  deriving DecidableEq

def Measurement.Admitted (measurement : Measurement) (isGas : Bool) : Prop :=
  0 ≤ measurement.carrier.lower ∧ measurement.carrier.lower ≤ measurement.carrier.upper ∧
    match measurement.composition with
    | none => measurement.carrier.upper = 0
    | some band =>
      0 < measurement.carrier.upper ∧ 0 ≤ band.lower ∧ band.lower ≤ band.upper ∧
      (isGas = true → band.upper ≤ 1)

instance (measurement : Measurement) (isGas : Bool) : Decidable (measurement.Admitted isGas) := by
  unfold Measurement.Admitted
  split <;> infer_instance

def Measurement.load (measurement : Measurement) (conversion : ℚ) : Band :=
  match measurement.composition with
  | none => Band.point 0
  | some band =>
    ⟨measurement.carrier.lower * band.lower * conversion,
      measurement.carrier.upper * band.upper * conversion⟩

/-- Actual carrier and weighted assay readings must lie inside the admitted
same-window bounds. A missing assay is admitted only at exact zero carrier. -/
theorem lane_load_enclosed {measurement : Measurement} {isGas : Bool}
    {conversion : ℚ} {carrier assay : ℝ}
    (valid : measurement.Admitted isGas) (conversionSign : 0 ≤ conversion)
    (metered : measurement.carrier.Contains carrier)
    (sampled : ∀ band, measurement.composition = some band → band.Contains assay) :
    (measurement.load conversion).Contains (carrier * assay * (conversion : ℝ)) := by
  obtain ⟨lowerSign, _, composition⟩ := valid
  cases selected : measurement.composition with
  | none =>
    rw [selected] at composition
    have nonnegative : (0 : ℝ) ≤ measurement.carrier.lower := by exact_mod_cast lowerSign
    have actualZero : carrier = 0 := by
      apply le_antisymm _ (nonnegative.trans metered.1)
      simpa [composition] using metered.2
    simp [Measurement.load, selected, Band.Contains, Band.point, actualZero]
  | some band =>
    rw [selected] at composition
    obtain ⟨_, assaySign, _, _⟩ := composition
    have observed := sampled band selected
    have carrierSign : (0 : ℝ) ≤ measurement.carrier.lower := by exact_mod_cast lowerSign
    have compositionSign : (0 : ℝ) ≤ band.lower := by exact_mod_cast assaySign
    have factorSign : (0 : ℝ) ≤ conversion := by exact_mod_cast conversionSign
    have lower := mul_le_mul metered.1 observed.1 compositionSign (carrierSign.trans metered.1)
    have upper := mul_le_mul metered.2 observed.2 (compositionSign.trans observed.1)
      ((carrierSign.trans metered.1).trans metered.2)
    simpa only [Measurement.load, selected, Band.Contains, Rat.cast_mul] using
      And.intro (mul_le_mul_of_nonneg_right lower factorSign) (mul_le_mul_of_nonneg_right upper factorSign)

def residual (opening closing : Stocks Band) (load : Lanes Band) : Band :=
  (((((opening.aqueous.add opening.gas).add load.feed).sub closing.aqueous).sub closing.gas).sub
    load.discharged).sub load.vented |>.sub load.recovered

def actualResidual (opening closing : Stocks ℝ) (load : Lanes ℝ) : ℝ :=
  opening.aqueous + opening.gas + load.feed - closing.aqueous - closing.gas -
    load.discharged - load.vented - load.recovered

/-- Each external lane remains a distinct term in the balance. -/
theorem residual_enclosed {opening closing : Stocks Band} {load : Lanes Band}
    {first last : Stocks ℝ} {amount : Lanes ℝ}
    (firstAqueous : opening.aqueous.Contains first.aqueous) (firstGas : opening.gas.Contains first.gas)
    (lastAqueous : closing.aqueous.Contains last.aqueous) (lastGas : closing.gas.Contains last.gas)
    (feed : load.feed.Contains amount.feed) (outlet : load.discharged.Contains amount.discharged)
    (vent : load.vented.Contains amount.vented) (recovery : load.recovered.Contains amount.recovered) :
    (residual opening closing load).Contains (actualResidual first last amount) := by
  exact Band.sub_contains (Band.sub_contains (Band.sub_contains (Band.sub_contains (Band.sub_contains
    (Band.add_contains (Band.add_contains firstAqueous firstGas) feed) lastAqueous) lastGas) outlet) vent) recovery

/-- Internal aqueous-to-gas transfer appears with opposite signs on the two
pools, provided the quantities share the registered elemental basis. -/
theorem internal_exchange_cancels (aqueous gas exchange : ℝ) :
    aqueous - exchange + (gas + exchange) = aqueous + gas := by ring

def decideMaximum (band : Band) (limit : ℚ) : Decision :=
  if band.upper ≤ limit then .within
  else if limit < band.lower then .outside
  else .unresolved

theorem within_maximum_sound {band : Band} {limit : ℚ} {actual : ℝ}
    (accepted : decideMaximum band limit = .within) (inside : band.Contains actual) :
    actual ≤ (limit : ℝ) := by
  unfold decideMaximum at accepted
  split at accepted
  · rename_i threshold
    exact inside.2.trans (by exact_mod_cast threshold)
  · split at accepted <;> contradiction

theorem outside_maximum_sound {band : Band} {limit : ℚ} {actual : ℝ}
    (rejected : decideMaximum band limit = .outside) (inside : band.Contains actual) :
    (limit : ℝ) < actual := by
  unfold decideMaximum at rejected
  split at rejected
  · contradiction
  · split at rejected
    · rename_i threshold
      exact lt_of_lt_of_le (by exact_mod_cast threshold) inside.1
    · contradiction

end GeoLean.Oil.R04.ProducedWaterCarbon
