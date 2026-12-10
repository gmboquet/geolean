import GeoLean.Continuum.OpenSystemMomentum
import GeoLean.Geophysics.GrainShapeShields
import GeoLean.Inference.CubicResponse

/-!
# The 3I/ATLAS outgassing diameter model

Forbes and Butler, DOI 10.3847/2515-5172/ae3747.
The retained arXiv:2512.18341v1 gives the momentum equation on physical
page 1, rate constraints in Figure 1 on page 2, and the size inference
on page 3. Rates are in kg/s, diameters in m, bulk density in kg/m³,
and speeds and accelerations in m/s and m/s². The observing epochs,
acceleration fits and molecular production rates are external inputs.
-/

namespace GeoLean.Astronomy.ForbesButler2026Outgassing

open GeoLean.Continuum.OpenSystemMomentum
open GeoLean.Geophysics.GrainShapeShields (sphereVolume)
open GeoLean.Inference.CubicResponse
open scoped BigOperators

/-- The adopted speed uses dimensionless heliocentric distance in au. -/
noncomputable def thermalSpeed (distanceAu : ℝ) : ℝ :=
  800 * distanceAu ^ (-(1 / 2) : ℝ)

theorem thermalSpeed_pos {distanceAu : ℝ} (h : 0 < distanceAu) :
    0 < thermalSpeed distanceAu :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos h _)

/-- In Eq. (1) the norm is taken after the vector sum over outgoing streams.
The scalar asymmetry factor parametrizes that norm in the adopted closure. -/
theorem equation_one_of_inventory_derivatives
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (streams : Finset ι) (flux : ι → ℝ) (relativeVelocity : ι → E)
    (mass : ℝ → ℝ) (velocity : ℝ → E) (time : ℝ)
    (acceleration gravity : E) (asymmetry distanceAu : ℝ)
    (massNonneg : 0 ≤ mass time)
    (massBalance : HasDerivAt mass (-∑ i ∈ streams, flux i) time)
    (velocityDerivative : HasDerivAt velocity acceleration time)
    (momentumBalance : HasDerivAt (fun t => mass t • velocity t)
      (mass time • gravity - ∑ i ∈ streams, flux i • (velocity time + relativeVelocity i)) time)
    (closure : ‖∑ i ∈ streams, flux i • relativeVelocity i‖ =
      asymmetry * (∑ i ∈ streams, flux i) * thermalSpeed distanceAu) :
    mass time * ‖acceleration - gravity‖ =
      ‖∑ i ∈ streams, flux i • relativeVelocity i‖ ∧
    mass time * ‖acceleration - gravity‖ =
      asymmetry * (∑ i ∈ streams, flux i) * thermalSpeed distanceAu := by
  have balance := acceleration_of_outflow streams flux relativeVelocity mass velocity time
    acceleration (mass time • gravity) massBalance velocityDerivative momentumBalance
  have magnitude := recoil_magnitude streams flux relativeVelocity (mass time) acceleration
    gravity massNonneg balance
  exact ⟨magnitude, magnitude.trans closure⟩

noncomputable def rateCoefficient (density asymmetry acceleration distanceAu : ℝ) : ℝ :=
  Real.pi * density * acceleration / (6 * (asymmetry * thermalSpeed distanceAu))

theorem rateCoefficient_pos {density asymmetry acceleration distanceAu : ℝ}
    (hd : 0 < density) (hs : 0 < asymmetry) (ha : 0 < acceleration) (hr : 0 < distanceAu) :
    0 < rateCoefficient density asymmetry acceleration distanceAu :=
  div_pos (mul_pos (mul_pos Real.pi_pos hd) ha)
    (mul_pos (by norm_num) (mul_pos hs (thermalSpeed_pos hr)))

/-- Insert the bulk-density sphere model and solve Eq. (1) for total mass loss. -/
theorem rate_eq_cubic {diameter density asymmetry acceleration distanceAu totalRate : ℝ}
    (hasymmetry : 0 < asymmetry) (hdistance : 0 < distanceAu)
    (momentum : (density * sphereVolume diameter) * acceleration =
      asymmetry * totalRate * thermalSpeed distanceAu) :
    totalRate = rateCoefficient density asymmetry acceleration distanceAu * diameter ^ 3 := by
  have denominator : (6 * (asymmetry * thermalSpeed distanceAu)) ≠ 0 :=
    (mul_pos (by norm_num) (mul_pos hasymmetry (thermalSpeed_pos hdistance))).ne'
  unfold sphereVolume at momentum
  unfold rateCoefficient
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff denominator).2
  nlinarith [congrArg (fun x : ℝ => 6 * x) momentum]

/-- Separate the error from freezing the mass in the inference from the
error in the effective exhaust closure. This permits positive outflow in
the exact inventory while using a constant mass in Figure 1's model. -/
theorem rate_error_of_recoil_residual {mass frozenMass acceleration asymmetry distanceAu
    observedRate massError forceError : ℝ}
    (ha : 0 ≤ acceleration) (hs : 0 < asymmetry) (hr : 0 < distanceAu)
    (massBound : |frozenMass - mass| ≤ massError)
    (recoilBound : |mass * acceleration - asymmetry * observedRate * thermalSpeed distanceAu|
      ≤ forceError) :
    |frozenMass * acceleration / (asymmetry * thermalSpeed distanceAu) - observedRate| ≤
      (acceleration * massError + forceError) / (asymmetry * thermalSpeed distanceAu) := by
  have hscale : 0 < asymmetry * thermalSpeed distanceAu := mul_pos hs (thermalSpeed_pos hr)
  rw [div_sub' hscale.ne', abs_div, abs_of_pos hscale]
  apply div_le_div_of_nonneg_right _ hscale.le
  have split :
      frozenMass * acceleration - (asymmetry * thermalSpeed distanceAu) * observedRate =
      (frozenMass - mass) * acceleration +
        (mass * acceleration - asymmetry * observedRate * thermalSpeed distanceAu) := by ring
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg ha, mul_comm _ acceleration]
  exact add_le_add (mul_le_mul_of_nonneg_left massBound ha) recoilBound

/-- A sampled value and a positive fitted acceleration at one observation epoch.
The choice to interpret this rate as a lower or upper bound is external. -/
structure RateObservation where
  acceleration : ℝ
  distanceAu : ℝ
  rate : ℝ
  accelerationPos : 0 < acceleration
  distancePos : 0 < distanceAu
  rateNonneg : 0 ≤ rate

/-- The diameter threshold for one observational constraint. -/
noncomputable def diameterThreshold (density asymmetry : ℝ) (sample : RateObservation) : ℝ :=
  cubeRoot (sample.rate / rateCoefficient density asymmetry sample.acceleration sample.distanceAu)

theorem lower_rate_iff {density asymmetry diameter : ℝ} (sample : RateObservation)
    (hd : 0 < density) (hs : 0 < asymmetry) (hD : 0 ≤ diameter) :
    sample.rate ≤ rateCoefficient density asymmetry sample.acceleration sample.distanceAu *
        diameter ^ 3 ↔ diameterThreshold density asymmetry sample ≤ diameter :=
  atLeast_iff hD (rateCoefficient_pos hd hs sample.accelerationPos sample.distancePos)
    sample.rateNonneg

theorem upper_rate_iff {density asymmetry diameter : ℝ} (sample : RateObservation)
    (hd : 0 < density) (hs : 0 < asymmetry) (hD : 0 ≤ diameter) :
    rateCoefficient density asymmetry sample.acceleration sample.distanceAu * diameter ^ 3 ≤
        sample.rate ↔ diameter ≤ diameterThreshold density asymmetry sample :=
  atMost_iff hD (rateCoefficient_pos hd hs sample.accelerationPos sample.distancePos)
    sample.rateNonneg

/-- The paper's reference density is 500 kg/m³ and its reference asymmetry is 1/2. -/
noncomputable def referenceScale (density asymmetry : ℝ) : ℝ :=
  (asymmetry / (1 / 2)) / (density / 500)

theorem diameterThreshold_rescale {density asymmetry : ℝ} (sample : RateObservation)
    (hd : 0 < density) (hs : 0 < asymmetry) :
    diameterThreshold density asymmetry sample =
      cubeRoot (referenceScale density asymmetry) * diameterThreshold 500 (1 / 2) sample := by
  have hscale : 0 < referenceScale density asymmetry :=
    div_pos (div_pos hs (by norm_num)) (div_pos hd (by norm_num))
  have hcoeff :
      rateCoefficient density asymmetry sample.acceleration sample.distanceAu =
        rateCoefficient 500 (1 / 2) sample.acceleration sample.distanceAu /
          referenceScale density asymmetry := by
    unfold rateCoefficient referenceScale
    have hspeed := (thermalSpeed_pos sample.distancePos).ne'
    field_simp
  unfold diameterThreshold
  rw [hcoeff]
  exact predictedSize_rescale sample.rateNonneg
    (rateCoefficient_pos (by norm_num) (by norm_num) sample.accelerationPos sample.distancePos)
    hscale

/-- An upper constraint and a lower constraint at different epochs
exclude a constant-size solution when their diameter thresholds are reversed. -/
theorem no_diameter_of_conflict {density asymmetry : ℝ} (lower upper : RateObservation)
    (hd : 0 < density) (hs : 0 < asymmetry)
    (conflict : diameterThreshold density asymmetry upper <
      diameterThreshold density asymmetry lower) :
    ¬ ∃ diameter : ℝ, 0 ≤ diameter ∧
      lower.rate ≤ rateCoefficient density asymmetry lower.acceleration lower.distanceAu *
        diameter ^ 3 ∧
      rateCoefficient density asymmetry upper.acceleration upper.distanceAu * diameter ^ 3 ≤
        upper.rate := by
  rintro ⟨diameter, hD, hl, hu⟩
  exact (not_le_of_gt conflict) <|
    ((lower_rate_iff lower hd hs hD).1 hl).trans ((upper_rate_iff upper hd hs hD).1 hu)

/-- All lower and upper rate observations can be imposed on one constant
diameter exactly when that diameter satisfies every corresponding size bound. -/
theorem rate_constraints_iff {density asymmetry diameter : ℝ}
    (lower upper : Set RateObservation) (hd : 0 < density) (hs : 0 < asymmetry)
    (hD : 0 ≤ diameter) :
    ((∀ sample ∈ lower, sample.rate ≤
        rateCoefficient density asymmetry sample.acceleration sample.distanceAu * diameter ^ 3) ∧
      (∀ sample ∈ upper, rateCoefficient density asymmetry sample.acceleration sample.distanceAu *
        diameter ^ 3 ≤ sample.rate)) ↔
    ((∀ sample ∈ lower, diameterThreshold density asymmetry sample ≤ diameter) ∧
      (∀ sample ∈ upper, diameter ≤ diameterThreshold density asymmetry sample)) := by
  simp only [lower_rate_iff _ hd hs hD, upper_rate_iff _ hd hs hD]

/-- The middle panel plots a reference prediction for a 1000 m nucleus.
The ratio of observed to reference rate is the cube of the inferred
diameter in kilometres, with the two rates expressed in the same units. -/
theorem diameterThreshold_equiv_reference_rate {density asymmetry : ℝ} (sample : RateObservation)
    (hd : 0 < density) (hs : 0 < asymmetry) :
    diameterThreshold density asymmetry sample =
      1000 * cubeRoot (sample.rate /
        (rateCoefficient density asymmetry sample.acceleration sample.distanceAu * 1000 ^ 3)) := by
  have hc := rateCoefficient_pos hd hs sample.accelerationPos sample.distancePos
  have hpositive : 0 < (1000 : ℝ) ^ 3 := by norm_num
  unfold diameterThreshold
  have rearrange :
      rateCoefficient density asymmetry sample.acceleration sample.distanceAu =
      (rateCoefficient density asymmetry sample.acceleration sample.distanceAu * 1000 ^ 3) /
        1000 ^ 3 := by field_simp
  calc
    _ = cubeRoot (sample.rate /
        ((rateCoefficient density asymmetry sample.acceleration sample.distanceAu * 1000 ^ 3) /
          1000 ^ 3)) := by congr 2
    _ = _ := by
      rw [predictedSize_rescale sample.rateNonneg (mul_pos hc hpositive) hpositive,
        cubeRoot_cube (by norm_num : (0 : ℝ) ≤ 1000)]

/-- The three active Figure 1 constraints for the Eubanks curve admit a
reference diameter of 1000 m, throughout the recovered raster envelopes.
The envelope hypotheses are digitized from the source figure. -/
theorem eubanks_active_constraints_at_one_kilometre
    (alma trappist jwst : RateObservation)
    (hAlma : diameterThreshold 500 (1 / 2) alma ≤ 835)
    (hTrappist : diameterThreshold 500 (1 / 2) trappist ≤ 837)
    (hJWST : 1033 ≤ diameterThreshold 500 (1 / 2) jwst) :
    alma.rate ≤ rateCoefficient 500 (1 / 2) alma.acceleration alma.distanceAu * 1000 ^ 3 ∧
    trappist.rate ≤ rateCoefficient 500 (1 / 2) trappist.acceleration trappist.distanceAu *
      1000 ^ 3 ∧
    rateCoefficient 500 (1 / 2) jwst.acceleration jwst.distanceAu * 1000 ^ 3 ≤ jwst.rate := by
  have lower (sample : RateObservation) := lower_rate_iff sample
    (by norm_num : (0 : ℝ) < 500) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1000)
  have upper := upper_rate_iff jwst (by norm_num : (0 : ℝ) < 500)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1000)
  exact ⟨(lower alma).2 (hAlma.trans (by norm_num)),
    (lower trappist).2 (hTrappist.trans (by norm_num)),
    upper.2 ((by norm_num : (1000 : ℝ) ≤ 1033).trans hJWST)⟩

/-- The separated limits in the Figure 1 reconstruction exclude the
December 17 JPL fit under the same constant-size convention. -/
theorem jpl_dec17_constraints_incompatible (trappist jwst : RateObservation)
    (hTrappist : 1171 ≤ diameterThreshold 500 (1 / 2) trappist)
    (hJWST : diameterThreshold 500 (1 / 2) jwst ≤ 1067) :
    ¬ ∃ diameter : ℝ, 0 ≤ diameter ∧
      trappist.rate ≤ rateCoefficient 500 (1 / 2) trappist.acceleration trappist.distanceAu *
        diameter ^ 3 ∧
      rateCoefficient 500 (1 / 2) jwst.acceleration jwst.distanceAu * diameter ^ 3 ≤ jwst.rate :=
  no_diameter_of_conflict trappist jwst (by norm_num) (by norm_num)
    (hJWST.trans_lt ((by norm_num : (1067 : ℝ) < 1171).trans_le hTrappist))

#print axioms thermalSpeed_pos
#print axioms equation_one_of_inventory_derivatives
#print axioms rate_eq_cubic
#print axioms rate_error_of_recoil_residual
#print axioms rateCoefficient_pos
#print axioms lower_rate_iff
#print axioms upper_rate_iff
#print axioms diameterThreshold_rescale
#print axioms no_diameter_of_conflict
#print axioms rate_constraints_iff
#print axioms diameterThreshold_equiv_reference_rate
#print axioms eubanks_active_constraints_at_one_kilometre
#print axioms jpl_dec17_constraints_incompatible

end GeoLean.Astronomy.ForbesButler2026Outgassing
