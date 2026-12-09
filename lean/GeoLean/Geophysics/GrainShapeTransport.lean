import GeoLean.Geophysics.GrainShapeShields

/-!
# Mathematics of grain-shape bed-load transport

E. Deal et al., *Grain shape effects in bed load sediment transport*,
DOI 10.1038/s41586-022-05564-6. Original preprint, PDF pp. 2, 4–6, 9–10, 12,
Eqs. (1)–(15). Theorems below prove the exact mathematical consequences of
stationary Newton balance, spherical geometry, the stated drag/friction
closures, and the semi-empirical bed-load law. The `3/2` transport exponent,
orientation correction and Eq. (15) settling fit are source premises, not
consequences of conservation laws. Lift neglect in Eq. (8) is treated with an
explicit error identity.
-/

namespace GeoLean.Geophysics.GrainShapeTransport

open GeoLean.Geophysics.GrainShapeShields

private noncomputable def p : ℝ := 3 / 2

/-- Eq. (1): the source's semi-empirical closure, with nonnegative excess stress. -/
noncomputable def conventionalFlux (alpha stress critical : ℝ) : ℝ :=
  alpha * (stress - critical) ^ p

/-- Eq. (2): the same closure expressed in normalized drag and friction. -/
noncomputable def shapeFlux (alphaSphere dragRatio frictionRatio stress criticalSphere : ℝ) : ℝ :=
  alphaSphere * ((dragRatio / frictionRatio) * stress - criticalSphere) ^ p

/-- Conventional Shields number, source Eq. (9). -/
noncomputable def conventionalShields (stress solidDensity fluidDensity gravity diameter : ℝ) : ℝ :=
  stress / ((solidDensity - fluidDensity) * gravity * diameter)

/-- Source Eq. (10), direct coefficient form. -/
noncomputable def shapeShields (drag dragSphere friction frictionSphere angle stress
    solidDensity fluidDensity gravity diameter : ℝ) : ℝ :=
  (drag * (frictionSphere - Real.tan angle) /
    (dragSphere * (friction - Real.tan angle))) *
    conventionalShields stress solidDensity fluidDensity gravity diameter

/-- Source main text p. 4: `C* = C_D/C_o`. -/
noncomputable def normalizedDrag (drag dragSphere : ℝ) : ℝ := drag / dragSphere

/-- Source main text p. 4: `μ* = (μ_s - tan θ)/(μ_o - tan θ)`. -/
noncomputable def normalizedFriction (friction frictionSphere angle : ℝ) : ℝ :=
  (friction - Real.tan angle) / (frictionSphere - Real.tan angle)

/-- The source's Corey shape factor (Fig. 1d and p. 4); the lengths are the
long, intermediate and short axes of the same grain. -/
noncomputable def coreyFactor (longAxis middleAxis shortAxis : ℝ) : ℝ :=
  shortAxis / Real.sqrt (longAxis * middleAxis)

/-- Source Methods p. 10: the reference-sphere coefficient implied by Eq. (11).
This is a parameter change within the stated `3/2` law. -/
noncomputable def referenceAlpha (alpha dragRatio frictionRatio : ℝ) : ℝ :=
  alpha * (frictionRatio / dragRatio) ^ p

/-- Source Methods p. 10: the reference-sphere threshold implied by Eq. (11). -/
noncomputable def referenceCritical (critical dragRatio frictionRatio : ℝ) : ℝ :=
  (dragRatio / frictionRatio) * critical

/-- The source's effective-drag closure, pp. 4 and 10. -/
def orientationCorrectedDrag (coreyFactor settlingDrag : ℝ) : ℝ :=
  coreyFactor * settlingDrag

/-- Main-text drag normalization from the explicit orientation closure. -/
theorem normalized_drag_from_settling
    (coreyFactor settlingDrag sphereDrag : ℝ) :
    normalizedDrag (orientationCorrectedDrag coreyFactor settlingDrag) sphereDrag =
      coreyFactor * settlingDrag / sphereDrag := rfl

/-- Eq. (10): the normalized and direct forms of the shape Shields number agree. -/
theorem shape_shields_eq_normalized
    (drag dragSphere friction frictionSphere angle stress solidDensity fluidDensity
      gravity diameter : ℝ)
    (hdrag : dragSphere ≠ 0)
    (hfriction : friction - Real.tan angle ≠ 0)
    (hrefFriction : frictionSphere - Real.tan angle ≠ 0) :
    shapeShields drag dragSphere friction frictionSphere angle stress solidDensity
      fluidDensity gravity diameter =
      (normalizedDrag drag dragSphere /
        normalizedFriction friction frictionSphere angle) *
        conventionalShields stress solidDensity fluidDensity gravity diameter := by
  unfold shapeShields normalizedDrag normalizedFriction
  field_simp

/-- Eq. (10) reduces to Eq. (9) for a spherical grain. -/
theorem sphere_shape_shields_eq_conventional
    (dragSphere frictionSphere angle stress solidDensity fluidDensity gravity diameter : ℝ)
    (hdrag : dragSphere ≠ 0)
    (hfriction : frictionSphere - Real.tan angle ≠ 0) :
    shapeShields dragSphere dragSphere frictionSphere frictionSphere angle stress
      solidDensity fluidDensity gravity diameter =
      conventionalShields stress solidDensity fluidDensity gravity diameter := by
  unfold shapeShields
  have hden : dragSphere * (frictionSphere - Real.tan angle) ≠ 0 :=
    mul_ne_zero hdrag hfriction
  rw [div_self hden, one_mul]

/-- Rescaling the `3/2` power law; the nonnegative excess stress makes
`(a b)^p = a^p b^p` valid over the reals. -/
theorem flux_rescaling (alpha stress critical scale : ℝ)
    (hscale : 0 < scale) (hexcess : 0 ≤ stress - critical) :
    conventionalFlux alpha stress critical =
      (alpha / scale ^ p) * (scale * stress - scale * critical) ^ p := by
  unfold conventionalFlux
  have hscaled : scale * stress - scale * critical = scale * (stress - critical) := by ring
  rw [hscaled, Real.mul_rpow (le_of_lt hscale) hexcess]
  have hpow : scale ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hscale _)
  field_simp

/-- Eq. (11), directly from Eq. (1), with `s = C*/μ*`.
The sphere reference values are *defined* by the rescaling, not obtained from
the stationary force balance alone. -/
theorem equation_eleven_from_one
    (alpha stress critical dragRatio frictionRatio : ℝ)
    (hdrag : 0 < dragRatio) (hfriction : 0 < frictionRatio)
    (hexcess : 0 ≤ stress - critical) :
    conventionalFlux alpha stress critical =
      (alpha * frictionRatio ^ p / dragRatio ^ p) *
        ((dragRatio / frictionRatio) * stress -
          (dragRatio / frictionRatio) * critical) ^ p := by
  have hscale : 0 < dragRatio / frictionRatio := div_pos hdrag hfriction
  rw [flux_rescaling alpha stress critical (dragRatio / frictionRatio) hscale hexcess]
  have hpow : (dragRatio / frictionRatio) ^ p =
      dragRatio ^ p / frictionRatio ^ p := by
    exact Real.div_rpow (le_of_lt hdrag) (le_of_lt hfriction) p
  rw [hpow]
  have hd : dragRatio ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdrag _)
  have hf : frictionRatio ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hfriction _)
  field_simp

/-- Eq. (2) follows from Eq. (1) when the reference transport coefficient and
threshold are related as printed on p. 4 and beneath Eq. (11). -/
theorem shape_flux_from_conventional
    (alpha alphaSphere stress critical criticalSphere dragRatio frictionRatio : ℝ)
    (hdrag : 0 < dragRatio) (hfriction : 0 < frictionRatio)
    (hexcess : 0 ≤ stress - critical)
    (halpha : alpha = alphaSphere * (dragRatio / frictionRatio) ^ p)
    (hcritical : criticalSphere = (dragRatio / frictionRatio) * critical) :
    conventionalFlux alpha stress critical =
      shapeFlux alphaSphere dragRatio frictionRatio stress criticalSphere := by
  unfold conventionalFlux shapeFlux
  rw [halpha, hcritical]
  have hs : 0 ≤ dragRatio / frictionRatio := le_of_lt (div_pos hdrag hfriction)
  have he : (dragRatio / frictionRatio) * stress -
      (dragRatio / frictionRatio) * critical =
        (dragRatio / frictionRatio) * (stress - critical) := by ring
  rw [he, Real.mul_rpow hs hexcess]
  ring

/-- Eqs. (1), (2), and (11) form one exact identity after *defining* the
reference-sphere parameters. This proof needs no fitted numerical values. -/
theorem equation_two_from_one
    (alpha stress critical dragRatio frictionRatio : ℝ)
    (hdrag : 0 < dragRatio) (hfriction : 0 < frictionRatio)
    (hexcess : 0 ≤ stress - critical) :
    conventionalFlux alpha stress critical =
      shapeFlux (referenceAlpha alpha dragRatio frictionRatio) dragRatio
        frictionRatio stress (referenceCritical critical dragRatio frictionRatio) := by
  rw [equation_eleven_from_one alpha stress critical dragRatio frictionRatio
    hdrag hfriction hexcess]
  unfold shapeFlux referenceAlpha referenceCritical
  rw [Real.div_rpow (le_of_lt hfriction) (le_of_lt hdrag) p]
  have hd : dragRatio ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdrag _)
  field_simp

/-- The normalized coefficients reduce to one for the reference sphere. -/
theorem normalized_coefficients_for_sphere
    (dragSphere frictionSphere angle : ℝ)
    (hdrag : dragSphere ≠ 0)
    (hfriction : frictionSphere - Real.tan angle ≠ 0) :
    normalizedDrag dragSphere dragSphere = 1 ∧
      normalizedFriction frictionSphere frictionSphere angle = 1 := by
  constructor
  · exact div_self hdrag
  · exact div_self hfriction

/-- Consequently, Eq. (2) becomes Eq. (1) for spheres. -/
theorem sphere_shape_flux_eq_conventional
    (alphaSphere stress criticalSphere : ℝ) :
    shapeFlux alphaSphere 1 1 stress criticalSphere =
      conventionalFlux alphaSphere stress criticalSphere := by
  simp [shapeFlux, conventionalFlux]

/-- Eq. (3): drag-only correction of the conventional law. -/
theorem drag_corrected_flux
    (alpha stress critical dragRatio : ℝ)
    (hdrag : 0 < dragRatio) (hexcess : 0 ≤ stress - critical) :
    conventionalFlux alpha stress critical =
      (alpha / dragRatio ^ p) *
        (dragRatio * stress - dragRatio * critical) ^ p :=
  flux_rescaling alpha stress critical dragRatio hdrag hexcess

/-- The exact equality behind the threshold scaling following Eq. (3). -/
theorem drag_corrected_threshold
    (critical criticalSphere dragRatio frictionRatio : ℝ)
    (hdrag : dragRatio ≠ 0)
    (hcritical : critical = (frictionRatio / dragRatio) * criticalSphere) :
    dragRatio * critical = criticalSphere * frictionRatio := by
  rw [hcritical]
  field_simp

/-- The coefficient identity stated below Eq. (3): after the drag-only
correction, the remaining coefficient varies as inverse `μ*^(3/2)`. -/
theorem drag_corrected_alpha
    (alphaSphere dragRatio frictionRatio : ℝ)
    (hdrag : 0 < dragRatio) (hfriction : 0 < frictionRatio) :
    (alphaSphere * (dragRatio / frictionRatio) ^ p) / dragRatio ^ p =
      alphaSphere / frictionRatio ^ p := by
  rw [Real.div_rpow (le_of_lt hdrag) (le_of_lt hfriction) p]
  have hd : dragRatio ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdrag _)
  field_simp

/-- Eq. (12): the conventional critical Shields number in measured drag and
bulk friction, from the stated reference threshold. -/
theorem critical_shields_measured_coefficients
    (drag dragSphere friction frictionSphere angle criticalSphere : ℝ)
    (hdrag : drag ≠ 0) (hdragSphere : dragSphere ≠ 0)
    (hfrictionSphere : frictionSphere - Real.tan angle ≠ 0) :
    (normalizedFriction friction frictionSphere angle /
       normalizedDrag drag dragSphere) * criticalSphere =
      (dragSphere * (friction - Real.tan angle) /
        (drag * (frictionSphere - Real.tan angle))) * criticalSphere := by
  unfold normalizedFriction normalizedDrag
  field_simp

/-- Eqs. (4) and (13): proportionality has the explicit constant shown.
The reference drag, reference threshold and bed angle are held fixed. -/
theorem critical_shields_proportionality
    (drag dragSphere friction frictionSphere angle criticalSphere : ℝ)
    (hdrag : drag ≠ 0)
    (hfrictionSphere : frictionSphere - Real.tan angle ≠ 0) :
    (dragSphere * (friction - Real.tan angle) /
      (drag * (frictionSphere - Real.tan angle))) * criticalSphere =
      (dragSphere * criticalSphere / (frictionSphere - Real.tan angle)) *
        ((friction - Real.tan angle) / drag) := by
  field_simp

/-- Eq. (7) as a numerical ratio away from the stationary threshold. -/
noncomputable def completeShields (dragCoefficient liftCoefficient friction stress
    solidDensity fluidDensity gravity diameter angle : ℝ) : ℝ :=
  3 * (dragCoefficient + friction * liftCoefficient) * stress /
    (4 * (solidDensity - fluidDensity) * gravity * diameter *
      Real.cos angle * (friction - Real.tan angle))

/-- Eq. (8) with the lift term set exactly to zero; this is the quantity
proportional to `C_D τ / ((ρ_s-ρ) g d (μ_s-tan θ))`. -/
noncomputable def noLiftShields (dragCoefficient friction stress solidDensity
    fluidDensity gravity diameter angle : ℝ) : ℝ :=
  3 * dragCoefficient * stress /
    (4 * (solidDensity - fluidDensity) * gravity * diameter *
      Real.cos angle * (friction - Real.tan angle))

/-- Eq. (8) is exact when the lift coefficient is zero. -/
theorem complete_shields_of_zero_lift
    (dragCoefficient friction stress solidDensity fluidDensity gravity diameter angle : ℝ) :
    completeShields dragCoefficient 0 friction stress solidDensity fluidDensity gravity
      diameter angle =
      noLiftShields dragCoefficient friction stress solidDensity fluidDensity gravity
        diameter angle := by
  simp [completeShields, noLiftShields]

/-- Exact residual when source Eq. (8) drops lift. This identifies precisely
what must be small for the approximation to be accurate. -/
theorem lift_omission_error
    (dragCoefficient liftCoefficient friction stress solidDensity fluidDensity
      gravity diameter angle : ℝ) :
    completeShields dragCoefficient liftCoefficient friction stress solidDensity
        fluidDensity gravity diameter angle -
      noLiftShields dragCoefficient friction stress solidDensity fluidDensity
        gravity diameter angle =
      3 * friction * liftCoefficient * stress /
        (4 * (solidDensity - fluidDensity) * gravity * diameter *
          Real.cos angle * (friction - Real.tan angle)) := by
  unfold completeShields noLiftShields
  ring

/-- Exact relative form of the Eq. (8) lift approximation. The fractional
error is governed by `μ_s C_L/C_D`, provided `C_D` is nonzero. -/
theorem lift_omission_relative
    (dragCoefficient liftCoefficient friction stress solidDensity fluidDensity
      gravity diameter angle : ℝ)
    (hdrag : dragCoefficient ≠ 0) :
    completeShields dragCoefficient liftCoefficient friction stress solidDensity
        fluidDensity gravity diameter angle =
      noLiftShields dragCoefficient friction stress solidDensity fluidDensity
        gravity diameter angle *
        (1 + friction * liftCoefficient / dragCoefficient) := by
  unfold completeShields noLiftShields
  field_simp

/-- A quantitative version of the approximation in Eq. (8). If the omitted
lift coefficient contributes at most `ε` times drag, the complete Shields
number differs from its no-lift value by at most `ε` times that value. -/
theorem lift_omission_error_bound
    (dragCoefficient liftCoefficient friction stress solidDensity fluidDensity
      gravity diameter angle epsilon : ℝ)
    (hdrag : dragCoefficient ≠ 0)
    (hsmall : |friction * liftCoefficient| ≤ epsilon * |dragCoefficient|) :
    |completeShields dragCoefficient liftCoefficient friction stress solidDensity
        fluidDensity gravity diameter angle -
      noLiftShields dragCoefficient friction stress solidDensity fluidDensity
        gravity diameter angle| ≤
      epsilon * |noLiftShields dragCoefficient friction stress solidDensity
        fluidDensity gravity diameter angle| := by
  have hrelative := lift_omission_relative dragCoefficient liftCoefficient
    friction stress solidDensity fluidDensity gravity diameter angle hdrag
  have hdiff :
      completeShields dragCoefficient liftCoefficient friction stress solidDensity
          fluidDensity gravity diameter angle -
        noLiftShields dragCoefficient friction stress solidDensity fluidDensity
          gravity diameter angle =
        noLiftShields dragCoefficient friction stress solidDensity fluidDensity
          gravity diameter angle * (friction * liftCoefficient / dragCoefficient) := by
    rw [hrelative]
    ring
  rw [hdiff, abs_mul, abs_div]
  have hdragAbs : 0 < |dragCoefficient| := abs_pos.mpr hdrag
  have hratio : |friction * liftCoefficient| / |dragCoefficient| ≤ epsilon :=
    (div_le_iff₀ hdragAbs).2 hsmall
  nlinarith [mul_le_mul_of_nonneg_left hratio
    (abs_nonneg (noLiftShields dragCoefficient friction stress solidDensity
      fluidDensity gravity diameter angle))]

/-- Source Eq. (8), made exact by naming the factor omitted by `∝` and
setting lift to zero. -/
theorem no_lift_shields_from_conventional
    (dragCoefficient friction stress solidDensity fluidDensity gravity diameter angle : ℝ)
    (hdensity : solidDensity - fluidDensity ≠ 0) (hg : gravity ≠ 0)
    (hd : diameter ≠ 0) (hcos : Real.cos angle ≠ 0)
    (hfriction : friction - Real.tan angle ≠ 0) :
    noLiftShields dragCoefficient friction stress solidDensity fluidDensity
        gravity diameter angle =
      (3 / (4 * Real.cos angle)) *
        (dragCoefficient / (friction - Real.tan angle)) *
        conventionalShields stress solidDensity fluidDensity gravity diameter := by
  unfold noLiftShields conventionalShields
  field_simp

/-- With the source's no-lift approximation, stationary Eq. (7) determines
the conventional critical Shields number from drag and contact friction.
This is the force-law step behind the threshold scaling in Eqs. (4), (12),
and (13), rather than merely a change of fitted parameters. -/
theorem critical_shields_from_no_lift_balance
    (dragCoefficient friction stress solidDensity fluidDensity gravity
      diameter angle : ℝ)
    (hdrag : dragCoefficient ≠ 0)
    (hdensity : solidDensity - fluidDensity ≠ 0)
    (hgravity : gravity ≠ 0) (hdiameter : diameter ≠ 0)
    (hbalance :
      3 * dragCoefficient * stress =
        4 * (solidDensity - fluidDensity) * gravity * diameter *
          Real.cos angle * (friction - Real.tan angle)) :
    conventionalShields stress solidDensity fluidDensity gravity diameter =
      4 * Real.cos angle * (friction - Real.tan angle) /
        (3 * dragCoefficient) := by
  unfold conventionalShields
  field_simp
  nlinarith [hbalance]

/-- Comparing the no-lift stationary threshold for an arbitrary grain with
the reference sphere gives the paper's `μ*/C*` scaling. Both threshold
formulae must refer to the same bed angle and equivalent-diameter regime. -/
theorem no_lift_reference_threshold_scaling
    (drag dragSphere friction frictionSphere angle critical criticalSphere : ℝ)
    (hdrag : drag ≠ 0) (hdragSphere : dragSphere ≠ 0)
    (hfrictionSphere : frictionSphere - Real.tan angle ≠ 0)
    (hcritical : critical =
      4 * Real.cos angle * (friction - Real.tan angle) / (3 * drag))
    (hreference : criticalSphere =
      4 * Real.cos angle * (frictionSphere - Real.tan angle) /
        (3 * dragSphere)) :
    critical =
      (normalizedFriction friction frictionSphere angle /
        normalizedDrag drag dragSphere) * criticalSphere := by
  rw [hcritical, hreference]
  unfold normalizedFriction normalizedDrag
  field_simp

/-- Eqs. (5)–(7) composed: stationarity plus Newton's law, the stated
drag/lift/contact closures, spherical area and volume, and the shear-velocity
relation yield a complete Shields number of one at threshold. -/
theorem complete_shields_from_stationary_newton
    (mass acceleration netForce drag lift friction weight buoyancy
      fluidDensity solidDensity gravity diameter angle shearVelocity stress
      dragCoefficient liftCoefficient staticFriction : ℝ)
    (hdiameter : diameter ≠ 0) (hcos : Real.cos angle ≠ 0)
    (hdenominator :
      4 * (solidDensity - fluidDensity) * gravity * diameter *
        Real.cos angle * (staticFriction - Real.tan angle) ≠ 0)
    (hnewton : netForce = mass * acceleration) (hstationary : acceleration = 0)
    (hcomponents : netForce =
      drag + (weight - buoyancy) * Real.sin angle - friction)
    (hcontact : friction = staticFriction *
      ((weight - buoyancy) * Real.cos angle - lift))
    (hdrag : drag = fluidDensity * dragCoefficient * shearVelocity ^ 2 *
      sphereArea diameter / 2)
    (hlift : lift = fluidDensity * liftCoefficient * shearVelocity ^ 2 *
      sphereArea diameter / 2)
    (hweight : weight = solidDensity * gravity * sphereVolume diameter)
    (hbuoyancy : buoyancy = fluidDensity * gravity * sphereVolume diameter)
    (hstress : fluidDensity * shearVelocity ^ 2 = stress) :
    completeShields dragCoefficient liftCoefficient staticFriction stress
      solidDensity fluidDensity gravity diameter angle = 1 := by
  have hthreshold := threshold_balance_of_stationary_newton mass acceleration
    netForce drag weight buoyancy lift friction staticFriction (Real.sin angle)
    (Real.cos angle) hnewton hstationary hcomponents hcontact
  have hcombined := combined_fluid_force_at_threshold drag weight buoyancy lift
    staticFriction (Real.sin angle) (Real.cos angle) hthreshold
  rw [hdrag, hlift, hweight, hbuoyancy] at hcombined
  rw [drag_stress_substitution fluidDensity dragCoefficient shearVelocity
    (sphereArea diameter) stress hstress,
    lift_stress_substitution fluidDensity liftCoefficient shearVelocity
      (sphereArea diameter) stress hstress] at hcombined
  have hforce :
      (dragCoefficient + staticFriction * liftCoefficient) * stress *
          sphereArea diameter / 2 =
        (solidDensity - fluidDensity) * gravity * sphereVolume diameter *
          (staticFriction * Real.cos angle - Real.sin angle) := by
    linear_combination hcombined
  have hconverted := sphere_force_balance_to_complete_shields dragCoefficient
    liftCoefficient staticFriction stress solidDensity fluidDensity gravity diameter
    (Real.sin angle) (Real.cos angle) hdiameter hforce
  exact complete_shields_eq_one_at_threshold dragCoefficient liftCoefficient
    staticFriction stress solidDensity fluidDensity gravity diameter angle hcos
    hdenominator hconverted

/-- Relative submerged density used in Eqs. (14)–(15). -/
noncomputable def relativeDensity (solidDensity fluidDensity : ℝ) : ℝ :=
  (solidDensity - fluidDensity) / fluidDensity

/-- Eq. (14): terminal Newton balance for a volume-equivalent sphere implies
the still-water settling drag coefficient. -/
theorem settling_drag_from_terminal_balance
    (solidDensity fluidDensity gravity diameter settlingSpeed settlingDrag : ℝ)
    (hfluid : fluidDensity ≠ 0) (hdiameter : diameter ≠ 0)
    (hspeed : settlingSpeed ≠ 0)
    (hterminal :
      fluidDensity * settlingDrag * settlingSpeed ^ 2 * sphereArea diameter / 2 =
        (solidDensity - fluidDensity) * gravity * sphereVolume diameter) :
    settlingDrag =
      4 * relativeDensity solidDensity fluidDensity * gravity * diameter /
        (3 * settlingSpeed ^ 2) := by
  unfold sphereArea sphereVolume at hterminal
  have hgeom : Real.pi * diameter ^ 2 ≠ 0 :=
    mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hdiameter)
  have hscaled := congrArg (fun value : ℝ => 24 * value) hterminal
  have hcommon : (Real.pi * diameter ^ 2) *
      (3 * fluidDensity * settlingDrag * settlingSpeed ^ 2) =
      (Real.pi * diameter ^ 2) *
        (4 * (solidDensity - fluidDensity) * gravity * diameter) := by
    nlinarith [hscaled]
  have hreduced := (mul_left_cancel₀ hgeom) hcommon
  unfold relativeDensity
  have hden : 3 * fluidDensity * settlingSpeed ^ 2 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) hfluid) (pow_ne_zero 2 hspeed)
  apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hspeed))).2
  field_simp
  nlinarith [hreduced]

/-- Eq. (15) variables: the source uses an empirical logarithmic correlation,
so these are definitions rather than consequences of Newton balance. -/
noncomputable def settlingW (sphereSpeed relativeDensity gravity viscosity : ℝ) : ℝ :=
  sphereSpeed ^ 3 / (relativeDensity * gravity * viscosity)

noncomputable def settlingD (relativeDensity gravity diameter viscosity : ℝ) : ℝ :=
  relativeDensity * gravity * diameter ^ 3 / viscosity ^ 2

/-- Source Methods p. 10: nondimensional volumetric sediment flux per width.
`R` here is submerged relative density, not hydraulic radius. -/
noncomputable def nondimensionalFlux (volumeFlux relativeDensity gravity diameter : ℝ) : ℝ :=
  volumeFlux / Real.sqrt (relativeDensity * gravity * diameter ^ 3)

/-- Source Methods p. 11: the steady, uniform flow depth-slope closure used
to estimate bed stress. `hydraulicRadius` and `surfaceSlope` are field inputs. -/
def depthSlopeStress (fluidDensity gravity hydraulicRadius surfaceSlope : ℝ) : ℝ :=
  fluidDensity * gravity * hydraulicRadius * surfaceSlope

noncomputable def settlingLogFit (logD : ℝ) : ℝ :=
  -3.76715 + 1.92944 * logD - 0.09815 * logD ^ 2 -
    0.00575 * logD ^ 3 + 0.00056 * logD ^ 4

/-- Mathematical inversion of the empirical Eq. (15) input. The preprint
prints `log` without specifying its base, so the base is an explicit model
parameter. This does not prove the empirical polynomial from physics. -/
theorem settling_correlation_inversion (logBase W D : ℝ)
    (hbase : 0 < logBase) (hbaseOne : logBase ≠ 1) (hW : 0 < W)
    (hfit : Real.logb logBase W =
      settlingLogFit (Real.logb logBase D)) :
    W = logBase ^ (settlingLogFit (Real.logb logBase D)) := by
  rw [← hfit, Real.rpow_logb hbase hbaseOne hW]

#print axioms shape_shields_eq_normalized
#print axioms normalized_drag_from_settling
#print axioms sphere_shape_shields_eq_conventional
#print axioms flux_rescaling
#print axioms equation_eleven_from_one
#print axioms shape_flux_from_conventional
#print axioms equation_two_from_one
#print axioms normalized_coefficients_for_sphere
#print axioms sphere_shape_flux_eq_conventional
#print axioms drag_corrected_flux
#print axioms drag_corrected_threshold
#print axioms drag_corrected_alpha
#print axioms critical_shields_measured_coefficients
#print axioms critical_shields_proportionality
#print axioms complete_shields_of_zero_lift
#print axioms lift_omission_error
#print axioms lift_omission_relative
#print axioms lift_omission_error_bound
#print axioms no_lift_shields_from_conventional
#print axioms critical_shields_from_no_lift_balance
#print axioms no_lift_reference_threshold_scaling
#print axioms complete_shields_from_stationary_newton
#print axioms settling_drag_from_terminal_balance
#print axioms settling_correlation_inversion

end GeoLean.Geophysics.GrainShapeTransport
