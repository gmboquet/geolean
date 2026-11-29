import GeoLean.General.ScientificTypes

/-! The registered ideal parallel-plate flow lane for one fixed fracture segment.
These rational enclosures assume the supplied bands and the ideal law apply.
Geometry, observation custody, and actual hydraulic applicability are separate. -/
namespace GeoLean.Oil.R02.FractureConductance

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (value : ℚ) : Prop := band.lower ≤ value ∧ value ≤ band.upper

def Band.add (x y : Band) : Band := ⟨x.lower + y.lower, x.upper + y.upper⟩
def Band.sub (x y : Band) : Band := ⟨x.lower - y.upper, x.upper - y.lower⟩

theorem Band.add_contains {x y : Band} {a b : ℚ} (left : x.Contains a) (right : y.Contains b) :
    (x.add y).Contains (a + b) :=
  ⟨add_le_add left.1 right.1, add_le_add left.2 right.2⟩

theorem Band.sub_contains {x y : Band} {a b : ℚ} (left : x.Contains a) (right : y.Contains b) :
    (x.sub y).Contains (a - b) :=
  ⟨sub_le_sub left.1 right.2, sub_le_sub left.2 right.1⟩

def Band.product (x y : Band) : Band :=
  ⟨min (min (x.lower * y.lower) (x.upper * y.lower)) (min (x.lower * y.upper) (x.upper * y.upper)),
   max (max (x.lower * y.lower) (x.upper * y.lower)) (max (x.lower * y.upper) (x.upper * y.upper))⟩

private theorem leftCorner {x : Band} {a : ℚ} (inside : x.Contains a) (b : ℚ) :
    min (x.lower * b) (x.upper * b) ≤ a * b ∧ a * b ≤ max (x.lower * b) (x.upper * b) := by
  by_cases positive : 0 ≤ b
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right inside.1 positive),
      (mul_le_mul_of_nonneg_right inside.2 positive).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right inside.2 (le_of_not_ge positive)),
      (mul_le_mul_of_nonpos_right inside.1 (le_of_not_ge positive)).trans (le_max_left _ _)⟩

/-- The exact four-corner product bounds the signed pressure effect. -/
theorem Band.conductance_product_contains {x y : Band} {a b : ℚ}
    (conductance : x.Contains a) (pressure : y.Contains b) (nonnegative : 0 ≤ a) :
    (x.product y).Contains (a * b) :=
  ⟨(min_le_left _ _).trans ((leftCorner conductance y.lower).1.trans
      (mul_le_mul_of_nonneg_left pressure.1 nonnegative)),
   (mul_le_mul_of_nonneg_left pressure.2 nonnegative).trans
     ((leftCorner conductance y.upper).2.trans (le_max_right _ _))⟩

def Band.absoluteUpper (band : Band) : ℚ := max |band.lower| |band.upper|

theorem Band.absolute_upper_sound {band : Band} {value : ℚ} (within : band.Contains value) :
    |value| ≤ band.absoluteUpper :=
  abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans within.1),
    within.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

structure Geometry where
  referenceAperture : Band
  width : Band
  length : Band
  viscosity : Band
  deriving DecidableEq

def Geometry.Positive (geometry : Geometry) : Prop :=
  0 < geometry.referenceAperture.lower ∧ 0 < geometry.width.lower ∧
  0 < geometry.length.lower ∧ 0 < geometry.viscosity.lower

instance (geometry : Geometry) : Decidable geometry.Positive := by
  unfold Geometry.Positive
  infer_instance

structure Stage where
  pressureFrom : Band
  pressureTo : Band
  opening : Band
  reportedFlow : Band
  deriving DecidableEq

def idealConductance (width aperture length viscosity : ℚ) : ℚ :=
  width * aperture ^ 3 / (12 * viscosity * length)

def Geometry.conductance (geometry : Geometry) (aperture : Band) : Band :=
  ⟨idealConductance geometry.width.lower aperture.lower geometry.length.upper geometry.viscosity.upper,
   idealConductance geometry.width.upper aperture.upper geometry.length.lower geometry.viscosity.lower⟩

theorem Geometry.conductance_contains {geometry : Geometry} {band : Band} {a w l μ : ℚ}
    (positive : geometry.Positive) (aperturePositive : 0 < band.lower)
    (aperture : band.Contains a) (width : geometry.width.Contains w)
    (length : geometry.length.Contains l) (viscosity : geometry.viscosity.Contains μ) :
    (geometry.conductance band).Contains (idealConductance w a l μ) := by
  obtain ⟨_, widthPositive, lengthPositive, viscosityPositive⟩ := positive
  have actualAperture := aperturePositive.trans_le aperture.1
  have actualWidth := widthPositive.trans_le width.1
  have actualLength := lengthPositive.trans_le length.1
  have actualViscosity := viscosityPositive.trans_le viscosity.1
  have upperWidth := actualWidth.trans_le width.2
  have upperLength := actualLength.trans_le length.2
  have upperViscosity := actualViscosity.trans_le viscosity.2
  have twelve : (0 : ℚ) ≤ 12 := by norm_num
  have numeratorLower : geometry.width.lower * band.lower ^ 3 ≤ w * a ^ 3 := by
    exact mul_le_mul width.1 (pow_le_pow_left₀ aperturePositive.le aperture.1 3)
      (pow_nonneg aperturePositive.le _) actualWidth.le
  have numeratorUpper : w * a ^ 3 ≤ geometry.width.upper * band.upper ^ 3 := by
    exact mul_le_mul width.2 (pow_le_pow_left₀ actualAperture.le aperture.2 3)
      (pow_nonneg actualAperture.le _) upperWidth.le
  have denominatorLower : 12 * geometry.viscosity.lower * geometry.length.lower ≤ 12 * μ * l :=
    mul_le_mul (mul_le_mul_of_nonneg_left viscosity.1 twelve) length.1 lengthPositive.le
      (mul_nonneg twelve actualViscosity.le)
  have denominatorUpper : 12 * μ * l ≤ 12 * geometry.viscosity.upper * geometry.length.upper :=
    mul_le_mul (mul_le_mul_of_nonneg_left viscosity.2 twelve) length.2 actualLength.le
      (mul_nonneg twelve upperViscosity.le)
  have lowPositive : 0 < 12 * geometry.viscosity.lower * geometry.length.lower := by positivity
  have midPositive : 0 < 12 * μ * l := by positivity
  have highPositive : 0 < 12 * geometry.viscosity.upper * geometry.length.upper := by positivity
  change idealConductance _ _ _ _ ≤ idealConductance _ _ _ _ ∧
    idealConductance _ _ _ _ ≤ idealConductance _ _ _ _
  unfold idealConductance
  refine ⟨(div_le_div_of_nonneg_right numeratorLower highPositive.le).trans ?_,
    (div_le_div_of_nonneg_right numeratorUpper midPositive.le).trans ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) midPositive denominatorUpper
  · exact div_le_div_of_nonneg_left
      (mul_nonneg upperWidth.le (pow_nonneg (actualAperture.trans_le aperture.2).le _))
      lowPositive denominatorLower

inductive Decision where
  | within
  | outside
  | unresolved
  deriving DecidableEq, Repr

def decideTolerance (residual : Band) (tolerance : ℚ) : Decision :=
  if -tolerance ≤ residual.lower ∧ residual.lower ≤ residual.upper ∧ residual.upper ≤ tolerance then .within
  else if residual.upper < -tolerance ∨ tolerance < residual.lower then .outside
  else .unresolved

theorem within_tolerance_sound {residual : Band} {tolerance value : ℚ}
    (assessment : decideTolerance residual tolerance = .within) (within : residual.Contains value) :
    |value| ≤ tolerance := by
  unfold decideTolerance at assessment
  split at assessment
  · rename_i accepted
    exact abs_le.mpr ⟨accepted.1.trans within.1, within.2.trans accepted.2.2⟩
  · split at assessment <;> contradiction

theorem outside_tolerance_sound {residual : Band} {tolerance value : ℚ}
    (assessment : decideTolerance residual tolerance = .outside) (within : residual.Contains value) :
    tolerance < |value| := by
  unfold decideTolerance at assessment
  split at assessment
  · contradiction
  · split at assessment
    · rename_i outside
      by_contra bound
      have accepted := abs_le.mp (le_of_not_gt bound)
      rcases outside with low | high
      · exact (not_lt_of_ge (accepted.1.trans within.2)) low
      · exact (not_lt_of_ge (within.1.trans accepted.2)) high
    · contradiction

def combineDecisions (reference changed : Decision) : Decision :=
  if reference = .outside ∨ changed = .outside then .outside
  else if reference = .within ∧ changed = .within then .within
  else .unresolved

structure StageResult where
  aperture : Band
  pressureDrop : Band
  conductance : Band
  expectedFlow : Band
  reportedFlow : Band
  residual : Band
  residualAbsoluteUpper : ℚ
  tolerance : ℚ
  decision : Decision
  deriving DecidableEq, Repr

def projectStage (geometry : Geometry) (tolerance : ℚ) (stage : Stage) : StageResult :=
  let aperture := geometry.referenceAperture.add stage.opening
  let drop := stage.pressureFrom.sub stage.pressureTo
  let conductance := geometry.conductance aperture
  let expected := conductance.product drop
  let residual := stage.reportedFlow.sub expected
  ⟨aperture, drop, conductance, expected, stage.reportedFlow, residual,
    residual.absoluteUpper, tolerance, decideTolerance residual tolerance⟩

structure StageValues where
  referenceAperture : ℚ
  width : ℚ
  length : ℚ
  viscosity : ℚ
  opening : ℚ
  pressureFrom : ℚ
  pressureTo : ℚ
  reportedFlow : ℚ

def StageValues.Within (point : StageValues) (geometry : Geometry) (stage : Stage) : Prop :=
  geometry.referenceAperture.Contains point.referenceAperture ∧ geometry.width.Contains point.width ∧
  geometry.length.Contains point.length ∧ geometry.viscosity.Contains point.viscosity ∧
  stage.opening.Contains point.opening ∧ stage.pressureFrom.Contains point.pressureFrom ∧
  stage.pressureTo.Contains point.pressureTo ∧ stage.reportedFlow.Contains point.reportedFlow

def StageValues.idealFlow (point : StageValues) : ℚ :=
  idealConductance point.width (point.referenceAperture + point.opening) point.length point.viscosity *
    (point.pressureFrom - point.pressureTo)

/-- Conditional projection on the positive, steady one-phase segment.
The same original stage must supply pressure, opening and reported flow. -/
theorem project_stage_encloses {geometry : Geometry} {stage : Stage} {point : StageValues}
    (positive : geometry.Positive) (openSegment : 0 < (geometry.referenceAperture.add stage.opening).lower)
    (inside : point.Within geometry stage) (tolerance : ℚ) :
    let row := projectStage geometry tolerance stage
    row.expectedFlow.Contains point.idealFlow ∧ row.residual.Contains (point.reportedFlow - point.idealFlow) ∧
    |point.reportedFlow - point.idealFlow| ≤ row.residualAbsoluteUpper := by
  obtain ⟨base, width, length, viscosity, opening, fromPressure, toPressure, reported⟩ := inside
  have aperture := Band.add_contains base opening
  have drop := Band.sub_contains fromPressure toPressure
  have conductance := geometry.conductance_contains positive openSegment aperture width length viscosity
  have openPoint : 0 < point.referenceAperture + point.opening := openSegment.trans_le aperture.1
  have widthPositive : 0 < point.width := positive.2.1.trans_le width.1
  have lengthPositive : 0 < point.length := positive.2.2.1.trans_le length.1
  have viscosityPositive : 0 < point.viscosity := positive.2.2.2.trans_le viscosity.1
  have conductancePositive :
      0 ≤ idealConductance point.width (point.referenceAperture + point.opening) point.length point.viscosity := by
    unfold idealConductance
    positivity
  have flow := Band.conductance_product_contains conductance drop conductancePositive
  have residual := Band.sub_contains reported flow
  exact ⟨flow, residual, Band.absolute_upper_sound residual⟩

#print axioms Geometry.conductance_contains
#print axioms project_stage_encloses

end GeoLean.Oil.R02.FractureConductance
