import GeoLean.Numerics.CartesianJunctionBalance
import GeoLean.Numerics.ReflectingNormalFlux
import GeoLean.Numerics.SurveyedPolygonHydrostatics
import Mathlib.Tactic

/-!
# Paired correction for an open boundary aperture

The native reflecting face and the replacement aperture occupy the same full
receiving face over the same time slab. The vector measure points from the
first cell into the receiving cell. Face length and time can both be included
in this measure. The common water and momentum impulses are already extensive.
The correction acts on the additive update before any subsequent source solve.
-/

namespace GeoLean.Numerics.PairedApertureCorrection

open PlanarTurn (Plane)
open SurveyedPolygonHydrostatics
  (restDepth reconstructedDepth hydrostatic_face_at_rest)
open WetBedProjection (pressure)

abbrev Inventory := ℝ × Plane

/-- Keep the independent contributions from both cells and exchange one
oriented water impulse and one oriented, pressure-inclusive momentum impulse.
Each cell's own hydrostatic correction is applied on its side. -/
noncomputable def apertureImpulses (water : ℝ) (common measure : Plane)
    (leftCorrection rightCorrection : ℝ) : Inventory × Inventory :=
  ((-water, -(common + leftCorrection • measure)),
    (water, common + rightCorrection • measure))

/-- Replace an already included face contribution within an additive update.
The retained summand can include other faces and independent source impulses. -/
theorem replace_native_contribution {A : Type*} [AddCommGroup A]
    (opening retained oldFace newFace : A) :
    (opening + retained + oldFace) - oldFace + newFace = opening + retained + newFace := by
  abel

/-- Paired common transport contributes zero net water and momentum. The
signed difference of the two bed corrections gives the fixed-structure impulse. -/
theorem aperture_pair_conservation (water : ℝ) (common measure : Plane)
    (leftCorrection rightCorrection : ℝ) :
    (apertureImpulses water common measure leftCorrection rightCorrection).1 +
      (apertureImpulses water common measure leftCorrection rightCorrection).2 =
        (0, (rightCorrection - leftCorrection) • measure) := by
  apply Prod.ext
  · change -water + water = 0
    exact neg_add_cancel water
  · change -(common + leftCorrection • measure) + (common + rightCorrection • measure) = _
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- On the first side the enrolled aperture contribution is added to the
retained update. On the receiving side the old reflecting impulse is removed
before the aperture contribution is added. The old impulse is signed as a
contribution to the receiving cell. -/
theorem corrected_pair_balance (leftRetained rightNative oldReceivingWall : Inventory)
    (water : ℝ) (common measure : Plane) (leftCorrection rightCorrection : ℝ) :
    let pair := apertureImpulses water common measure leftCorrection rightCorrection
    (leftRetained + pair.1) + (rightNative - oldReceivingWall + pair.2) =
      (leftRetained + rightNative - oldReceivingWall) +
        (0, (rightCorrection - leftCorrection) • measure) := by
  dsimp only
  rw [← aperture_pair_conservation water common measure leftCorrection rightCorrection]
  abel

/-- At rest, the water impulse uses the local Lax–Friedrichs dissipation term
and both side corrections use the lifted pressure on their own side. The
coefficient `waterScale` includes the extensive mass-flux integration factor. -/
noncomputable def restingApertureImpulses (gravity stage leftBed rightBed speed waterScale : ℝ)
    (measure : Plane) : Inventory × Inventory :=
  let crest := max leftBed rightBed
  let leftDepth := restDepth stage leftBed
  let rightDepth := restDepth stage rightBed
  let leftLifted := reconstructedDepth leftDepth leftBed crest
  let rightLifted := reconstructedDepth rightDepth rightBed crest
  let leftFace := pressure gravity leftLifted
  let rightFace := pressure gravity rightLifted
  apertureImpulses (waterScale * (speed * (leftLifted - rightLifted) / 2))
    (((leftFace + rightFace) / 2) • measure) measure
    (pressure gravity leftDepth - leftFace) (pressure gravity rightDepth - rightFace)

/-- For a receiving cell with outward measure `-measure`, its former resting
wall contribution has momentum `pressure • measure`. The open aperture has
that same contribution at common stage, including a clipped dry side. -/
theorem resting_receiving_face_eq_wall (gravity stage leftBed rightBed speed waterScale : ℝ)
    (measure : Plane) :
    (restingApertureImpulses gravity stage leftBed rightBed speed waterScale measure).2 =
      (0, pressure gravity (restDepth stage rightBed) • measure) := by
  let crest := max leftBed rightBed
  let leftLifted := reconstructedDepth (restDepth stage leftBed) leftBed crest
  let rightLifted := reconstructedDepth (restDepth stage rightBed) rightBed crest
  have rest := hydrostatic_face_at_rest gravity stage leftBed rightBed speed
  apply Prod.ext
  · change waterScale * (speed * (leftLifted - rightLifted) / 2) = 0
    rw [show speed * (leftLifted - rightLifted) / 2 = 0 from rest.1, mul_zero]
  · change ((pressure gravity leftLifted + pressure gravity rightLifted) / 2) • measure +
        (pressure gravity (restDepth stage rightBed) - pressure gravity rightLifted) • measure = _
    rw [← add_smul]
    exact congrArg (fun side : ℝ × ℝ => side.2 • measure) rest.2

/-- In the native receiving update, removal of the former resting wall and
installation of the paired aperture have zero combined perturbation. -/
theorem receiving_rest_replacement (rightNative : Inventory)
    (gravity stage leftBed rightBed speed waterScale : ℝ) (measure : Plane) :
    rightNative - (0, pressure gravity (restDepth stage rightBed) • measure) +
      (restingApertureImpulses gravity stage leftBed rightBed speed waterScale measure).2 =
        rightNative := by
  rw [resting_receiving_face_eq_wall, sub_add_cancel]

/-- A reflecting face carries zero water in either orientation, even before
the rest assumption. At rest its normal momentum load is the own pressure. -/
theorem reflecting_wall_water_and_rest_pressure (flux depth speed ownPressure : ℝ) :
    ReflectingNormalFlux.numerical flux (-flux) depth depth speed = 0 ∧
    ReflectingNormalFlux.numerical (-flux) flux depth depth speed = 0 ∧
    ReflectingNormalFlux.numerical ownPressure ownPressure 0 0 speed = ownPressure := by
  have water := ReflectingNormalFlux.zero_transport flux depth speed
  refine ⟨water.1, water.2, ?_⟩
  simpa using ReflectingNormalFlux.right_normal_load ownPressure 0 speed

/-- The common water flux is the difference of two nonnegative donor
contributions under the face speed bound. The depths are the admitted
hydrostatically reconstructed depths and the velocities are oriented. -/
theorem rusanov_water_donors {leftDepth rightDepth leftVelocity rightVelocity speed : ℝ}
    (leftDepthNonneg : 0 ≤ leftDepth) (rightDepthNonneg : 0 ≤ rightDepth)
    (leftBound : |leftVelocity| ≤ speed) (rightBound : |rightVelocity| ≤ speed) :
    let left := leftDepth * (speed + leftVelocity) / 2
    let right := rightDepth * (speed - rightVelocity) / 2
    0 ≤ left ∧ 0 ≤ right ∧
      left - right = (leftDepth * leftVelocity + rightDepth * rightVelocity -
        speed * (rightDepth - leftDepth)) / 2 := by
  have leftVelocityBound : -speed ≤ leftVelocity := (abs_le.mp leftBound).1
  have rightVelocityBound : rightVelocity ≤ speed := (abs_le.mp rightBound).2
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonneg (mul_nonneg leftDepthNonneg (by linarith)) (by norm_num)
  · exact div_nonneg (mul_nonneg rightDepthNonneg (sub_nonneg.mpr rightVelocityBound)) (by norm_num)
  · ring

/-- The removed reflecting face has zero gross water transfer. The remaining
native debits and the new gross donor debits must be funded entirely from the
two opening stocks. Opposed arrivals are credited only after this check. -/
theorem gross_aperture_opening_budget
    {leftOpening rightOpening leftOtherDebit rightOtherDebit leftOtherArrival rightOtherArrival
      fromLeft fromRight oldWallWater : ℝ}
    (reflectingWater : oldWallWater = 0)
    (leftCovered : leftOtherDebit + fromLeft ≤ leftOpening)
    (rightCovered : rightOtherDebit + fromRight ≤ rightOpening)
    (leftArrival : 0 ≤ leftOtherArrival) (rightArrival : 0 ≤ rightOtherArrival)
    (leftDonor : 0 ≤ fromLeft) (rightDonor : 0 ≤ fromRight) :
    0 ≤ leftOpening - (leftOtherDebit + fromLeft) ∧
    0 ≤ rightOpening - (rightOtherDebit + fromRight) ∧
    0 ≤ leftOpening - leftOtherDebit + leftOtherArrival - (fromLeft - fromRight) ∧
    0 ≤ (rightOpening - rightOtherDebit + rightOtherArrival + oldWallWater) -
      oldWallWater + (fromLeft - fromRight) := by
  have left := CartesianJunctionBalance.gross_debit_before_arrivals leftCovered
    (add_nonneg leftArrival rightDonor)
  have right := CartesianJunctionBalance.gross_debit_before_arrivals rightCovered
    (add_nonneg rightArrival leftDonor)
  refine ⟨left.1, right.1, ?_, ?_⟩
  · linarith only [left.2]
  · rw [reflectingWater]
    linarith only [right.2]

#print axioms replace_native_contribution
#print axioms aperture_pair_conservation
#print axioms corrected_pair_balance
#print axioms resting_receiving_face_eq_wall
#print axioms receiving_rest_replacement
#print axioms reflecting_wall_water_and_rest_pressure
#print axioms rusanov_water_donors
#print axioms gross_aperture_opening_budget

end GeoLean.Numerics.PairedApertureCorrection
