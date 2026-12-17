import GeoLean.Dynamics.DryInflowFaceEntropy
import Mathlib.Algebra.BigOperators.Intervals

/-! Fully discrete hydrostatic mechanical entropy on a signed finite-volume
reach step, with two conserved momentum coordinates and admissible vacuum. -/
namespace GeoLean.Numerics.SignedReachEntropy

open scoped BigOperators
open GeoLean.Dynamics.DepthIntegratedMomentumSplit (AdmissibleMomentum)
open GeoLean.Dynamics.DryInflowFaceEntropy (stateEnergy energy_from_velocity)

inductive Coordinate
  | water
  | axial
  | transverse

structure State where
  depth : ℝ
  axialVelocity : ℝ
  transverseVelocity : ℝ

noncomputable def State.stored (state : State) : Coordinate → ℝ
  | .water => state.depth
  | .axial => state.depth * state.axialVelocity
  | .transverse => state.depth * state.transverseVelocity

noncomputable def ofConserved (depth axial transverse : ℝ) : State :=
  if depth = 0 then ⟨0, 0, 0⟩ else ⟨depth, axial / depth, transverse / depth⟩

/-- The physical admissibility condition certifies the explicit zero-depth
branch. Neither conserved coordinate is lost in a wet or dry state. -/
theorem of_conserved_coordinates {depth axial transverse : ℝ}
    (valid : AdmissibleMomentum depth axial transverse) :
    let state := ofConserved depth axial transverse
    state.stored .water = depth ∧ state.stored .axial = axial ∧ state.stored .transverse = transverse := by
  by_cases dry : depth = 0
  · obtain ⟨az, tz⟩ := valid.2 dry
    simp [ofConserved, State.stored, dry, az, tz]
  · have axialProduct : depth * (axial / depth) = axial := by rw [mul_comm depth, div_mul_cancel₀ _ dry]
    have transverseProduct : depth * (transverse / depth) = transverse := by
      rw [mul_comm depth, div_mul_cancel₀ _ dry]
    simp [ofConserved, State.stored, dry, axialProduct, transverseProduct]

noncomputable def energy (gravity bed : ℝ) (state : State) : ℝ :=
  state.depth * ((state.axialVelocity ^ 2 + state.transverseVelocity ^ 2) / 2 +
    gravity * state.depth / 2 + gravity * bed)

theorem energy_on_conserved (gravity bed : ℝ) (state : State) :
    energy gravity bed state =
      stateEnergy gravity bed state.depth (state.stored .axial) (state.stored .transverse) :=
  (energy_from_velocity gravity bed state.depth state.axialVelocity state.transverseVelocity).symm

theorem dry_energy {gravity bed : ℝ} (state : State) (dry : state.depth = 0) :
    state.stored .axial = 0 ∧ state.stored .transverse = 0 ∧ energy gravity bed state = 0 := by
  simp [State.stored, energy, dry]

/-- The variance contribution of a single term in a conserved mixture. -/
noncomputable def mixVariance (gravity : ℝ) (donor endpoint : State) : ℝ :=
  donor.depth * ((donor.axialVelocity - endpoint.axialVelocity) ^ 2 +
    (donor.transverseVelocity - endpoint.transverseVelocity) ^ 2) +
      gravity * (donor.depth - endpoint.depth) ^ 2

/-- The three-state Jensen gap, using depth-weighted velocity variances for
both momentum coordinates. The constant bed term cancels by mass balance. -/
theorem mixture_energy_gap (gravity bed retained weightL weightR : ℝ)
    (opening left right endpoint : State) (total : retained + weightL + weightR = 1)
    (depthMix : endpoint.stored .water =
      retained * opening.stored .water + weightL * left.stored .water + weightR * right.stored .water)
    (axialMix : endpoint.stored .axial =
      retained * opening.stored .axial + weightL * left.stored .axial + weightR * right.stored .axial)
    (transverseMix : endpoint.stored .transverse =
      retained * opening.stored .transverse + weightL * left.stored .transverse + weightR * right.stored .transverse) :
    retained * energy gravity bed opening + weightL * energy gravity bed left +
        weightR * energy gravity bed right - energy gravity bed endpoint =
      (retained * mixVariance gravity opening endpoint + weightL * mixVariance gravity left endpoint +
        weightR * mixVariance gravity right endpoint) / 2 := by
  unfold State.stored at depthMix axialMix transverseMix
  unfold energy mixVariance
  linear_combination
    ((endpoint.axialVelocity ^ 2 + endpoint.transverseVelocity ^ 2) / 2 -
      gravity * (endpoint.depth + bed)) * depthMix -
    endpoint.axialVelocity * axialMix - endpoint.transverseVelocity * transverseMix -
    (gravity * endpoint.depth ^ 2 / 2) * total

/-- Scale the face relations by speed so the algebra covers a zero-speed
face without a quotient. Each component uses the same mixture weights. -/
theorem coordinate_update_is_mixture
    {lambda speedL speedR opening left right endpoint physical fluxL fluxR : ℝ}
    (fromLeft : speedL * (left - opening) = fluxL - physical)
    (fromRight : speedR * (right - opening) = physical - fluxR)
    (update : endpoint = opening + lambda * (fluxL - fluxR)) :
    endpoint = (1 - lambda * (speedL + speedR)) * opening +
      lambda * speedL * left + lambda * speedR * right := by
  linear_combination update - lambda * fromLeft - lambda * fromRight

/-- A signed numerical entropy flux at either end supplies a one-face
inequality. The common physical flux of the opening cell cancels. -/
theorem signed_cell_entropy
    (gravity bed lambda speedL speedR : ℝ) (opening left right endpoint : State)
    (physical fluxL fluxR : Coordinate → ℝ)
    (physicalEntropy entropyL entropyR defectL defectR : ℝ)
    (gravityNonnegative : 0 ≤ gravity) (lambdaNonnegative : 0 ≤ lambda)
    (speedLNonnegative : 0 ≤ speedL) (speedRNonnegative : 0 ≤ speedR)
    (cfl : lambda * (speedL + speedR) ≤ 1)
    (openingDepth : 0 ≤ opening.depth) (leftDepth : 0 ≤ left.depth) (rightDepth : 0 ≤ right.depth)
    (fromLeft : ∀ coord, speedL * (left.stored coord - opening.stored coord) = fluxL coord - physical coord)
    (fromRight : ∀ coord, speedR * (right.stored coord - opening.stored coord) = physical coord - fluxR coord)
    (update : ∀ coord, endpoint.stored coord = opening.stored coord + lambda * (fluxL coord - fluxR coord))
    (entropyLeft : speedL * (energy gravity bed left - energy gravity bed opening) +
      physicalEntropy - entropyL ≤ defectL)
    (entropyRight : speedR * (energy gravity bed right - energy gravity bed opening) +
      entropyR - physicalEntropy ≤ defectR) :
    energy gravity bed endpoint - energy gravity bed opening + lambda * (entropyR - entropyL) ≤
      lambda * (defectL + defectR) := by
  let retained := 1 - lambda * (speedL + speedR)
  let weightL := lambda * speedL
  let weightR := lambda * speedR
  have retainedNonnegative : 0 ≤ retained := sub_nonneg.mpr cfl
  have weightLNonnegative : 0 ≤ weightL := mul_nonneg lambdaNonnegative speedLNonnegative
  have weightRNonnegative : 0 ≤ weightR := mul_nonneg lambdaNonnegative speedRNonnegative
  have mix (coord : Coordinate) : endpoint.stored coord =
      retained * opening.stored coord + weightL * left.stored coord + weightR * right.stored coord :=
    coordinate_update_is_mixture (fromLeft coord) (fromRight coord) (update coord)
  have total : retained + weightL + weightR = 1 := by dsimp [retained, weightL, weightR]; ring
  have convex : energy gravity bed endpoint ≤
      retained * energy gravity bed opening + weightL * energy gravity bed left + weightR * energy gravity bed right := by
    apply sub_nonneg.mp
    rw [mixture_energy_gap gravity bed retained weightL weightR opening left right endpoint total
      (mix .water) (mix .axial) (mix .transverse)]
    unfold mixVariance
    positivity
  calc
    _ ≤ (retained * energy gravity bed opening + weightL * energy gravity bed left +
           weightR * energy gravity bed right - energy gravity bed opening) +
           lambda * (entropyR - entropyL) :=
      add_le_add_right (sub_le_sub_right convex _) _
    _ = lambda * ((speedL * (energy gravity bed left - energy gravity bed opening) + physicalEntropy - entropyL) +
        (speedR * (energy gravity bed right - energy gravity bed opening) + entropyR - physicalEntropy)) := by
          dsimp [retained, weightL, weightR]
          ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add entropyLeft entropyRight) lambdaNonnegative

/-- With full-width face entropy rates, lambda is duration per plan area.
With per-width face rates the corresponding common scale is duration
times width. Either convention can use the same scale identity. -/
theorem scale_cell_entropy {area lambda support before after entropyL entropyR defectL defectR : ℝ}
    (areaNonnegative : 0 ≤ area) (scale : area * lambda = support)
    (localBound : after - before + lambda * (entropyR - entropyL) ≤ lambda * (defectL + defectR)) :
    area * (after - before) + support * (entropyR - entropyL) ≤ support * (defectL + defectR) := by
  calc
    _ = area * (after - before + lambda * (entropyR - entropyL)) := by rw [← scale]; ring
    _ ≤ area * (lambda * (defectL + defectR)) := mul_le_mul_of_nonneg_left localBound areaNonnegative
    _ = _ := by rw [← scale]; ring

/-- Every internal numerical entropy interface occurs twice with opposite
signs. The one-face defects remain explicit rather than being discarded. -/
theorem signed_reach_entropy (cells : ℕ) (support : ℝ)
    (area before after face defectL defectR : ℕ → ℝ)
    (localBound : ∀ i ∈ Finset.range cells,
      area i * (after i - before i) + support * (face (i + 1) - face i) ≤
        support * (defectL i + defectR i)) :
    (∑ i ∈ Finset.range cells, area i * (after i - before i)) +
        support * (face cells - face 0) ≤ support * (∑ i ∈ Finset.range cells, (defectL i + defectR i)) := by
  have signedFaces : (∑ i ∈ Finset.range cells, support * (face (i + 1) - face i)) =
      support * (face cells - face 0) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub]
  have summed := Finset.sum_le_sum localBound
  rw [Finset.sum_add_distrib, signedFaces, ← Finset.mul_sum] at summed
  exact summed

#print axioms of_conserved_coordinates
#print axioms mixture_energy_gap
#print axioms coordinate_update_is_mixture
#print axioms signed_cell_entropy
#print axioms scale_cell_entropy
#print axioms signed_reach_entropy

end GeoLean.Numerics.SignedReachEntropy
