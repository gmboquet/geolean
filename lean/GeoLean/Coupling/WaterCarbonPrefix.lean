import GeoLean.FEM.ConservativeCellTransfer

/-! Signed transfer on a common finite clock. The verifier must authenticate the
source and receiver originals and their rational projections before applying
the overlap arithmetic. -/
namespace GeoLean.Coupling.WaterCarbonPrefix
open GeoLean.General
open GeoLean.FEM.ConservativeCellTransfer
open scoped BigOperators

structure Support where
  transferRequest : SourceIndex
  donorField : SourceIndex
  donorMesh : SourceIndex
  receiverMesh : SourceIndex
  overlapAreas : SourceIndex
  commonClock : SourceIndex
  receiverDeclaration : SourceIndex
  deriving DecidableEq

variable {Donor Receiver : Type*} [Fintype Donor] [Fintype Receiver]
variable {windows : Nat}

/-- Rate densities are integrated using the original time-cell widths. A cut
ranges from the opening coordinate to the final boundary of that grid. -/
def prefixIntegral (width : Fin windows → ℚ) (cut : Fin (windows + 1)) (rate : Fin windows → ℚ) : ℚ :=
  ∑ time ∈ Finset.univ.filter (fun time => time.val < cut.val), width time * rate time

structure Checked (selected submitted : Support) (weights : Weights Donor Receiver)
    (width : Fin windows → ℚ) : Type where
  sameSupport : submitted = selected
  balanced : Balanced weights
  positiveWidth : ∀ time, 0 < width time

def check (selected submitted : Support) (weights : Weights Donor Receiver)
    (width : Fin windows → ℚ) : Option (Checked selected submitted weights width) :=
  if valid : submitted = selected ∧ Balanced weights ∧ (∀ time, 0 < width time) then
    some ⟨valid.1, valid.2.1, valid.2.2⟩
  else none

theorem check_accepts (selected submitted : Support) (weights : Weights Donor Receiver)
    (width : Fin windows → ℚ) :
    (check selected submitted weights width).isSome = true ↔
      submitted = selected ∧ Balanced weights ∧ (∀ time, 0 < width time) := by
  unfold check
  split <;> simp_all

variable {selected submitted : Support} {weights : Weights Donor Receiver} {width : Fin windows → ℚ}

theorem Checked.conserves_signed_prefix (checked : Checked selected submitted weights width)
    (cut : Fin (windows + 1)) (rate : Fin windows → Donor → ℚ) :
    prefixIntegral width cut (fun time =>
      ∑ receiver, weights.destinationVolume receiver * weights.remap (rate time) receiver) =
    prefixIntegral width cut (fun time => ∑ donor, weights.sourceVolume donor * rate time donor) := by
  unfold prefixIntegral
  apply Finset.sum_congr rfl
  intro time _
  simp only [weights.remap_conserves_integral checked.balanced]

/-- Only donors that overlap the selected receiver contribute to the rate
error. The cumulative bound retains the same time support as the transfer. -/
theorem Checked.receiver_prefix_error (checked : Checked selected submitted weights width)
    (cut : Fin (windows + 1)) (receiver : Receiver) (rate : Fin windows → Donor → ℚ)
    (reference radius : Fin windows → ℚ)
    (enclosed : ∀ time donor, 0 < weights.overlap receiver donor →
      |rate time donor - reference time| ≤ radius time) :
    |prefixIntegral width cut (fun time => weights.remap (rate time) receiver) -
      prefixIntegral width cut reference| ≤ prefixIntegral width cut radius := by
  simp only [prefixIntegral, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ time ∈ Finset.univ.filter (fun time => time.val < cut.val),
        |width time * (weights.remap (rate time) receiver - reference time)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro time _
      rw [abs_mul, abs_of_pos (checked.positiveWidth time)]
      exact mul_le_mul_of_nonneg_left
        (weights.remap_local_error checked.balanced (rate time) receiver (reference time)
          (radius time) (enclosed time))
        (checked.positiveWidth time).le

omit [Fintype Receiver] in
/-- A shared signed amplitude remains the same scalar after remap and
integration. This lets cancellations follow the measured response fields. -/
theorem receiver_prefix_affine (weights : Weights Donor Receiver) (width : Fin windows → ℚ)
    (cut : Fin (windows + 1)) (receiver : Receiver) (nominal response : Fin windows → Donor → ℚ)
    (amplitude : ℚ) :
    prefixIntegral width cut (fun time => weights.remap
      (fun donor => nominal time donor + amplitude * response time donor) receiver) =
    prefixIntegral width cut (fun time => weights.remap (nominal time) receiver) +
      amplitude * prefixIntegral width cut (fun time => weights.remap (response time) receiver) := by
  have remap_affine (time : Fin windows) :
      weights.remap (fun donor => nominal time donor + amplitude * response time donor) receiver =
        weights.remap (nominal time) receiver + amplitude * weights.remap (response time) receiver := by
    unfold Weights.remap
    have scale :
        (∑ donor, weights.overlap receiver donor * (amplitude * response time donor)) =
          amplitude * (∑ donor, weights.overlap receiver donor * response time donor) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro donor _
      ring
    simp only [mul_add, Finset.sum_add_distrib, add_div, scale, mul_div_assoc]
  simp only [prefixIntegral, remap_affine, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro time _
  ring

/-- The nominal and response enclosures propagate through the same shared
amplitude on each receiver prefix. Both enclosures use the selected support. -/
theorem Checked.receiver_shared_prefix_error (checked : Checked selected submitted weights width)
    (cut : Fin (windows + 1)) (receiver : Receiver)
    (nominal response : Fin windows → Donor → ℚ)
    (nominalReference responseReference nominalRadius responseRadius : Fin windows → ℚ)
    (amplitude : ℚ)
    (nominalEnclosed : ∀ time donor, 0 < weights.overlap receiver donor →
      |nominal time donor - nominalReference time| ≤ nominalRadius time)
    (responseEnclosed : ∀ time donor, 0 < weights.overlap receiver donor →
      |response time donor - responseReference time| ≤ responseRadius time) :
    |prefixIntegral width cut (fun time => weights.remap
        (fun donor => nominal time donor + amplitude * response time donor) receiver) -
      (prefixIntegral width cut nominalReference + amplitude * prefixIntegral width cut responseReference)| ≤
      prefixIntegral width cut nominalRadius + |amplitude| * prefixIntegral width cut responseRadius := by
  let nominalError := prefixIntegral width cut (fun time => weights.remap (nominal time) receiver) -
    prefixIntegral width cut nominalReference
  let responseError := prefixIntegral width cut (fun time => weights.remap (response time) receiver) -
    prefixIntegral width cut responseReference
  rw [receiver_prefix_affine]
  have combine :
      prefixIntegral width cut (fun time => weights.remap (nominal time) receiver) +
          amplitude * prefixIntegral width cut (fun time => weights.remap (response time) receiver) -
        (prefixIntegral width cut nominalReference + amplitude * prefixIntegral width cut responseReference) =
      nominalError + amplitude * responseError := by
    dsimp [nominalError, responseError]
    ring
  rw [combine]
  calc
    |nominalError + amplitude * responseError| ≤ |nominalError| + |amplitude * responseError| :=
      abs_add_le _ _
    _ = |nominalError| + |amplitude| * |responseError| := by rw [abs_mul]
    _ ≤ _ := add_le_add
      (checked.receiver_prefix_error cut receiver nominal nominalReference nominalRadius nominalEnclosed)
      (mul_le_mul_of_nonneg_left
        (checked.receiver_prefix_error cut receiver response responseReference responseRadius responseEnclosed)
        (abs_nonneg amplitude))

#print axioms check_accepts
#print axioms Checked.conserves_signed_prefix
#print axioms Checked.receiver_prefix_error
#print axioms receiver_prefix_affine

end GeoLean.Coupling.WaterCarbonPrefix
