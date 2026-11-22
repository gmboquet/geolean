import GeoLean.General.ScientificTypes

namespace GeoLean.TimedFrameTransformFixture
open GeoLean.General

private def clock : SourceIndex := ⟨"original-frame-clock", 18⟩
private def originalFrame : CoordinateFrame := ⟨⟨"local-frame", 11⟩, "parent", 3⟩
private def globalFrame : CoordinateFrame := ⟨⟨"canonical-frame", 15⟩, "reference", 3⟩

private abbrev Point := EuclideanSpace ℝ (Fin 3)

private def axisCycle : Fin 3 ≃ Fin 3 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private noncomputable def cycleMap : Point ≃ₗᵢ[ℝ] Point :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ axisCycle

private noncomputable def motion : TimedFrameTransform := by
  classical
  exact {
    source := ⟨"registered-motion", 17⟩
    clock := clock
    origin := originalFrame
    destination := globalFrame
    timeSupport := Set.Icc 0 1
    originDimension := rfl
    destinationDimension := rfl
    atTime := fun time _ => if time = 0 then LinearIsometryEquiv.refl ℝ Point else cycleMap
  }

private theorem earlyTime : (0 : ℝ) ∈ motion.timeSupport := by
  norm_num [motion]

private theorem lateTime : (1 : ℝ) ∈ motion.timeSupport := by
  norm_num [motion]

theorem exact_original_time_selects_identity :
    motion.checkAt clock originalFrame globalFrame earlyTime =
      some (LinearIsometryEquiv.refl ℝ Point) := by
  exact TimedFrameTransform.checkAt_exact.mpr ⟨rfl, rfl, rfl, by simp [motion]⟩

theorem next_original_time_selects_cycle :
    motion.checkAt clock originalFrame globalFrame lateTime = some cycleMap := by
  exact TimedFrameTransform.checkAt_exact.mpr ⟨rfl, rfl, rfl, by norm_num [motion]⟩

theorem next_original_map_moves_the_first_basis_point :
    (cycleMap (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (0 : Fin 3) = 0 ∧
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ) (0 : Fin 3) = 1 := by
  have moved : axisCycle.symm 0 = 1 := by decide +kernel
  constructor
  · change EuclideanSpace.single (0 : Fin 3) (1 : ℝ) (axisCycle.symm 0) = 0
    rw [moved]
    simp [EuclideanSpace.single_apply]
  · simp [EuclideanSpace.single_apply]

theorem changed_original_clock_refused :
    (motion.checkAt {clock with bytes := 19} originalFrame globalFrame lateTime).isNone = true := by
  simp [TimedFrameTransform.checkAt, motion, clock]

theorem changed_original_frame_refused :
    (motion.checkAt clock {originalFrame with parent := "foreign"} globalFrame lateTime).isNone = true := by
  simp [TimedFrameTransform.checkAt, motion, originalFrame]

#print axioms exact_original_time_selects_identity
#print axioms next_original_time_selects_cycle
#print axioms next_original_map_moves_the_first_basis_point
#print axioms changed_original_clock_refused
#print axioms changed_original_frame_refused

end GeoLean.TimedFrameTransformFixture
