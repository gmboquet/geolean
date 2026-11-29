import GeoLean.RiverFormation.R02.AxialExner
import GeoLean.RiverFormation.R02.AxialRemapMeasure

open GeoLean.RiverFormation.R02.AxialRemap
open GeoLean.RiverFormation.R02.AxialExner

/-! Controlled arithmetic matching SciCert's two-grain R02 example. -/

private def pair {α : Type} (sand gravel : α) (grain : Fin 2) : α := if grain = 0 then sand else gravel

private def chart : Chart 2 := ⟨⟨0, 4, by decide +kernel⟩, 1, pair 2 4, by decide +kernel, by decide +kernel⟩

private def bed (name : String) (span : Span) (thickness sand gravel : ℚ) (nonnegative : 0 ≤ thickness)
    (sandNonnegative : 0 ≤ sand) (gravelNonnegative : 0 ≤ gravel) (closed : sand + gravel = 1) : BedCell 2 where
  id := name
  span := span
  thickness := thickness
  porosity := 1 / 2
  fraction := pair sand gravel
  thicknessNonnegative := nonnegative
  porosityNonnegative := by decide +kernel
  porosityBelowOne := by decide +kernel
  fractionNonnegative := by
    intro grain
    unfold pair
    split
    · exact sandNonnegative
    · exact gravelNonnegative
  fractionsClose := by simpa [Fin.sum_univ_two, pair] using closed

private def donorUp := bed "old-upper" ⟨0, 2, by decide +kernel⟩ 2 (3 / 4) (1 / 4)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def donorDown := bed "old-lower" ⟨2, 4, by decide +kernel⟩ 1 (1 / 2) (1 / 2)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def opening : Inventory chart :=
  ⟨0, [donorUp, donorDown], by decide +kernel, .next donorUp (.next donorDown (.empty 4))⟩

private def receiverUp (thickness : ℚ) (nonnegative : 0 ≤ thickness) :=
  bed "upper" ⟨0, 1, by decide +kernel⟩ thickness (2 / 3) (1 / 3) nonnegative (by decide +kernel) (by decide +kernel) (by decide +kernel)
private def receiverDown := bed "lower" ⟨1, 4, by decide +kernel⟩ (5 / 3) (4 / 5) (1 / 5)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def closing (thickness : ℚ) (nonnegative : 0 ≤ thickness) : Inventory chart :=
  let upper := receiverUp thickness nonnegative
  ⟨1, [upper, receiverDown], by
    change ["upper", "lower"].Nodup
    decide, .next upper (.next receiverDown (.empty 4))⟩

private def upstream : Face 2 := ⟨0, pair (.point 2) (.point 1)⟩
private def middleFace : Face 2 := ⟨1, pair ⟨1 / 2, 3 / 2, by decide +kernel⟩ (.point (-1))⟩
private def downstream : Face 2 := ⟨4, fun _ => .point 0⟩

private def event (thickness : ℚ) (nonnegative : 0 ≤ thickness) (sandTolerance : ℚ)
    (toleranceNonnegative : 0 ≤ sandTolerance) : Event opening (closing thickness nonnegative) where
  first := upstream
  last := downstream
  flux := .step (receiverUp thickness nonnegative) (upstream := upstream) (downstream := middleFace)
    (pair (.point (-1 / 2)) (.point (-1))) rfl rfl
    (.step receiverDown (downstream := downstream) (pair (.point (1 / 2)) (.point 0)) rfl rfl (.finish downstream))
  timeOrdered := by
    change (0 : ℚ) < 1
    decide
  firstPosition := rfl
  lastPosition := rfl
  tolerance := pair sandTolerance 0
  toleranceNonnegative := by
    intro grain
    unfold pair
    split
    · exact toleranceNonnegative
    · exact le_rfl

private structure CellReading where
  id : String
  opening : ℚ
  closing : ℚ
  lower : ℚ
  upper : ℚ
  decision : Decision
  deriving DecidableEq

private def observations {inventory : Inventory chart} (run : Event opening inventory) (grain : Fin 2) :
    List CellReading × (ℚ × ℚ × Decision) :=
  let byRow := (run.cellBalances grain).map fun (name, row) =>
    ⟨name, row.opening, row.closing, row.residual.lower, row.residual.upper, row.decision⟩
  let reach := run.reachBalance grain
  (byRow, (reach.residual.lower, reach.residual.upper, reach.decision))

theorem riverR02_sand_and_boundary_cancel : observations (event 3 (by decide +kernel) (1 / 2) (by decide +kernel)) 0 =
    ([⟨"upper", 3 / 2, 2, -1 / 2, 1 / 2, .within⟩, ⟨"lower", 5 / 2, 4, -1 / 2, 1 / 2, .within⟩], (0, 0, .within)) := by
  decide +kernel

theorem riverR02_gravel_signed_boundary : observations (event 3 (by decide +kernel) (1 / 2) (by decide +kernel)) 1 =
    ([⟨"upper", 1, 2, 0, 0, .within⟩, ⟨"lower", 3, 2, 0, 0, .within⟩], (0, 0, .within)) := by
  decide +kernel

theorem riverR02_local_uncertainty_survives : observations (event 3 (by decide +kernel) 0 (by decide +kernel)) 0 =
    ([⟨"upper", 3 / 2, 2, -1 / 2, 1 / 2, .unresolved⟩, ⟨"lower", 5 / 2, 4, -1 / 2, 1 / 2, .unresolved⟩], (0, 0, .within)) := by
  decide +kernel

private def adverse := event 6 (by decide +kernel) (1 / 2) (by decide +kernel)

theorem riverR02_remap_does_not_hide_mass_creation :
    (adverse.reachBalance 0).residual = ⟨2, 2, by decide +kernel⟩ ∧ (adverse.reachBalance 0).decision = .outside ∧
    (adverse.reachBalance 1).residual = ⟨2, 2, by decide +kernel⟩ ∧ (adverse.reachBalance 1).decision = .outside := by
  decide +kernel

theorem riverR02_overall_decision_keeps_local_dispositions :
    (event 3 (by decide) (1 / 2) (by decide +kernel)).decision = .within ∧
    (event 3 (by decide) 0 (by decide)).decision = .unresolved ∧
    (event 6 (by decide) 0 (by decide)).decision = .outside := by
  decide +kernel

private def spans : List Span := [⟨0, 1, by decide⟩, ⟨1, 4, by decide⟩]

theorem riverR02_rejects_partition_gap :
    (Partition.check id 0 4 spans).isSome = true ∧
    (Partition.check id 0 4 [⟨0, 1, by decide⟩, ⟨3 / 2, 4, by decide +kernel⟩]).isSome = false := by
  decide +kernel

private def sourceRows : List (String × (Fin 2 → Band)) :=
  [("upper", pair (.point (-1 / 2)) (.point (-1))), ("lower", pair (.point (1 / 2)) (.point 0))]

theorem riverR02_rejects_moved_face_or_reassigned_source :
    let cells := (closing 3 (by decide)).cells
    (FluxPath.check cells upstream [middleFace, downstream] sourceRows).isSome = true ∧
    (FluxPath.check cells upstream [{ middleFace with position := 2 }, downstream] sourceRows).isSome = false ∧
    (FluxPath.check cells upstream [middleFace, downstream] sourceRows.reverse).isSome = false := by
  decide +kernel

#print axioms Partition.sum_overlap
#print axioms BedCell.transfer_eq_share
#print axioms BedCell.transfer_integral
#print axioms Inventory.remapped_integral
#print axioms Inventory.remap_conserves
#print axioms Band.within_sound
#print axioms Band.outside_sound
#print axioms FluxPath.locally_enclosed
#print axioms Event.reach_identity
#print axioms Event.reach_enclosed
#print axioms riverR02_sand_and_boundary_cancel
#print axioms riverR02_gravel_signed_boundary
#print axioms riverR02_local_uncertainty_survives
#print axioms riverR02_remap_does_not_hide_mass_creation
#print axioms riverR02_overall_decision_keeps_local_dispositions
#print axioms riverR02_rejects_partition_gap
#print axioms riverR02_rejects_moved_face_or_reassigned_source
