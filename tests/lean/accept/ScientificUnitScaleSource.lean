import GeoLean.Scientific.UnitScaleSource

namespace GeoLean.ScientificUnitScaleFixture
open GeoLean.Wire GeoLean.Scientific

set_option maxRecDepth 50000
set_option maxHeartbeats 25000000

private def originalClaim :=
  r#"{"bases":["2/1","1/1","1/1","1/1","1/1","1/1","1/1"],"dimension":["1/2","0/1","0/1","0/1","0/1","0/1","0/1"],"format":"scicert-unit-scale-claim/0.1","lower":"7/5","upper":"3/2"}"#

private def originalWitness := r#"{"degree":2,"powers":[1,0,0,0,0,0,0]}"#
private def changedWitness := r#"{"degree":2,"powers":[2,0,0,0,0,0,0]}"#
private def excessiveDegree := r#"{"degree":4097,"powers":[1,0,0,0,0,0,0]}"#

private def limits : Limits := {bytes := 512, depth := 16, nodes := 64}
private def bytes (source : String) : List UInt8 := source.toUTF8.data.toList

private def axes (entries : List ℚ) : Dimensions.Exponents := fun i => entries.getD i.val 0
private def powers (entries : List Int) : Fin 7 → Int := fun i => entries.getD i.val 0

private def selected : UnitScale.Claim :=
  ⟨axes [2, 1, 1, 1, 1, 1, 1], axes [1 / 2, 0, 0, 0, 0, 0, 0], 7 / 5, 3 / 2⟩
private def witness : UnitScale.Witness := ⟨2, powers [1, 0, 0, 0, 0, 0, 0]⟩
private def wrongPower : UnitScale.Witness := ⟨2, powers [2, 0, 0, 0, 0, 0, 0]⟩

private def projection (claim : UnitScale.Claim) : List ℚ × List ℚ × ℚ × ℚ :=
  ((List.finRange 7).map claim.bases, (List.finRange 7).map claim.dimension, claim.lower, claim.upper)

private theorem axes_eq {first second : Dimensions.Exponents}
    (same : (List.finRange 7).map first = (List.finRange 7).map second) : first = second := by
  funext axis
  have bound : axis.val < (List.finRange 7).length := by rw [List.length_finRange]; exact axis.isLt
  have atAxis := congrArg (fun entries : List ℚ => entries[axis.val]?) same
  simpa only [List.getElem?_map, List.getElem?_eq_getElem bound, List.getElem_finRange,
    Option.map_some, Option.some.injEq] using atAxis

private theorem original_claim_read :
    Fields.decodeBytes (UnitScaleSource.claim? 16) (bytes originalClaim) limits = some selected := by
  have projected :
      (Fields.decodeBytes (UnitScaleSource.claim? 16) (bytes originalClaim) limits).map projection =
        some (projection selected) := by decide +kernel
  cases decoded : Fields.decodeBytes (UnitScaleSource.claim? 16) (bytes originalClaim) limits with
  | none => simp [decoded] at projected
  | some result =>
    have same : projection result = projection selected := by simpa [decoded] using projected
    apply congrArg some
    rcases result with ⟨bases, dimension, lower, upper⟩
    have parts := Prod.mk.inj same
    have dimensions := Prod.mk.inj parts.2
    have ends := Prod.mk.inj dimensions.2
    have basesEq : bases = selected.bases := axes_eq parts.1
    have dimensionEq : dimension = selected.dimension := axes_eq dimensions.1
    have lowerEq : lower = selected.lower := ends.1
    have upperEq : upper = selected.upper := ends.2
    rw [basesEq, dimensionEq, lowerEq, upperEq]

theorem original_scale_has_real_enclosure :
    (7 / 5 : ℝ) ≤ selected.scale ∧ selected.scale ≤ (3 / 2 : ℝ) := by
  have witnessRead : Fields.decodeBytes UnitScaleSource.witness? (bytes originalWitness) limits =
      some witness := rfl
  have exact := (UnitScaleSource.originalDocuments_sound original_claim_read witnessRead (by decide +kernel)).2.2
  norm_num [UnitScale.Claim.denotation, selected] at exact ⊢
  exact exact.2

theorem changed_power_fails_mathematical_check :
    Fields.decodeBytes UnitScaleSource.witness? (bytes changedWitness) limits = some wrongPower ∧
      ¬ selected.Valid wrongPower :=
  ⟨rfl, by decide +kernel⟩

theorem excessive_degree_refused :
    (Fields.decodeBytes UnitScaleSource.witness? (bytes excessiveDegree) limits).isNone = true := by
  decide +kernel

#print axioms original_scale_has_real_enclosure
#print axioms changed_power_fails_mathematical_check
#print axioms excessive_degree_refused

end GeoLean.ScientificUnitScaleFixture
