import GeoLean.Validation.HeldoutFamilyRisk
import GeoLean.Language.V1.Parser

namespace GeoLeanExamples.HeldoutFamilyRisk

open GeoLean.Validation.HeldoutFamilyRisk
open GeoLean.Validation.AssemblageObservation (upperTail)

set_option maxRecDepth 12000

private def limits : GeoLean.Wire.Limits :=
  { bytes := 2048, depth := 8, nodes := 128, stringChars := 128 }

private def familyOne := "sha256:1111111111111111111111111111111111111111111111111111111111111111"
private def familyTwo := "sha256:2222222222222222222222222222222222222222222222222222222222222222"

private def original (secondEnclosed : Bool) (secondFamily : String := familyTwo)
    (count : Nat := 2) : List UInt8 :=
  GeoLean.Language.V1.Parser.utf8Bytes (
    r#"{"format":"geolean-w52-heldout-family-risk-request/1","case":"GC008","# ++
    r#""comparison_sha256":"sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa","# ++
    r#""candidate_model_sha256":"sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","# ++
    r#""law_sha256":"sha256:cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc","# ++
    r#""failure_event":"any-registered-candidate-observation-not-enclosed","# ++
    r#""maximum_failure_probability":"1/2","type_i_error":"1/4","fixed_family_count":"# ++ toString count ++
    r#","families":[{"family_sha256":""# ++ familyOne ++ r#"","candidate_enclosed":true},"# ++
    r#"{"family_sha256":""# ++ secondFamily ++ r#"","candidate_enclosed":"# ++
    (if secondEnclosed then "true" else "false") ++ "}]}")

private def result (bytes : List UInt8) : Option Projection :=
  (replay bytes limits).map (fun checked => checked.request.project)

theorem both_families_enclosed :
    result (original true) = some ⟨2, 2, [familyOne, familyTwo], [], 1 / 4, true⟩ := by
  decide +kernel

theorem second_family_not_enclosed :
    result (original false) = some ⟨2, 1, [familyOne], [familyTwo], 3 / 4, false⟩ := by
  decide +kernel

theorem duplicate_family_rejected :
    (replay (original true familyOne) limits).isNone = true := by
  decide +kernel

theorem wrong_roster_size_rejected :
    (replay (original true familyTwo 3) limits).isNone = true := by
  decide +kernel

private def selected : Checked (original true) limits :=
  (replay (original true) limits).get (by decide +kernel)

theorem admitted_null_tail_different_denominator :
    upperTail selected.request.project.fixedFamilyCount selected.request.project.candidateSuccessCount
      1 3 ≤ selected.request.law.typeIError := by
  exact replay_original_conditional_tail_bound selected (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms both_families_enclosed
#print axioms second_family_not_enclosed
#print axioms duplicate_family_rejected
#print axioms wrong_roster_size_rejected
#print axioms admitted_null_tail_different_denominator
end GeoLeanExamples.HeldoutFamilyRisk
