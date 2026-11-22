import GeoLean.Statistics.DependentRiskSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.DependentRiskFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics DependentRiskSource
open GeoLean.Wire
open MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private def requestText := include_str "../../fixtures/dependent_risk/request.json"
private def reportText := include_str "../../fixtures/dependent_risk/report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

deriving instance DecidableEq for Packet

private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def leftOriginal : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩
private def rightOriginal : SourceIndex :=
  ⟨"sha256:dd5bf19ac6413d994e9683cfe11e4f323439de9cb93c98c113e4ca1816300e7b", 37⟩
private def leftWarrant : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩
private def rightWarrant : SourceIndex :=
  ⟨"sha256:528e313c9a0730c67f23685d3c7297d90bea4dbd32559b8deaef5ed063c8bb7f", 72⟩
private def leftRow : Marginal := ⟨leftOriginal, leftWarrant, 1 / 20⟩
private def rightRow : Marginal := ⟨rightOriginal, rightWarrant, 1 / 10⟩
private def declaration : Declaration := ⟨lawOriginal, [leftOriginal, rightOriginal, leftOriginal],
  [leftRow, rightRow], 3 / 20⟩
private def packet : Packet := ⟨declaration, ⟨3 / 20, 17 / 20⟩⟩

private theorem distinct : rightOriginal ≠ leftOriginal := by decide
private theorem selected_loaded :
    Fields.decodeBytes decodeRequest (raw requestText) limits = some declaration := by decide +kernel
private theorem original_loaded :
    Fields.decodeBytes decodePacket (raw reportText) limits = some packet := by decide +kernel

private def checked : OriginalCertificate (raw requestText) (raw reportText) limits :=
  ⟨declaration, packet, selected_loaded, original_loaded, ⟨rfl, by decide +kernel, by decide +kernel⟩⟩

#guard ((replay (raw requestText) (raw reportText) limits).toOption.map (fun proof =>
  (proof.selected.uses.length, proof.selected.marginals.length, proof.packet.report.failureUpper,
    proof.packet.report.successLower))) == some (3, 2, 3 / 20, 17 / 20)

private def leftTail : Set I := {u | (u : ℝ) ≤ 1 / 20}
private def rightTail : Set I := {u | (u : ℝ) ≤ 9 / 10}ᶜ

private theorem left_measured : MeasurableSet leftTail :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem right_measured : MeasurableSet rightTail :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem left_mass : UniformUnit.law.real leftTail = 1 / 20 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem right_mass : UniformUnit.law.real rightTail = 1 / 10 := by
  let lower : Set I := {u | (u : ℝ) ≤ 9 / 10}
  have measured : MeasurableSet lower := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real lower = 9 / 10 :=
    UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) measured
  rw [measureReal_univ_eq_one, mass] at partition
  change UniformUnit.law.real lowerᶜ = _
  linarith

private def resolve (source : SourceIndex) : Set I :=
  if source = leftOriginal then leftTail else if source = rightOriginal then rightTail else ∅

private noncomputable def interpretation : Interpretation (Ω := I) declaration where
  lawOriginal := lawOriginal
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro reference _
    unfold resolve
    split_ifs
    · exact left_measured
    · exact right_measured
    · exact MeasurableSet.empty
  marginals := by
    intro row involved
    change row ∈ [leftRow, rightRow] at involved
    simp only [List.mem_cons, List.not_mem_nil, or_false] at involved
    rcases involved with rfl | rfl
    · refine ⟨?_⟩
      norm_num [leftRow, resolve, left_mass]
    · refine ⟨?_⟩
      norm_num [rightRow, resolve, distinct, right_mass]

theorem original_bound_applies_to_the_continuous_law :
    (17 / 20 : ℝ) ≤ UniformUnit.law.real (eventUnion resolve declaration.uses)ᶜ := by
  have coverage := (checked.coverage interpretation).2.2
  norm_num [interpretation, checked, packet] at coverage ⊢
  exact coverage

theorem actual_success_is_below_the_product_of_marginals :
    UniformUnit.law.real (eventUnion resolve declaration.uses)ᶜ = (17 / 20 : ℝ) ∧
      UniformUnit.law.real (eventUnion resolve declaration.uses)ᶜ < (1 - 1 / 20) * (1 - 1 / 10) := by
  have exactEvents : eventUnion resolve declaration.uses = leftTail ∪ rightTail := by
    ext point
    simp [declaration, eventUnion, resolve, distinct]
    tauto
  have separate : Disjoint leftTail rightTail := by
    rw [Set.disjoint_left]
    intro u first second
    change (u : ℝ) ≤ 1 / 20 at first
    change ¬ (u : ℝ) ≤ 9 / 10 at second
    exact second (first.trans (by norm_num))
  have unionMass := measureReal_union (μ := UniformUnit.law) separate right_measured
  rw [left_mass, right_mass] at unionMass
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) (left_measured.union right_measured)
  rw [measureReal_univ_eq_one, unionMass] at partition
  rw [exactEvents]
  constructor <;> linarith

#print axioms original_bound_applies_to_the_continuous_law
#print axioms actual_success_is_below_the_product_of_marginals

end GeoLean.DependentRiskFixture
