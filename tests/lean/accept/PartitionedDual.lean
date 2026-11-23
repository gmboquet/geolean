import GeoLean.UQ.PartitionedDualSource

namespace GeoLean.PartitionedDualFixture

open GeoLean.UQ.PartitionedDualSource
open GeoLean.UQ.PartitionedDualWitness (Attained)
open GeoLean.UQ.PartitionedDualIntegrable (AllMomentLawsUpper)
open GeoLean.Wire (Limits)

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def attainedOriginals : Originals :=
  ⟨(raw (include_str "../../fixtures/partitioned_dual/attained/request.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/model.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/law.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/witness.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/report.json"))⟩

private def attainedPins : Pins :=
  ⟨⟨"sha256:94530665aaa9bdf619fae07e52e8c8cf1e815a704097e52c86b601655db0c59e", 97⟩,
    ⟨"sha256:bd9fb121ec35d50009e90012342c97e4e533e8df19ed14f4bc045a79ed919305", 551⟩,
    ⟨"sha256:102058e8421153af6f85a0f866032bf62366a1f3e429b95720699f75adb0b79d", 602⟩,
    ⟨"sha256:505e69e71c5bd9bebd076d1d1c9d89783085c275af1a3ffbcabda2b9c0ef9114", 315⟩,
    ⟨"sha256:271f60d13e0edd9a4ea70d9752d71a7218f214f38c1369b9a330828019113fc8", 807⟩,
    ⟨"sha256:2f8ffeaf43cedfd901cfbe544b3a1c73ca71c5984b1da68e233aeea80d122241", 742⟩⟩

private def feasibleOriginals : Originals :=
  ⟨(raw (include_str "../../fixtures/partitioned_dual/feasible/request.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/model.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/law.json")),
    (raw (include_str "../../fixtures/partitioned_dual/feasible/witness.json")),
    (raw (include_str "../../fixtures/partitioned_dual/feasible/report.json"))⟩

private def feasiblePins : Pins :=
  ⟨⟨"sha256:94530665aaa9bdf619fae07e52e8c8cf1e815a704097e52c86b601655db0c59e", 97⟩,
    ⟨"sha256:a3fca091c208f0e04f96df0a09825b92ad3dd8c41025e3cbf520ff4a3ff0f17e", 551⟩,
    ⟨"sha256:102058e8421153af6f85a0f866032bf62366a1f3e429b95720699f75adb0b79d", 602⟩,
    ⟨"sha256:505e69e71c5bd9bebd076d1d1c9d89783085c275af1a3ffbcabda2b9c0ef9114", 315⟩,
    ⟨"sha256:34bc6c4434ab3541984f12190ba3e9a123ba96da07285c0b04425f02888c8ae5", 551⟩,
    ⟨"sha256:d54cfbb27602de9bef816f15504faf9b98c1d66928b0bb1f74f190a5c96dafbe", 742⟩⟩

private def attainedResult : Projection := ⟨1 / 2, 1 / 2, 0, 11 / 20⟩
private def feasibleResult : Projection := ⟨1 / 2, 0, 1 / 2, 11 / 20⟩

private def accepts (originals : Originals) (pins : Pins) (expected : Projection) : Bool :=
  match replay originals pins limits 256 with
  | .ok checked => decide (checked.docs.report.val.result = expected ∧
      checked.docs.model.val.partition.cells.length = 2 ∧ checked.docs.law.val.target = 1 / 2 ∧
      checked.docs.request.val.maximumGap = expected.gap)
  | .error _ => false

#guard accepts attainedOriginals attainedPins attainedResult
#guard accepts feasibleOriginals feasiblePins feasibleResult

theorem attained_global_optimum (checked : Certificate attainedOriginals attainedPins limits 256)
    (projection : checked.docs.report.val.result = attainedResult) :
    Attained checked.docs.profile (1 / 2) ∧ AllMomentLawsUpper checked.docs.profile ((1 / 2 : ℚ) : ℝ) := by
  have zero : checked.docs.report.val.result.gap = 0 := by rw [projection]; rfl
  have result := checked.requested_optimum zero
  rw [projection] at result
  exact result

theorem bounded_feasible_gap (checked : Certificate feasibleOriginals feasiblePins limits 256)
    (projection : checked.docs.report.val.result = feasibleResult)
    (budget : checked.docs.request.val.maximumGap = 1 / 2) :
    AllMomentLawsUpper checked.docs.profile ((11 / 20 : ℚ) : ℝ) ∧
      Attained checked.docs.profile 0 ∧ (checked.docs.report.val.result.gap : ℚ) ≤ 1 / 2 := by
  have result := checked.requested_global_bound
  rw [budget] at result
  rw [projection] at result ⊢
  exact ⟨result.2.1, result.2.2.2.1, result.2.2.2.2⟩

#print axioms attained_global_optimum
#print axioms bounded_feasible_gap

end GeoLean.PartitionedDualFixture
