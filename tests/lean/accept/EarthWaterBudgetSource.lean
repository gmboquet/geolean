import GeoLean.Language.V1.WaterBudget

namespace GeoLean.EarthWaterBudgetSourceFixture

open GeoLean.Language.V1.CompilerNative GeoLean.Language.V1.CompilerPipeline
open GeoLean.Language.V1.WaterBudget

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private def source : List UInt8 :=
  (include_str "../../fixtures/language_v1_earth_water_budget/accounting.sci").toUTF8.data.toList

private def sourceDigest := ascii "31a8c50ffccef7d9755135e0ef1b0f5fefb019c969d6c42621683a76b7f0e42e"

private def budget : Budget :=
  ⟨⟨ascii "12", cubicMetre⟩,
   ⟨ascii "5000000", .power .centimetre .unsigned (ascii "3")⟩,
   ⟨ascii "6", cubicMetre⟩⟩

private def limits : Limits := ⟨64, 16, 128, 16, 4, 16⟩

private def expected : Outcome :=
  ⟨.success, none, some (.quantity 11 {length := 3}), 19,
    [.call ⟨307, 341⟩ (ascii "add_inflow"), .returned ⟨307, 341⟩ (ascii "add_inflow"), .binding ⟨291, 342⟩,
     .call ⟨356, 389⟩ (ascii "remove_outflow"), .returned ⟨356, 389⟩ (ascii "remove_outflow"), .binding ⟨343, 390⟩],
    none⟩

theorem original_volume_balance_and_trace :
    ((replay source sourceDigest limits budget).toOption.map (fun checked => fromSource limits checked.prepared)) =
      some expected := by decide +kernel

#print axioms original_volume_balance_and_trace

private def changedSource : List UInt8 :=
  (include_str "../../fixtures/language_v1_earth_water_budget/wrong-inflow-dimension.sci").toUTF8.data.toList

private def changedDigest := ascii "416cd42b6ca4a33bedbed01204755608a2adbc8d992d26d53db1f6577e735be6"

private def areaBudget : Budget :=
  { budget with inflow := { budget.inflow with unit := .power .centimetre .unsigned (ascii "2") } }

private def refusedAtCompilation : Bool :=
  match replay changedSource changedDigest limits areaBudget with
  | .error .compilation => true
  | _ => false

theorem area_inflow_refused_at_typed_lowering :
    (program changedDigest areaBudget).bytes = changedSource ∧ refusedAtCompilation = true := by
  decide +kernel

#print axioms area_inflow_refused_at_typed_lowering

end GeoLean.EarthWaterBudgetSourceFixture
