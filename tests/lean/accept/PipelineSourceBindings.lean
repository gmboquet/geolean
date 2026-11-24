import GeoLean.Language.V1.CompilerPipeline

namespace GeoLean.PipelineSourceBindingsFixture

open GeoLean.Language.V1.CompilerNative GeoLean.Language.V1.CompilerLinked
open GeoLean.Language.V1.CompilerCalls GeoLean.Language.V1.CompilerPipeline

private def original :=
  ascii (include_str "../../fixtures/language_v1_pipeline/sequential-echo.sci")

private def echo : Fn := {
  name := ascii "echo"
  generic := none
  params := [⟨ascii "x", .concrete .integer⟩]
  result := .concrete .integer
  locals := []
  ret := .name (ascii "x")
}

private def pipeline : PipelineFile := {
  id := ⟨ascii "pipeline.fixture", ascii "1",
    ascii "ca1a622e3f22144be15a10614bf7eecb9a486ff98dfd182ebceabcdb60f1914d"⟩
  edges := []
  functions := [echo]
  bindings := [
    ⟨ascii "first", ⟨ascii "echo", [⟨none, .number (ascii "2")⟩]⟩⟩,
    ⟨ascii "result", ⟨ascii "echo", [⟨none, .name (ascii "first")⟩]⟩⟩
  ]
}

/-- Offsets count bytes in the original file, with an exclusive stop. -/
private def expectedCalls : List (List UInt8 × IRCall) := [
  (ascii "first", ⟨⟨98, 118⟩, ⟨110, 117⟩, ⟨110, 114⟩, ascii "echo", [(ascii "x", .integer)], .integer,
    [⟨none, ⟨115, 116⟩, .number ⟨115, 116⟩ (some .integer) (ascii "2")⟩]⟩),
  (ascii "result", ⟨⟨119, 144⟩, ⟨132, 143⟩, ⟨132, 136⟩, ascii "echo", [(ascii "x", .integer)], .integer,
    [⟨none, ⟨137, 142⟩, .name ⟨137, 142⟩ (some .integer) (ascii "first")⟩]⟩)
]

theorem original_encoding_matches : pipeline.bytes = original := by
  decide +kernel

theorem exact_typed_calls :
    (prepare [pipeline]).map (fun prepared =>
      prepared.stages.map (fun stage => (stage.source.name, stage.invocation))) = some expectedCalls := by
  decide +kernel

private theorem canPrepare : (prepare [pipeline]).isSome = true := by decide +kernel

private def prepared : Prepared := (prepare [pipeline]).get canPrepare

theorem exported_bindings_match_admitted_stages :
    ∃ prepared, prepare [pipeline] = some prepared ∧
      prepared.stages.map Stage.source = pipeline.bindings ∧
      prepared.stages.map (fun stage => stage.invocation.bindingSpan) =
        ((pipeline.exports pipeline.id).drop 1).map Export.extent ∧
      ((pipeline.exports pipeline.id).drop 1).map Export.extent = [⟨98, 118⟩, ⟨119, 144⟩] := by
  let defs := definitions pipeline.id true pipeline.prefix.length pipeline.functions
  have lowered : stagesAt pipeline defs prepared.functions [] 98 pipeline.bindings =
      some prepared.stages := by decide +kernel
  obtain ⟨sourceOrder, spans⟩ :=
    stagesAt_preserves_source_bindings pipeline defs prepared.functions [] 98 pipeline.bindings lowered
  have exports : (bindingExports pipeline.id 98 pipeline.bindings).map Export.extent =
      ((pipeline.exports pipeline.id).drop 1).map Export.extent := by decide +kernel
  exact ⟨prepared, Option.eq_some_of_isSome canPrepare, sourceOrder, spans.trans exports, by decide +kernel⟩

private def alteredCalls : List (List UInt8 × IRCall) :=
  match expectedCalls with
  | [] => []
  | (name, call) :: rest =>
      (name, { call with bindingSpan := { call.bindingSpan with start := 99 } }) :: rest

theorem changed_first_binding_start_disagrees :
    (prepare [pipeline]).map (fun prepared =>
      prepared.stages.map (fun stage => (stage.source.name, stage.invocation))) ≠ some alteredCalls := by
  rw [exact_typed_calls]
  decide +kernel

#print axioms original_encoding_matches
#print axioms exact_typed_calls
#print axioms exported_bindings_match_admitted_stages
#print axioms changed_first_binding_start_disagrees

end GeoLean.PipelineSourceBindingsFixture
