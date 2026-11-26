import GeoLean.Language.V1.ImportSource

namespace GeoLean.W39OriginalImportsFixture

open GeoLean.Language.V1.Parser
open GeoLean.Language.V1.ImportSource

set_option maxRecDepth 20000
set_option maxHeartbeats 24000000

private def original : List UInt8 :=
  (include_str "../../fixtures/language_v1_original_imports/relativity.sci").toUTF8.data.toList

-- The first and second original lines, including LF, occupy 16 and 41 bytes.
private def reordered : List UInt8 := (original.drop 16).take 41 ++ original.take 16 ++ original.drop 57
private def omitted : List UInt8 := original.take 16 ++ original.drop 57

private def declaredImport : LocatedImport :=
  ⟨"scicert.logic", ⟨65, 78, 4, 8⟩, "1.0", ⟨87, 92, 4, 30⟩,
    some ("logic", ⟨96, 101, 4, 39⟩), ⟨58, 102, 4, 1⟩⟩

private def expected : SourceImports :=
  ⟨⟨"1.0", ⟨9, 14, 1, 10⟩, "dogfood.relativity", ⟨23, 41, 2, 8⟩,
    "1.0", ⟨50, 55, 2, 35⟩, []⟩, [declaredImport], 175⟩

theorem original_located_import : parseSourceImports defaultLimits original = some expected := by
  decide +kernel

theorem reordered_headers_refused : parseSourceImports defaultLimits reordered = none := by
  decide +kernel

theorem omitted_module_header_refused : parseSourceImports defaultLimits omitted = none := by
  decide +kernel

theorem required_original_is_missing (owner : Nat) :
    checkOriginalImports defaultLimits original [] owner =
      .error (.missingOriginal "scicert.logic" "1.0" ⟨58, 102, 4, 1⟩) := by
  simp [checkOriginalImports, original_located_import, expected, declaredImport] <;> rfl

/-- Changing the declared version or import namespace fails before any source
digest can be used as a graph input. -/
theorem changed_edge_fields_refused (digest : String) (target : Nat) :
    matchesEdge declaredImport ⟨"logic", "scicert.logic", "1.1", digest, target⟩ = false ∧
    matchesEdge declaredImport ⟨"other", "scicert.logic", "1.0", digest, target⟩ = false := by
  constructor <;> rfl

#print axioms original_located_import
#print axioms reordered_headers_refused
#print axioms omitted_module_header_refused
#print axioms required_original_is_missing
#print axioms changed_edge_fields_refused

end GeoLean.W39OriginalImportsFixture
