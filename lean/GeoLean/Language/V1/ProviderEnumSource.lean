import GeoLean.Language.V1.ImportSource

/-! Check the original logic provider's header and first enum. The proof
covers the ordered nullary cases and their source positions. Constructor
typing, the remaining provider body and owner linkage remain separate. -/

namespace GeoLean.Language.V1.ProviderEnumSource

open Parser
open ImportSource (parseSourceImportPrefix)

structure PositionedEnumCase where
  location : Span
  name : String

structure PositionedProviderEnum where
  location : Span
  name : String
  cases : List PositionedEnumCase

private def grammarEnumCase (bytes : List UInt8) (cursor : Cursor)
    (expected : PositionedEnumCase) : Option Cursor := do
  let (opening, afterName) ← consume bytes cursor (.word expected.name)
  let (semicolon, next) ← consume bytes afterName (.symbol ";")
  ensure (expected.location == ⟨opening.location.start, semicolon.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

/-- Consume the checked provider header and its first declaration, leaving the
cursor immediately after the original enum for further checks. -/
def grammarOriginalProviderEnum (limits : Limits) (bytes : List UInt8)
    (expected : PositionedProviderEnum) : Option Cursor := do
  let (provider, start) ← parseSourceImportPrefix limits bytes
  ensure (provider.header.name == "scicert.logic" && provider.header.version == "1.0")
  ensure (provider.declarations.isEmpty && provider.bodyStart == expected.location.start)
  ensure (expected.name == "Relation" && (expected.cases.map (·.name) == ["Equal", "Less"]))
  let (opening, afterEnum) ← consume bytes start (.word "enum")
  let (_, afterName) ← consume bytes afterEnum (.word expected.name)
  let (_, afterBrace) ← consume bytes afterName (.symbol "{")
  let afterCases ← expected.cases.foldlM (grammarEnumCase bytes) afterBrace
  let (closing, next) ← consume bytes afterCases (.symbol "}")
  ensure (expected.location == ⟨opening.location.start, closing.location.finish,
    opening.location.line, opening.location.column⟩)
  pure next

def checkOriginalProviderEnum (limits : Limits) (bytes : List UInt8)
    (expected : PositionedProviderEnum) : Bool :=
  (grammarOriginalProviderEnum limits bytes expected).isSome

end GeoLean.Language.V1.ProviderEnumSource
