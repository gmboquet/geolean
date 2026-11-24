import GeoLean.Language.V1.ParserSoundness

namespace GeoLean.OriginalParserResultFixture

open GeoLean.Language.V1.Parser

private def original : List UInt8 :=
  utf8Bytes ("language \"1.0\";\r\n" ++
    "module parser.fixture version \"1\";\r\n" ++
    "# Δ comment\r\n" ++
    "let value = (2 + 3);\r\n")

private def limits : Limits := {
  maxSourceBytes := 89
  maxTokens := 19
  maxDepth := 8
  maxNumericDigits := 1
  maxDecimalExponent := 1
  maxStringBytes := 5
  maxDeclarations := 1
}

-- Offsets are zero-based UTF-8 byte intervals. CRLF occupies two bytes
-- and advances one line. The two bytes of Δ precede the declaration.
private def left : Expr := .number ⟨80, 81, 4, 14⟩ "2"
private def right : Expr := .number ⟨84, 85, 4, 18⟩ "3"
private def inner : Expr := .binary ⟨80, 85, 4, 14⟩ "+" left right
private def groupSpan : Span := ⟨79, 86, 4, 13⟩

private def binding (value : Expr) : Declaration :=
  .letBinding ⟨⟨67, 87, 4, 1⟩, "value", none, value⟩

private def expectedNative : GeoLean.Language.V1.Parser.Module :=
  ⟨"1.0", ⟨9, 14, 1, 10⟩, "parser.fixture", ⟨24, 38, 2, 8⟩,
    "1", ⟨47, 50, 2, 31⟩, [binding (.group groupSpan inner)]⟩

private def expectedHost : HostModule :=
  ⟨"1.0", "parser.fixture", "1", [binding (.binary groupSpan "+" left right)]⟩

theorem exact_module_returned :
    parseHostBytes limits original expectedHost = some expectedNative := by
  decide +kernel

theorem exact_original_admitted :
    hostView expectedNative = expectedHost ∧
      ∃ tokens, Document limits original tokens expectedNative ∧
        SpansCorrect original expectedNative ∧ ResourceCorrect limits original tokens expectedNative :=
  parseHostBytes_result_sound exact_module_returned

private def wrongHostColumn : HostModule :=
  { expectedHost with declarations := expectedHost.declarations.map fun
      | .letBinding declaration =>
          .letBinding { declaration with location := { declaration.location with column := 2 } }
      | declaration => declaration }

theorem wrong_host_declaration_column_refused :
    parseBytes limits original = some expectedNative ∧
      parseHostBytes limits original wrongHostColumn = none := by
  decide +kernel

#print axioms exact_module_returned
#print axioms exact_original_admitted
#print axioms wrong_host_declaration_column_refused

end GeoLean.OriginalParserResultFixture
