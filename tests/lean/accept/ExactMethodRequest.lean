import GeoLean.Wire.Scientific.Methods.RequestedRoot

namespace GeoLean.ExactMethodRequest

open Wire Scientific.Claims Scientific.Methods

private def bytes (source : String) : List UInt8 :=
  source.toList.map (fun c => UInt8.ofNat c.toNat)

private def limits : Limits := {bytes := 4096, depth := 16, nodes := 128}

private def literal (value unit : String) : String :=
  r#"{"tag":"term","value":{"tag":"literal","unit":"# ++ unit ++ r#","value":""# ++ value ++ r#""}}"#

private def predicate (symbol bound : String) (unit := "[0,0,0,0,0,0,0]") : String :=
  r#"{"args":["# ++ literal "165649/31250" "[0,0,0,0,0,0,0]" ++ "," ++ literal bound unit ++
    r#"],"symbol":""# ++ symbol ++ r#"","tag":"predicate"}"#

private def payload (body : String) (context := "[]") : String :=
  r#"{"context":"# ++ context ++ r#","proposition":"# ++ body ++ "}"

private def retained : String := payload (predicate "exp_lower/v1" "200/1")

private def exactQuantity (value : String) : Argument :=
  .term (.object [
    ("tag", .string "literal"),
    ("unit", .array (List.replicate 7 (.integer 0))),
    ("value", .string value)])

private def expected : StatementData :=
  ⟨[], .atom .expLower [exactQuantity "165649/31250", exactQuantity "200/1"]⟩

private def verify (source : String) :=
  checkStatementRequest (bytes source) limits expected

-- Execute the original request and single-field mutations through the parser.
-- The universal source theorem is audited separately.
#guard (verify retained).isSome
#guard (verify (r#" { "proposition": "# ++ predicate "exp_lower/v1" "200/1" ++ r#", "context": [] } "#)).isSome
#guard (verify (payload (predicate "exp_lower/v1" "201/1"))).isNone
#guard (verify (payload (predicate "exp_lower/v1" "200/1" "[1,0,0,0,0,0,0]"))).isNone
#guard (verify (payload (predicate "other/v1" "200/1"))).isNone
#guard (verify (payload (predicate "exp_lower/v1" "200/1") "[true]")).isNone

end GeoLean.ExactMethodRequest
