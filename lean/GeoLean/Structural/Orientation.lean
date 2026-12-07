import GeoLean.Wire.Fields
import GeoLean.Wire.CanonicalEncoding

/-! Whole-degree bearing and North American right-hand strike conventions.
Angles are clockwise from the selected north. Horizontal planes have no
preferred strike. Vertical planes retain an axial strike and no dip side. -/

namespace GeoLean.Structural.Orientation
open GeoLean.Wire GeoLean.Wire.Fields

def northAmericanStrike (dipDirection : Nat) : Nat := (dipDirection + 270) % 360

theorem northAmericanStrike_perpendicular (dipDirection : Nat) :
    (northAmericanStrike dipDirection + 90) % 360 = dipDirection % 360 := by
  unfold northAmericanStrike
  omega

private def quant (n : Nat) : Value := .integer n

private def quadrant (a : Nat) : String × Nat × String :=
  if a ≤ 90 then ("N", a, "E")
  else if a ≤ 180 then ("S", 180 - a, "E")
  else if a ≤ 270 then ("S", a - 180, "W")
  else ("N", 360 - a, "W")

private def azimuth (ns ew : String) (angle : Nat) : Option Nat :=
  match ns, ew with
  | "N", "E" => some angle
  | "S", "E" => some (180 - angle)
  | "S", "W" => some (180 + angle)
  | "N", "W" => some ((360 - angle) % 360)
  | _, _ => none

def compassSide (a : Nat) : String :=
  if a = 0 then "N" else if a < 90 then "NE" else if a = 90 then "E"
  else if a < 180 then "SE" else if a = 180 then "S" else if a < 270 then "SW"
  else if a = 270 then "W" else "NW"

private def pointsTo (side : String) (a : Nat) : Bool :=
  match side with
  | "N" => decide (a < 90 ∨ 270 < a)
  | "S" => decide (90 < a ∧ a < 270)
  | "E" => decide (0 < a ∧ a < 180)
  | "W" => decide (180 < a)
  | _ => side == compassSide a

private def bearing (a : Nat) : Value :=
  let (ns, angle, ew) := quadrant a
  .object [("kind", .string "bearing"), ("azimuth_deg", quant a), ("quadrant_ns", .string ns),
    ("quadrant_angle_deg", quant angle), ("quadrant_ew", .string ew)]

private def plane (dipDirection dip : Nat) : Value :=
  let strike := northAmericanStrike dipDirection
  let (kind, az, direction, side) :=
    if dip = 0 then ("horizontal", Value.null, Value.null, Value.null)
    else if dip = 90 then ("vertical", quant (strike % 180), Value.null, Value.null)
    else ("inclined", quant strike, quant dipDirection, Value.string (compassSide dipDirection))
  .object [("kind", .string kind), ("azimuth_deg", az), ("dip_deg", quant dip),
           ("dip_direction_deg", direction), ("dip_side", side)]

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def fields (keys : List String) (value : Value) : Option (List (String × Value)) := do
  let data ← object? (["format", "kind"] ++ keys) value
  field? data "format" >>= literal? "scicert-structural-orientation/1"
  return data

def normalize (value : Value) : Option Value := do
  let .object members := value | none
  let kind ← field? members "kind" >>= text?
  match kind with
  | "azimuth" =>
    let row ← fields ["azimuth_deg"] value
    let a ← field? row "azimuth_deg" >>= natural? 360
    return bearing (a % 360)
  | "quadrant" =>
    let row ← fields ["quadrant_ns", "quadrant_angle_deg", "quadrant_ew"] value
    let ns ← field? row "quadrant_ns" >>= text?
    let ew ← field? row "quadrant_ew" >>= text?
    let angle ← field? row "quadrant_angle_deg" >>= natural? 90
    return bearing (← azimuth ns ew angle)
  | "dip-direction" =>
    let row ← fields ["dip_direction_deg", "dip_deg"] value
    let az ← field? row "dip_direction_deg" >>= natural? 360
    let dip ← field? row "dip_deg" >>= natural? 90
    return plane (az % 360) dip
  | "strike-with-side" =>
    let row ← fields ["strike_deg", "dip_deg", "dip_side"] value
    let strike ← field? row "strike_deg" >>= natural? 360
    let dip ← field? row "dip_deg" >>= natural? 90
    let side ← field? row "dip_side"
    let right := (strike + 90) % 360
    if dip = 0 || dip = 90 then
      let .null := side | none
      return plane right dip
    else
      let side ← text? side
      let left := (strike + 270) % 360
      let rightMatches := pointsTo side right
      let leftMatches := pointsTo side left
      guard (rightMatches ≠ leftMatches)
      return plane (if rightMatches then right else left) dip
  | _ => none

/-- Compare the expected and reported orientations after decoding both originals. -/
def checkOriginal (request report : List UInt8) (limits : Limits) (inputDigest : String) : Option Unit := do
  let result ← decodeBytes normalize request limits
  let actual ← decodeBytes some report limits
  let expected := Value.object [("format", .string "scicert-structural-orientation-result/1"),
    ("input_sha256", .string inputDigest), ("orientation", result)]
  let expectedBytes ← (GeoLean.Wire.Canonical.canonicalEncode expected limits).toOption
  let actualBytes ← (GeoLean.Wire.Canonical.canonicalEncode actual limits).toOption
  guard (actualBytes = expectedBytes)

#print axioms northAmericanStrike_perpendicular
end GeoLean.Structural.Orientation
