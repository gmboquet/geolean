import GeoLean.FEM.AffinePolynomial
import GeoLean.FEM.AnisotropicSource
import GeoLean.FEM.RT0Assembly

/-! Replay one original DuMuX phase-zero facet record. The three observed normal
moments determine the affine Piola image of a reference RT0 field on the
observed triangle. The observation and the finite-volume method remain separate
from the mathematical reconstruction. -/

namespace GeoLean.FEM.NativeRT0FacetSource

open GeoLean.FEM.AnisotropicSource (Vec2)
open GeoLean.FEM.SimplexIntegration

private def ascii (text : String) : List UInt8 :=
  text.toList.map (fun ch => UInt8.ofNat ch.toNat)

private def splitFields (separator : UInt8) (raw : List UInt8) : List (List UInt8) :=
  let (current, previous) := raw.foldl (fun (field, fields) byte =>
    if byte = separator then ([], field.reverse :: fields) else (byte :: field, fields)) ([], [])
  (current.reverse :: previous).reverse

private def decimal (digits : List UInt8) : Option Nat := do
  guard (!digits.isEmpty)
  digits.foldlM (fun acc digit =>
    if 48 ≤ digit.toNat && digit.toNat ≤ 57 then some (acc * 10 + (digit.toNat - 48)) else none) 0

private def hexDigit (byte : UInt8) : Option Nat :=
  if 48 ≤ byte.toNat && byte.toNat ≤ 57 then some (byte.toNat - 48)
  else if 97 ≤ byte.toNat && byte.toNat ≤ 102 then some (10 + (byte.toNat - 97))
  else none

private def unsignedHex (digits : List UInt8) : Option Nat :=
  digits.foldlM (fun value digit => (value * 16 + ·) <$> hexDigit digit) 0

private def parseExponent (text : List UInt8) : Option Int := do
  let sign :: digits := text | none
  guard ((sign = 43 ∨ sign = 45) ∧ digits.length ≤ 4)
  let value ← decimal digits
  pure (if sign = 45 then -(value : Int) else value)

private def hexParts (text : List UInt8) : Option (UInt8 × List UInt8) :=
  match text with
  | 48 :: 120 :: leading :: [] => some (leading, [])
  | 48 :: 120 :: leading :: 46 :: tail =>
    if 1 ≤ tail.length ∧ tail.length ≤ 13 then some (leading, tail) else none
  | _ => none

/-- Parse the finite binary64 text emitted by the native capture. -/
def nativeNumber (text : List UInt8) : Option ℚ := do
  let (negative, magnitude) := match text with
    | 45 :: tail => (true, tail)
    | _ => (false, text)
  let [significand, exponent] := splitFields 112 magnitude | none
  let exponent ← parseExponent exponent
  let (leading, fraction) ← hexParts significand
  guard ((leading = 48 ∨ leading = 49) ∧ -1022 ≤ exponent ∧ exponent ≤ 1023)
  let mantissa ← unsignedHex (leading :: fraction)
  guard (leading = 49 ∨ mantissa = 0 ∨ exponent = -1022)
  let shift := exponent - (4 * fraction.length : Nat)
  let value := (mantissa : ℚ) * (2 : ℚ) ^ shift
  pure (if negative then -value else value)

private def point (x y : List UInt8) : Option Vec2 := do
  pure ⟨← nativeNumber x, ← nativeNumber y⟩

private structure NativeFacet where
  index : Nat
  start : Vec2
  finish : Vec2
  outward : ℚ

private def nativeFacet (i x0 y0 x1 y1 q : List UInt8) : Option NativeFacet := do
  pure ⟨← decimal i, ← point x0 y0, ← point x1 y1, ← nativeNumber q⟩

private def readFacets : List (List UInt8) → Option (List NativeFacet)
  | [i0,a0,b0,c0,d0,q0,i1,a1,b1,c1,d1,q1,i2,a2,b2,c2,d2,q2] => do
    pure [← nativeFacet i0 a0 b0 c0 d0 q0, ← nativeFacet i1 a1 b1 c1 d1 q1,
      ← nativeFacet i2 a2 b2 c2 d2 q2]
  | _ => none

structure FacetMomentCell where
  component : String
  element : Nat
  p0 : Vec2
  p1 : Vec2
  p2 : Vec2
  facet0 : Nat
  facet1 : Nat
  facet2 : Nat
  q0 : ℚ
  q1 : ℚ
  q2 : ℚ
  deriving DecidableEq

private def determinant (p0 p1 p2 : Vec2) : ℚ :=
  (p1.x - p0.x) * (p2.y - p0.y) - (p2.x - p0.x) * (p1.y - p0.y)

private def pointLE (left right : Vec2) : Bool :=
  decide (left.x < right.x ∨ (left.x = right.x ∧ left.y ≤ right.y))

private def sortedVertices (first second third : Vec2) : Vec2 × Vec2 × Vec2 :=
  let (first, second) := if pointLE first second then (first, second) else (second, first)
  let (second, third) := if pointLE second third then (second, third) else (third, second)
  if pointLE first second then (first, second, third) else (second, first, third)

private def findFacet (facets : List NativeFacet) (start finish : Vec2) : Option NativeFacet :=
  match facets.filter (fun f => decide ((f.start = start ∧ f.finish = finish) ∨
      (f.start = finish ∧ f.finish = start))) with
  | [face] => some face
  | _ => none

/-- Decode unmodified row bytes, ordered at the lexicographically first vertex
and positive orientation. Facet indices follow the vertices they oppose. -/
def decode (raw : List UInt8) : Option FacetMomentCell := do
  guard (0 < raw.length ∧ raw.length ≤ 2048)
  let marker :: rawComponent :: element :: phase :: x0 :: y0 :: x1 :: y1 ::
    x2 :: y2 :: faceFields := splitFields 9 raw | none
  guard (marker = ascii "W42_MORTAR_FACE_V1" ∧ phase = [48])
  let component ← if rawComponent = ascii "domain_2" then some "domain_2"
    else if rawComponent = ascii "fault_0" then some "fault_0" else none
  let element ← decimal element
  let (first, second, third) := sortedVertices (← point x0 y0) (← point x1 y1) (← point x2 y2)
  let det := determinant first second third
  guard (det ≠ 0)
  let (second, third) := if 0 < det then (second, third) else (third, second)
  let facets ← readFacets faceFields
  let indices := facets.map NativeFacet.index
  guard (indices.Nodup ∧ indices.all (· < 3))
  let diagonal ← findFacet facets second third
  let left ← findFacet facets first third
  let bottom ← findFacet facets first second
  pure ⟨component, element, first, second, third, diagonal.index, left.index, bottom.index,
    diagonal.outward, left.outward, bottom.outward⟩

def FacetMomentCell.vertices (c : FacetMomentCell) : Fin 3 → Fin 2 → ℚ :=
  ![![c.p0.x, c.p0.y], ![c.p1.x, c.p1.y], ![c.p2.x, c.p2.y]]

def FacetMomentCell.orientedDeterminant (c : FacetMomentCell) : ℚ :=
  determinant c.p0 c.p1 c.p2

theorem FacetMomentCell.determinant_vertices (c : FacetMomentCell) :
    (rationalEdges c.vertices).det = c.orientedDeterminant := by
  simp [rationalEdges, vertices, orientedDeterminant, determinant, Matrix.det_fin_two]

def FacetMomentCell.moments (c : FacetMomentCell) : Fin 3 → ℚ :=
  ![c.q0, c.q1, c.q2]

def FacetMomentCell.referenceConstant (c : FacetMomentCell) : Fin 2 → ℚ :=
  ![-c.q1, -c.q2]

def FacetMomentCell.referenceDrift (c : FacetMomentCell) : ℚ :=
  c.q0 + c.q1 + c.q2

theorem FacetMomentCell.referenceTrace (c : FacetMomentCell) (face : Fin 3) :
    rationalRT0Trace c.referenceConstant c.referenceDrift face = c.moments face := by
  fin_cases face
  · simp [rationalRT0Trace, referenceConstant, referenceDrift, moments, Fin.sum_univ_two]
    ring
  · change -(-c.q1) = c.q1
    exact neg_neg _
  · change -(-c.q2) = c.q2
    exact neg_neg _

theorem FacetMomentCell.facetIntegral (c : FacetMomentCell)
    (nondegenerate : (rationalEdges c.vertices).det ≠ 0) (face : Fin 3) :
    (Cell.ofRationalVertices c.vertices nondegenerate).facetIntegral
      (rt0Flux (fun i => (c.referenceConstant i : ℝ)) (c.referenceDrift : ℝ))
      face (fun _ => 1) = (c.moments face : ℝ) := by
  rw [Cell.rt0_facetIntegral_constant]
  simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul]
  rw [rationalRT0Trace_cast, c.referenceTrace]

def OriginalFacetIntegrals (raw : List UInt8) (c : FacetMomentCell)
    (nondegenerate : (rationalEdges c.vertices).det ≠ 0) : Prop :=
  decode raw = some c ∧ ∀ face : Fin 3,
    (Cell.ofRationalVertices c.vertices nondegenerate).facetIntegral
      (rt0Flux (fun i => (c.referenceConstant i : ℝ)) (c.referenceDrift : ℝ))
      face (fun _ => 1) = (c.moments face : ℝ)

/-- The same record supplies the geometry, ordered moments, and the actual
real facet integrals of the reconstructed field. -/
theorem checked_native_facet_integrals {raw : List UInt8} {c : FacetMomentCell}
    (accepted : decode raw = some c) (nondegenerate : (rationalEdges c.vertices).det ≠ 0) :
    OriginalFacetIntegrals raw c nondegenerate :=
  ⟨accepted, c.facetIntegral nondegenerate⟩

end GeoLean.FEM.NativeRT0FacetSource
