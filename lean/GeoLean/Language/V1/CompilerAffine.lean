import GeoLean.Language.V1.CompilerNative
import GeoLean.Scientific.Measures

namespace GeoLean.Language.V1.CompilerAffine
open GeoLean.Language.V1.CompilerNative


def dimension (d : CompilerNative.Dimension) : GeoLean.Dimension :=
  ⟨d.length,d.mass,d.time,d.current,d.temperature,d.amount,d.luminous⟩

def origin (bytes : List UInt8) : String := String.mk (bytes.map (fun b => Char.ofNat b.toNat))

def referenceChart (c : PointChart) (o : List UInt8) : GeoLean.Scientific.Measures.Unit :=
  ⟨.point (dimension c.dimension) (origin o), c.scale, c.shift⟩

theorem reading_agrees (c : PointChart) (o : List UInt8) (x : Rat) :
    (GeoLean.Scientific.Measures.toReferenceQ (referenceChart c o) ⟨x⟩).value = c.toReference x := rfl

theorem coordinate_agrees (c : PointChart) (o : List UInt8) (x : Rat) :
    (GeoLean.Scientific.Measures.fromReferenceQ (referenceChart c o) ⟨x⟩).value = c.fromReference x := rfl

theorem translation_agrees (d : CompilerNative.Dimension) (o : List UInt8) (x v : Rat) :
    affineBinary .add (.point x d o) (.quantity v d) = some (.ok (.point
      (GeoLean.Scientific.Measures.translate (d := dimension d) (origin := origin o) ⟨x⟩ ⟨v⟩).value d o)) := by
  simp [affineBinary, GeoLean.Scientific.Measures.translate]

theorem subtraction_agrees (d : CompilerNative.Dimension) (o : List UInt8) (x y : Rat) :
    affineBinary .sub (.point x d o) (.point y d o) = some (.ok (.quantity
      (GeoLean.Scientific.Measures.subtractPoints (d := dimension d) (origin := origin o) ⟨x⟩ ⟨y⟩).value d)) := by
  simp [affineBinary, GeoLean.Scientific.Measures.subtractPoints]

theorem different_origins_rejected (d : CompilerNative.Dimension) (o1 o2 : List UInt8)
    (different : o1 ≠ o2) (x : Rat) :
    affineBinary .sub (.point x d o1) (.point x d o2) = some (.error .unitMismatch) := by
  simp [affineBinary, different]

#print axioms reading_agrees
#print axioms coordinate_agrees
#print axioms translation_agrees
#print axioms subtraction_agrees
#print axioms different_origins_rejected
end GeoLean.Language.V1.CompilerAffine
