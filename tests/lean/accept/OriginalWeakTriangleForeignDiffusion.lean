import OriginalWeakTriangleFixture

namespace GeoLean.OriginalWeakTriangleForeignDiffusion

open GeoLean.FEM.Source.Wire GeoLean.OriginalWeakTriangleFixture

def foreignRequest : List UInt8 :=
  (include_str "../../fixtures/original_weak_fem/foreign-diffusion-request.json").toUTF8.data.toList

def result : Option ReplayRefusal :=
  match replay packet foreignRequest limits 4096 1 with
  | .error reason => some reason
  | .ok _ => none

#guard result == some .differentProblem

end GeoLean.OriginalWeakTriangleForeignDiffusion
