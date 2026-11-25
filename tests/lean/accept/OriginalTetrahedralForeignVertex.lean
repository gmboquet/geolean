import OriginalTetrahedralRosterFixture

namespace GeoLean.OriginalTetrahedralForeignVertex

open GeoLean.FEM.Source.Wire GeoLean.OriginalTetrahedralRosterFixture

def foreignClaim : List UInt8 :=
  (include_str "../../fixtures/fem_simplex/two-tetrahedra-foreign-vertex-claim.json").toUTF8.data.toList

def result : Option ReplayRefusal :=
  match replay packet foreignClaim limits 4096 2 with
  | .error reason => some reason
  | .ok _ => none

#guard result == some .differentProblem

end GeoLean.OriginalTetrahedralForeignVertex
