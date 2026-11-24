import GeoLean.Wildfire.R02.SharedOriginPerimeterMAE

namespace GeoLean.Wildfire.R02.SharedOriginPerimeterFixture

open GeoLean.Wire GeoLean.Wildfire.R02.SharedOriginPerimeterMAE

def request : Original := ⟨"sha256:de5bb4d26218b7b2a8449818dab51cd368e16e679f7a71492093f9de3820fc3a", (include_str "request.json").toUTF8.data.toList⟩
def result : Original := ⟨"sha256:7aa43301d476664d289f893b10ae9a5125a0aec7651a2414378372699c1bfbfb", (include_str "result.json").toUTF8.data.toList⟩
def documents : Documents := ⟨request, result⟩

def selection (material : Documents) : Selected := ⟨material.request.measuredDigest, material.result.measuredDigest⟩
def limits : Limits := {bytes := 32768, depth := 20, nodes := 8192, stringChars := 1024}

inductive Outcome where
  | accepted (nominal : Rat) (bound : Band) (decision : Decision)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (material : Documents) : Outcome :=
  match check (selection material) material limits with
  | .ok accepted => .accepted accepted.parsed.nominal accepted.parsed.reported accepted.parsed.decision
  | .error failure => .rejected failure

#guard observe documents = .accepted 4 (3, 6) .rejected
#eval observe documents

end GeoLean.Wildfire.R02.SharedOriginPerimeterFixture
