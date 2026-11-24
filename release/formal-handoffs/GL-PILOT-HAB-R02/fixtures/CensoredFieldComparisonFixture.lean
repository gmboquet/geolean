import GeoLean.HAB.R02.CensoredFieldComparison

namespace GeoLean.HAB.R02.CensoredFieldComparisonFixture

open GeoLean.Wire GeoLean.HAB.R02.CensoredFieldComparison

def request : Original := ⟨"sha256:427079dae76de8700b1383d4bd8f1fa55ebaf46b0e41243ceea8198e677e287b", (include_str "request.json").toUTF8.data.toList⟩
def protocol : Original := ⟨"sha256:d896924b5b51ee6d4e58c02990863877826eb324f0f127762835524779a0b176", (include_str "protocol.json").toUTF8.data.toList⟩
def budgetSupport : Original := ⟨"sha256:3d0be5a59aaf570c557ba2c455aa13c3cf32d110587b4738d0251fb915a16344", (include_str "budget-output.json").toUTF8.data.toList⟩
def reference : Original := ⟨"sha256:fdd1134edeacc59b9ab079a09573b453059f78799d6b8f35395b88fbbc39f659", (include_str "reference.json").toUTF8.data.toList⟩
def observation : Original := ⟨"sha256:661883886b6dae58fd70042f2dd9ec510a144a56a14c2c195533256bcb0219d7", (include_str "observation.json").toUTF8.data.toList⟩
def result : Original := ⟨"sha256:73acf9cf21962cedbf9e3842590fc0914da0a6cf0587876fbdcaa85de101cb10", (include_str "result.json").toUTF8.data.toList⟩

def documents : Documents := ⟨request, protocol, budgetSupport, reference, observation, result⟩

def selection (material : Documents) : Selected :=
  ⟨material.pins, "synthetic-coastal-receiver", "synthetic-coastal-sample"⟩

def limits : Limits := {bytes := 32768, depth := 20, nodes := 8192, stringChars := 1024}

inductive Outcome where
  | accepted (assay discrepancy : Rat × Rat) (assayStatus : ThresholdStatus) (decision : Decision)
  | rejected (failure : Failure)
  deriving DecidableEq, Repr

def observe (material : Documents) : Outcome :=
  match check (selection material) material limits with
  | .ok valid =>
    let r := valid.parsed
    .accepted r.assay r.reported.absoluteError r.reported.assayStatus r.reported.decision
  | .error failure => .rejected failure

#guard observe documents = .accepted (1, 2) (0, 1) .unresolved .unresolved
#eval observe documents

end GeoLean.HAB.R02.CensoredFieldComparisonFixture
