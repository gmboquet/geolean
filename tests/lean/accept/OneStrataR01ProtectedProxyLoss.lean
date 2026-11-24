import GeoLean.OneStrata.R01.ProtectedProxyLossSource

namespace GeoLean.OneStrata.R01.ProtectedProxyFixture

open GeoLean.Wire GeoLean.OneStrata.R01.ProtectedProxyLossSource

def request : Original := ⟨"sha256:8ac501e6b37d22172a12e458876ce5797cb1f8bcaab218930457e8bd8249841e", (include_str "../../../release/formal-handoffs/GL-PILOT-ONESTRATA-R01/fixtures/request.json").toUTF8.data.toList⟩
def result : Original := ⟨"sha256:ebc05d80848a8002b96863fcb12d8cba3eda0daad7b80a55af3470d833b92113", (include_str "../../../release/formal-handoffs/GL-PILOT-ONESTRATA-R01/fixtures/likelihood-result.json").toUTF8.data.toList⟩
def endpoint : Original := ⟨"sha256:2eb1f535ea6cdfbf7fec60bceaa4382d93c427ee39911fca28d545d0ce5cda33", (include_str "../../../release/formal-handoffs/GL-PILOT-ONESTRATA-R01/fixtures/endpoint.json").toUTF8.data.toList⟩
def retainedCount : Original := ⟨"sha256:5729ab7de7fc8e22bd2de9d1c6b03017f44a64a8b4c8d52539009c8a65af333e", (include_str "../../../release/formal-handoffs/GL-PILOT-ONESTRATA-R01/fixtures/retained-count.json").toUTF8.data.toList⟩
def missingCount : Original := ⟨"sha256:d68dd258eb293ddb05e27c5ac48b1261e5fe8965bf998f9a3be5e62fb96b3802", (include_str "../../../release/formal-handoffs/GL-PILOT-ONESTRATA-R01/fixtures/missing-count.json").toUTF8.data.toList⟩

def selected : Selected := ⟨request.measuredDigest, result.measuredDigest, endpoint.measuredDigest,
  [("retained-count", retainedCount.measuredDigest), ("missing-count", missingCount.measuredDigest)]⟩

def originals : Originals := ⟨request, result, endpoint, [retainedCount, missingCount]⟩

def limits : Limits := { bytes := 16384, depth := 20, nodes := 2048, stringChars := 1024 }

inductive Outcome where
  | rejected (failure : Failure)
  | accepted (projection : LossProjection)
  deriving DecidableEq, Repr

def resultOf (selection : Selected) (assets : Originals) : Outcome :=
  match check selection assets limits with
  | .error failure => .rejected failure
  | .ok checked => .accepted checked.reported

def expected : Outcome :=
  .accepted ⟨(1/4, 1), (1/2, 1), some (-1/4, 5/8), ["core-missing", "core-observed"], ["core-missing"]⟩

#guard resultOf selected originals = expected
#eval resultOf selected originals

end GeoLean.OneStrata.R01.ProtectedProxyFixture
