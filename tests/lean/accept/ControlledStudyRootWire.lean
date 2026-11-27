import GeoLean.Proof.ControlledStudyRootWire

namespace GeoLean.ControlledStudyRootWireFixture

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Proof.ControlledStudy (Branch)
open GeoLean.Proof.ControlledStudyRootWire

private def digest (symbol : Char) : String :=
  "sha256:" ++ String.mk (List.replicate 64 symbol)

private def pin (symbol : Char) : Value :=
  .object [("bytes", .integer 17), ("sha256", .string (digest symbol))]

private def ref (symbol : Char) : Value :=
  .object [("kind", .string "certificate"), ("digest", .string (digest symbol)), ("schema_version", .string "0.2")]

private def branchSymbol : Branch → Char
  | .solver => '0' | .dynamics => '1' | .chronology => '2' | .fossil => '3'
  | .forward => '4' | .inverse => '5' | .identification => '6' | .coverage => '7'

private def branchRow (branch : Branch) : Value :=
  .object [
    ("branch", .string branch.name),
    ("goal", .object [("root", ref (branchSymbol branch)), ("profile", .string "registered/v1"),
      ("theorem_name", .string "Candidate.refined_result'")]),
    ("upstream", .array (branch.predecessors.map fun parent =>
      .object [("branch", .string parent.name), ("receipt_sha256", .string (digest (branchSymbol parent)))])),
    ("request", pin 'a'), ("proof_source", pin 'b'), ("proof_object", pin 'c'), ("receipt", pin (branchSymbol branch))]

private def scienceRoles : List String := [
  "forward.source", "forward.publication", "inverse.protocol", "inverse.alignment", "inverse.numerical",
  "inverse.request", "inverse.registration", "inverse.affine", "inverse.baseTrajectory", "inverse.basePublication",
  "inverse.chronology", "inverse.readouts", "inverse.publication", "inverse.observationContext", "inverse.fossils",
  "identification", "statistics.execution", "statistics.procedure", "statistics.publication",
  "statistics.witnessedCampaign", "statistics.wordRequest", "statistics.wordTranscript", "statistics.outcomes",
  "inverse.history.0.trajectory", "inverse.history.0.cell.0",
  "inverse.history.1.trajectory", "inverse.history.1.cell.0", "inverse.history.1.cell.1"]

private def science (role : String) : Value :=
  .object [("role", .string role), ("bytes", .integer 17),
    ("sha256", .string (digest (if role = "inverse.protocol" ∨ role = "statistics.execution" then 'a' else 'c')))]

private def document : Value := .object [
  ("format", .string "scicert-w48-controlled-study-root-request/1"),
  ("scope", .object [("candidate", .string (digest 'b')), ("protocol", .string (digest 'a')),
    ("law", .string (digest 'c')), ("target", .string (digest 'd')),
    ("environment", .string (digest 'e')), ("trust_snapshot", .string (digest 'f'))]),
  ("graph", pin 'a'),
  ("root", .object [("index", .integer 0), ("expected", ref '8')]),
  ("branches", .array (Branch.roster.map branchRow)),
  ("inputs", .array (scienceRoles.map science)),
  ("minimum_coverage", .string "19/20")]

private def change (key : String) (f : Value → Value) : Value → Value
  | .object entries => .object (entries.map fun (name, value) => (name, if key = name then f value else value))
  | value => value

private def changeArray (f : List Value → List Value) : Value → Value
  | .array rows => .array (f rows)
  | value => value

private def run (doc : Value) : Option Envelope :=
  decodeBytes decodeEnvelope ((GeoLean.Wire.Canonical.canonicalEncode doc).toOption.getD []) requestLimits

#eval show IO Unit from do
  let some decoded := run document | throw (IO.userError "original request refused")
  unless decoded.graph.bytes == 17 && decoded.projection.scope.trustSnapshot == digest 'f' &&
      decoded.projection.branches.map (·.branch.name) == Branch.roster.map Branch.name &&
      decoded.projection.inputs.map (·.role) == scienceRoles &&
      decoded.projection.minimumCoverage == (19/20 : ℚ) do
    throw (IO.userError "decoded root projection changed")
  let cases := [
    ("reordered branches", change "branches" (changeArray List.reverse) document),
    ("foreign predecessor", change "branches" (changeArray (fun rows =>
      rows.take 1 ++ (rows.drop 1).map (change "upstream" (fun _ => .array [])))) document),
    ("foreign protocol", change "scope" (change "protocol" (fun _ => .string (digest 'b'))) document),
    ("foreign reference version", change "root" (change "expected" (change "schema_version" (fun _ => .string "0.3"))) document),
    ("reordered original roles", change "inputs" (changeArray List.reverse) document),
    ("omitted ordered cell", change "inputs" (changeArray (fun rows => rows.take (rows.length - 1) ++
      [science "inverse.history.1.cell.2"])) document),
    ("zero original length", change "graph" (change "bytes" (fun _ => .integer 0)) document),
    ("out-of-range rational coverage", change "minimum_coverage" (fun _ => .string "21/20") document),
    ("unreduced rational coverage", change "minimum_coverage" (fun _ => .string "38/40") document)]
  for (label, variant) in cases do
    if (run variant).isSome then
      throw (IO.userError s!"accepted {label}")
  IO.println "W48 original request projection and nine refusals passed"

end GeoLean.ControlledStudyRootWireFixture
