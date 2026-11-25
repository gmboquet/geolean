import GeoLean.Wire.Fields
import GeoLean.Wire.GrammarCompleteness

/-! Check the version-one publication and receipt role contract in the original
coupled proof request. This checks the declaration before installed intake. -/
namespace GeoLean.Dynamics.RegisteredFEMRoles

open GeoLean.Wire GeoLean.Wire.Fields

private abbrev Fields := List (String × Value)

private def expect (fields : Fields) (expected : List (String × String)) : Option Unit := do
  let _ ← expected.mapM fun (key, text) => do
    literal? text (← field? fields key)
  pure ()

private def exactStrings (value : Value) (expected : List (String × String)) : Option Unit := do
  let fields ← object? (expected.map Prod.fst) value
  expect fields expected

private def publication (fields : Fields) (role path producer format : String) : Option Unit := do
  exactStrings (← field? fields role) [("path", path), ("source", producer), ("format", format)]

private def checkPublications (value : Value) : Option Unit := do
  let fields ← object? ["execution_protocol", "affine_source", "registration", "numerical",
    "history", "readouts"] value
  publication fields "execution_protocol" "protocol.json" "W52-E2E01-HANDOFF"
    "scicert-e2e-geoscience-protocol/0.1"
  publication fields "affine_source" "inputs/affine-source.json" "registered affine-source row"
    "scicert-e2e-affine-source/0.1"
  publication fields "registration" "inputs/upstream-fem-forcing.json"
    "registered upstream-fem-forcing row" "scicert-e2e-upstream-fem-forcing/2"
  publication fields "numerical" "numerical_result.json" "PP03 E2E-SOLVER-FEM-PUBLISH-INPUTS"
    "scicert-e2e-two-cell-numerics-result/0.1"
  publication fields "history" "forced_multirate_history.json" "PP04 coupled dynamics producer"
    "scicert-forced-multirate-history/0.1"
  publication fields "readouts" "forced_multirate_result.json" "PP04 coupled dynamics producer"
    "exact output table, forcing and trajectory error report"

private def receipt (fields : Fields) (role source format : String) (binds : List String) :
    Option Unit := do
  let entry ← (field? fields role).bind (object? ["format", "source", "binds"])
  expect entry [("format", format), ("source", source)]
  let .array declared ← field? entry "binds" | none
  guard (declared.length = binds.length)
  let _ ← (declared.zip binds).mapM fun (wire, expected) => literal? expected wire
  pure ()

private def checkReceipts (value : Value) : Option Unit := do
  let fields ← object? ["upstream_fem_native", "forced_history_native", "native_composition",
    "independent_formal_intake"] value
  receipt fields "upstream_fem_native" "PP03 E2E-SOLVER-FEM-RUN"
    "scicert-e2e-native-two-cell-fem-report/1" ["numerical", "registration"]
  receipt fields "forced_history_native" "PP04 E2E-COUPLED-DYNAMICS-RUN"
    "scicert-e2e-native-forced-history/1" ["history"]
  receipt fields "native_composition" "PP04 E2E-COUPLED-DYNAMICS-RUN"
    "scicert-e2e-native-fem-forcing-transfer/2" ["registration", "affine_source", "numerical", "history"]
  exactStrings (← field? fields "independent_formal_intake")
    [("source", "GEOLEAN-IN-E2E-COUPLED-DYNAMICS"),
     ("binding", "Exact request, actual published original roles and same candidate")]

private def checkUpstream (value : Value) : Option Unit := do
  let .array [fem, exchange] := value | none
  exactStrings fem [("handoff", "GL-E2E-SOLVER-FEM-HANDOFF"), ("scicert_task", "E2E-SOLVER-FEM-RUN"),
    ("scope", "Same original numerical report and continuum QoI enclosure")]
  exactStrings exchange [("handoff", "GL-W43-A02-HANDOFF"), ("scicert_task", "GEOLEAN-IN-W43-A02"),
    ("scope", "Admitted exchange recurrence and exact stage binding")]

def checkValue (value : Value) : Option Unit := do
  let .object fields := value | none
  expect fields [
    ("format", "scicert-formal-proof-request/1"),
    ("task_id", "PROOF-REQUEST-E2E-COUPLED-DYNAMICS"),
    ("phase", "prepare"),
    ("requested_handoff", "GL-E2E-COUPLED-DYNAMICS-HANDOFF"),
    ("candidate_binding_task", "GL-E2E-COUPLED-DYNAMICS-BIND-REQUEST"),
    ("original_publication_task", "E2E-COUPLED-DYNAMICS-PUBLISH-INPUTS"),
    ("scicert_intake_task", "GEOLEAN-IN-E2E-COUPLED-DYNAMICS"),
    ("expected_theorem", "SciCert.E2EFEMForcingInput.originalFEMForcingComposition"),
    ("expected_trajectory_theorem", "SciCert.E2EFEMForcingInput.sourcePublishedTrajectoryEnclosure")]
  checkPublications (← field? fields "publication_roles")
  checkReceipts (← field? fields "receipt_roles")
  checkUpstream (← field? fields "upstream_receipts")

def check (limits : Limits) (bytes : List UInt8) : Option Unit :=
  decodeBytes checkValue bytes limits

def DeclaredRoles (limits : Limits) (bytes : List UInt8) : Prop :=
  ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
    checkValue value = some ()

theorem check_sound {limits bytes} (accepted : check limits bytes = some ()) :
    DeclaredRoles limits bytes := decodeBytes_sound accepted

theorem check_document {limits bytes value} (document : Grammar.ByteDocument bytes value)
    (admissible : Grammar.Admissible limits bytes value) : check limits bytes = checkValue value := by
  simp only [check, decodeBytes, Grammar.decoder_complete _ _ _ document admissible]

theorem check_refused {limits bytes value} (document : Grammar.ByteDocument bytes value)
    (refused : checkValue value = none) : check limits bytes = none := by
  cases reviewed : check limits bytes with
  | none => rfl
  | some witness =>
    cases witness
    obtain ⟨parsed, original, _, accepted⟩ := check_sound reviewed
    rw [Grammar.byte_document_value_deterministic original document, refused] at accepted
    contradiction

#print axioms check_sound
#print axioms check_document
#print axioms check_refused

end GeoLean.Dynamics.RegisteredFEMRoles
