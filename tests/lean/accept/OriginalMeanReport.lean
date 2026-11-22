import GeoLean.Proof.Source
import GeoLean.Wire.CanonicalRuntime

namespace GeoLean.OriginalMeanReportFixture
open GeoLean.Statistics GeoLean.Statistics.MeanReportSource GeoLean.Wire
open GeoLean.Proof.Program (Selected Request certify buildNodes buildRule findNode)

private def reportText (center radius : String) : String := r#"{
  "format":"scicert-mean-report-claim/0.1",
  "procedure":{
    "format":"scicert-uniform-box-mean-claim/0.1",
    "law":{"kind":"continuous-uniform-box/v1"},
    "base":{
      "format":"scicert-affine-mean-claim/0.1",
      "family":{
        "format":"scicert-affine-family-claim/0.1",
        "model":{
          "operator":{"kind":"csr/v1","n":1,"rows":[0,1],"columns":[0],"values":["1/1"]},
          "rhs_coefficients":[["1/1"]],
          "parameter_box":[{"lower":"0/1","upper":"1/1"}],
          "qoi":{"offset":"0/1","weights":["1/1"]},
          "output_dimension":[0,0,0,0,0,0,0]
        },
        "candidate_coefficients":[["1/1"]],
        "coordinate_radius":"0/1"
      },
      "statistics":{
        "format":"scicert-bounded-iid-claim/0.1",
        "target":"common-expectation/v1",
        "count":2,
        "support":{"lower":"0/1","upper":"1/1"},
        "numerical_error":"0/1",
        "sampling_radius":"2/1",
        "total_radius":"2/1",
        "risk":"1/20"
      }
    }
  },
  "inputs":[["1/4"],["3/4"]],
  "values":["1/4","3/4"],
  "execution_error":"0/1",
  "center":""# ++ center ++ r#"",
  "radius":""# ++ radius ++ r#""
}"#

private def bytes (center radius : String) := (reportText center radius).toUTF8.data.toList
private def limits : Limits := {bytes := 4096, depth := 24, nodes := 256}
private def replay (center : String) (radius := "2/1") :=
  replayObservedArithmetic 96 (bytes center radius) limits

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem original_ordered_observations_and_center :
    (replay "1/2").map (fun audited =>
      (audited.val.inputs, audited.val.values, audited.val.center, audited.val.radius)) =
        some ([[1/4], [3/4]], [1/4, 3/4], 1/2, 2) := by
  decide +kernel

theorem original_bytes_supply_observed_mean_rule :
    ∃ audited, replay "1/2" = some audited ∧ MeanReport.ObservedRule audited.val := by
  have present : (replay "1/2").isSome = true := by decide +kernel
  cases selected : replay "1/2" with
  | none => simp [selected] at present
  | some audited => exact ⟨audited, rfl, (replayObservedArithmetic_sound selected).2.1⟩

theorem original_shape_with_changed_center_fails_arithmetic :
    (Fields.decodeBytes (claim? 96) (bytes "3/4" "2/1") limits).isSome = true ∧
      (replay "3/4").isNone = true := by
  decide +kernel

theorem original_shape_with_too_small_radius_fails_arithmetic :
    (Fields.decodeBytes (claim? 96) (bytes "1/2" "1/1") limits).isSome = true ∧
      (replay "1/2" "1/1").isNone = true := by
  decide +kernel

private def assumptionDigest := "sha256:f3100f9f18a81f457ec4248bbdaaac140ed1b045292e9a270ae5b38d8bbb8c4f"
private def coverageDigest := "sha256:8f7ad864229eb7244ab8459345f1d35a5a8bb3557247394d1dfd1064f68dc7dd"
private def reportDigest := "sha256:da147e57f339a93068afb3d1833ac78917db4043e8ae2405c24e9bfa9d61bbe6"
private def packetDigest := "sha256:076166d439d9f2751f43cd2eef47746876a5b9f9f1d209e3ba67229d27a5a9b2"
private def graphLimits : Limits := {bytes := 8192, depth := 32, nodes := 1024}

private def reference (kind digest : String) : Value :=
  .object [("digest", .string digest), ("kind", .string kind), ("schema_version", .string "0.5")]

private def wrapped (kind digest : String) (payload : Value) : Value :=
  .object [("digest", .string digest), ("object", .object [
    ("kind", .string kind), ("payload", payload), ("schema_version", .string "0.5")
  ])]

private def typedAtom (profile : String) (claim : Value) : Value :=
  .object [("claim", claim), ("profile", .string profile), ("tag", .string "atom")]

private def decodedReport (center : String) : Option Value :=
  Fields.decodeBytes some (bytes center "2/1") limits

private def originalValues : Option (Value × Value) := do
  let report ← decodedReport "1/2"
  let .object fields := report | none
  let procedure ← Fields.field? fields "procedure"
  return (report, procedure)

private def packetValue (report procedure : Value) : Value :=
  let coverageClaim := typedAtom "uniform-box-mean/v1" procedure
  let assumption := wrapped "assumption" assumptionDigest
    (.object [("category", .string "mathematical"), ("claim", coverageClaim)])
  let coverage := wrapped "certificate" coverageDigest (.object [
    ("conclusion", coverageClaim), ("premises", .array []),
    ("rule", .object [("method", .string "assume/v1"), ("assumption", reference "assumption" assumptionDigest)])
  ])
  let reportNode := wrapped "certificate" reportDigest (.object [
    ("conclusion", typedAtom "mean-report/v1" report), ("premises", .array [reference "certificate" coverageDigest]),
    ("rule", .object [("method", .string "mean-report/v1"), ("source", reference "certificate" coverageDigest)])
  ])
  .object [
    ("format", .string "scicert-proof-program/0.5"), ("objects", .array [assumption, coverage, reportNode]),
    ("roots", .array [reference "certificate" reportDigest]), ("attachments", .array [])
  ]

private def requestValue (report : Value) (assumptions : List String) : Value :=
  .object [
    ("assumptions", .array (assumptions.map (reference "assumption"))),
    ("claim", typedAtom "mean-report/v1" report), ("expected", reference "certificate" reportDigest),
    ("format", .string "scicert-proof-request/0.5"), ("index", .integer 0), ("source", .string packetDigest)
  ]

private def packetBytes : Option (List UInt8) := do
  let (report, procedure) ← originalValues
  (Canonical.canonicalEncodeFast (packetValue report procedure) graphLimits).toOption

private def requestBytes (center : String) (assumptions : List String) : Option (List UInt8) := do
  let report ← decodedReport center
  (Canonical.canonicalEncodeFast (requestValue report assumptions) graphLimits).toOption

private def packetRosterFrom (value : Value) : Option (List String × List String) :=
  (GeoLean.Proof.Source.raw? value).map (fun packet =>
    (packet.roots, packet.entries.map GeoLean.Proof.Source.RawEntry.reference))

private def packetRoster : Option (List String × List String) := do
  let (report, procedure) ← originalValues
  packetRosterFrom (Canonical.normalizeFast (packetValue report procedure))

theorem original_packet_retains_exact_root_and_ordered_graph :
    packetRoster = some ([reportDigest], [assumptionDigest, coverageDigest, reportDigest]) := by
  decide +kernel

private def typedPacket (report : MeanReport.Claim) : Selected :=
  ⟨[⟨assumptionDigest, .atom (.uniformBoxMean report.procedure)⟩], [
    ⟨coverageDigest, .atom (.uniformBoxMean report.procedure), .assume assumptionDigest⟩,
    ⟨reportDigest, .atom (.meanReport report), .meanReport coverageDigest⟩
  ], reportDigest⟩

private def typedRequest (report : MeanReport.Claim) : Request :=
  ⟨packetDigest, 0, reportDigest, .atom (.meanReport report), [assumptionDigest]⟩

private theorem checked_typed_report (report : MeanReport.Claim) (valid : MeanReport.Valid report) :
    (certify (typedPacket report) (typedRequest report) [] []).bind
      (fun checked => some (checked.node.reference, checked.node.assumptions)) =
        some (reportDigest, [assumptionDigest]) := by
  simp [certify, typedPacket, typedRequest, buildNodes, buildRule, findNode,
    GeoLean.Proof.Program.assumption, GeoLean.Scientific.Shared.Logic.merge,
    valid, assumptionDigest, coverageDigest, reportDigest]

theorem original_observed_arithmetic_checks_the_typed_report_graph :
    (do let observed ← replay "1/2"
        let certificate ← certify (typedPacket observed.val) (typedRequest observed.val) [] []
        return (certificate.node.reference, certificate.node.assumptions)) =
      some (reportDigest, [assumptionDigest]) := by
  have observed : (replay "1/2").isSome = true := by decide +kernel
  cases selected : replay "1/2" with
  | none => simp [selected] at observed
  | some report => simpa [selected] using checked_typed_report report.val report.property

private theorem canonical_redecode {α : Type} {value : Value} {encoded : List UInt8}
    (decode : Value → Option α) (serialized : Canonical.canonicalEncodeFast value graphLimits = .ok encoded) :
    Fields.decodeBytes decode encoded graphLimits = decode (Canonical.normalizeFast value) := by
  have encodedExact : Canonical.canonicalEncode value graphLimits = .ok encoded := by
    simpa only [Canonical.canonicalEncodeFast_eq] using serialized
  simp only [Fields.decodeBytes, (Canonical.canonicalEncode_sound encodedExact).2, Canonical.normalizeFast_eq]

theorem original_packet_has_expected_canonical_size :
    packetBytes.map List.length = some 3700 := by
  decide +kernel

theorem original_request_serializes_separately :
    (requestBytes "1/2" [assumptionDigest]).isSome = true := by
  decide +kernel

private def requestReferenceText (kind digest : String) : String :=
  r#"{"digest":""# ++ digest ++ r#"","kind":""# ++ kind ++ r#"","schema_version":"0.5"}"#

private def rawSeparateRequest : List UInt8 :=
  (r#"{"format":"scicert-proof-request/0.5","source":""# ++ packetDigest ++
    r#"","index":0,"expected":"# ++ requestReferenceText "certificate" reportDigest ++
    r#","assumptions":["# ++ requestReferenceText "assumption" assumptionDigest ++
    r#"],"claim":{"claim":"# ++ reportText "1/2" "2/1" ++
    r#","profile":"mean-report/v1","tag":"atom"}}"#).toUTF8.data.toList

private def separateRequestInput : Option GeoLean.Proof.Source.RequestInput :=
  Fields.decodeBytes GeoLean.Proof.Source.requestInput? rawSeparateRequest graphLimits

set_option maxRecDepth 8000 in
theorem staged_original_byte_request_retains_exact_references :
    separateRequestInput.map (fun input => (input.source, input.index, input.reference, input.assumptions)) =
      some (packetDigest, 0, reportDigest, [assumptionDigest]) := by
  decide +kernel

private def exactRetainedClaim : Option Bool := do
  let input ← separateRequestInput
  let report ← decodedReport "1/2"
  return Canonical.valueEq input.claim (typedAtom "mean-report/v1" report)

set_option maxRecDepth 8000 in
theorem staged_original_byte_request_keeps_the_original_report_claim :
    exactRetainedClaim = some true := by
  decide +kernel

private theorem formula_from_report {fuel : Nat} {original : Value} {report : MeanReport.Claim}
    (decoded : claim? 96 original = some report) :
    GeoLean.Proof.Source.formula? 96 (fuel + 1) (typedAtom "mean-report/v1" original) =
      some (.atom (.meanReport report)) := by
  change (claim? 96 original).bind
      (fun checked => some (.atom (.meanReport checked) : GeoLean.Proof.Program.Formula)) =
    some (.atom (.meanReport report) : GeoLean.Proof.Program.Formula)
  simp [decoded]

theorem separate_original_bytes_reconstruct_exact_typed_request (fuel : Nat) :
    ∃ observed, replay "1/2" = some observed ∧
      Fields.decodeBytes (GeoLean.Proof.Source.request? 96 (fuel + 1)) rawSeparateRequest graphLimits =
        some (typedRequest observed.val) := by
  have originalHeader := staged_original_byte_request_retains_exact_references
  cases opened : separateRequestInput with
  | none => simp [opened] at originalHeader
  | some input =>
    have present : (replay "1/2").isSome = true := by decide +kernel
    cases checked : replay "1/2" with
    | none => simp [checked] at present
    | some observed =>
      obtain ⟨⟨original, document, admitted, reportRead⟩, _, _⟩ :=
        replayObservedArithmetic_sound checked
      have parsed := Grammar.decoder_complete _ _ _ document admitted
      have decoded : decodedReport "1/2" = some original := by
        simp [decodedReport, Fields.decodeBytes, parsed]
      have sameClaim : input.claim = typedAtom "mean-report/v1" original :=
        (Canonical.valueEq_iff _ _).mp (by
          simpa [exactRetainedClaim, opened, decoded] using staged_original_byte_request_keeps_the_original_report_claim)
      have claimRead : GeoLean.Proof.Source.formula? 96 (fuel + 1) input.claim =
          some (.atom (.meanReport observed.val)) := by
        rw [sameClaim]
        exact formula_from_report reportRead
      obtain ⟨source, index, root, assumptions⟩ :
          input.source = packetDigest ∧ input.index = 0 ∧
            input.reference = reportDigest ∧ input.assumptions = [assumptionDigest] := by
        simpa [opened] using originalHeader
      refine ⟨observed, rfl, ?_⟩
      simpa [typedRequest, source, index, root, assumptions] using
        GeoLean.Proof.Source.request_from_original_input opened claimRead

private def selectedOriginalReportMatches : Option Bool := do
  let (report, procedure) ← originalValues
  let observed ← replay "1/2"
  let selected ← GeoLean.Proof.Source.project 96 1 2 (typedRequest observed.val)
    (Canonical.normalizeFast (packetValue report procedure))
  return decide (selected = typedPacket observed.val)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem original_graph_selects_exact_typed_report_and_procedure :
    selectedOriginalReportMatches = some true := by
  decide +kernel

theorem original_packet_bytes_select_the_exact_ordered_graph :
    ∃ bytes, packetBytes = some bytes ∧ Fields.decodeBytes packetRosterFrom bytes graphLimits =
      some ([reportDigest], [assumptionDigest, coverageDigest, reportDigest]) := by
  have present := original_packet_has_expected_canonical_size
  cases values : originalValues with
  | none => simp [packetBytes, values] at present
  | some pair =>
    rcases pair with ⟨report, procedure⟩
    cases encoded : Canonical.canonicalEncodeFast (packetValue report procedure) graphLimits with
    | error cause => simp [packetBytes, values, encoded, Except.toOption] at present
    | ok bytes =>
      refine ⟨bytes, by simp [packetBytes, values, encoded, Except.toOption], ?_⟩
      rw [canonical_redecode _ encoded]
      simpa [packetRoster, values] using original_packet_retains_exact_root_and_ordered_graph

theorem original_packet_bytes_reconstruct_exact_typed_graph :
    ∃ packet observed, packetBytes = some packet ∧ replay "1/2" = some observed ∧
      Fields.decodeBytes (GeoLean.Proof.Source.project 96 1 2 (typedRequest observed.val)) packet graphLimits =
        some (typedPacket observed.val) := by
  have expected := original_graph_selects_exact_typed_report_and_procedure
  cases originals : originalValues with
  | none => simp [selectedOriginalReportMatches, originals] at expected
  | some pair =>
    rcases pair with ⟨report, procedure⟩
    cases checked : replay "1/2" with
    | none => simp [selectedOriginalReportMatches, originals, checked] at expected
    | some observed =>
      cases projected : GeoLean.Proof.Source.project 96 1 2 (typedRequest observed.val)
          (Canonical.normalizeFast (packetValue report procedure)) with
      | none => simp [selectedOriginalReportMatches, originals, checked, projected] at expected
      | some selected =>
        have selectedExact : selected = typedPacket observed.val := of_decide_eq_true (by
          simpa [selectedOriginalReportMatches, originals, checked, projected] using expected)
        have present := original_packet_has_expected_canonical_size
        cases encoded : Canonical.canonicalEncodeFast (packetValue report procedure) graphLimits with
        | error cause => simp [packetBytes, originals, encoded, Except.toOption] at present
        | ok packet =>
          refine ⟨packet, observed, by simp [packetBytes, originals, encoded, Except.toOption], rfl, ?_⟩
          rw [canonical_redecode _ encoded, projected, selectedExact]

theorem original_byte_certificate_denotes_exact_observed_report :
    ∃ (packet : List UInt8) (observed : {report : MeanReport.Claim // MeanReport.Valid report})
      (certificate : GeoLean.Proof.Source.OriginalCertificate packet rawSeparateRequest graphLimits
        96 1 2 packetDigest []),
      packetBytes = some packet ∧ replay "1/2" = some observed ∧
      certificate.request.claim = .atom (.meanReport observed.val) ∧
      certificate.request.assumptions = [assumptionDigest] ∧
      (GeoLean.Scientific.Shared.Logic.holds GeoLean.Proof.Program.atomMeaning
        (GeoLean.Proof.Program.assumption certificate.selected.declarations)
        certificate.request.assumptions () → observed.val.denotation) := by
  obtain ⟨packet, observed, originalPacket, exactObserved, projected⟩ := original_packet_bytes_reconstruct_exact_typed_graph
  obtain ⟨requestReport, exactRequestReport, requestRead⟩ := separate_original_bytes_reconstruct_exact_typed_request 0
  have same : observed = requestReport := Option.some.inj (exactObserved.symm.trans exactRequestReport)
  rw [← same] at requestRead
  have accepted : (certify (typedPacket observed.val) (typedRequest observed.val) [] []).isSome = true := by
    obtain ⟨checked, found, _⟩ := Option.bind_eq_some_iff.mp (checked_typed_report observed.val observed.property)
    simp [found]
  let certificate : GeoLean.Proof.Source.OriginalCertificate packet rawSeparateRequest graphLimits
      96 1 2 packetDigest [] :=
    ⟨typedRequest observed.val, typedPacket observed.val, requestRead, rfl, projected, [], accepted⟩
  exact ⟨packet, observed, certificate, originalPacket, exactObserved, rfl, rfl,
    (certificate.meanReport_denotation rfl).2.2.2.2⟩

private def changedReportRequest (report : MeanReport.Claim) : Request :=
  {typedRequest report with claim := .atom (.meanReport {report with center := report.center + 1})}

private def missingProcedureRequest (report : MeanReport.Claim) : Request :=
  {typedRequest report with assumptions := []}

private theorem typed_graph_refuses_changed_report (report : MeanReport.Claim) (valid : MeanReport.Valid report) :
    (certify (typedPacket report) (changedReportRequest report) [] []).isNone = true := by
  have different : report ≠ {report with center := report.center + 1} := by
    intro same
    have centers := congrArg MeanReport.Claim.center same
    change report.center = report.center + 1 at centers
    linarith
  simp [certify, typedPacket, typedRequest, changedReportRequest, buildNodes, buildRule, findNode,
    GeoLean.Proof.Program.assumption, valid, assumptionDigest, coverageDigest, reportDigest, different]

private theorem typed_graph_refuses_missing_procedure (report : MeanReport.Claim) (valid : MeanReport.Valid report) :
    (certify (typedPacket report) (missingProcedureRequest report) [] []).isNone = true := by
  simp [certify, typedPacket, typedRequest, missingProcedureRequest, buildNodes, buildRule, findNode,
    GeoLean.Proof.Program.assumption, GeoLean.Scientific.Shared.Logic.merge,
    valid, assumptionDigest, coverageDigest, reportDigest]

theorem exact_original_graph_refuses_changed_claim_and_dropped_premise :
    ∃ packet observed, packetBytes = some packet ∧ replay "1/2" = some observed ∧
      Fields.decodeBytes (GeoLean.Proof.Source.project 96 1 2 (typedRequest observed.val)) packet graphLimits =
        some (typedPacket observed.val) ∧
      (certify (typedPacket observed.val) (changedReportRequest observed.val) [] []).isNone = true ∧
      (certify (typedPacket observed.val) (missingProcedureRequest observed.val) [] []).isNone = true := by
  obtain ⟨packet, observed, raw, original, exactGraph⟩ := original_packet_bytes_reconstruct_exact_typed_graph
  exact ⟨packet, observed, raw, original, exactGraph,
    typed_graph_refuses_changed_report observed.val observed.property,
    typed_graph_refuses_missing_procedure observed.val observed.property⟩

#print axioms original_ordered_observations_and_center
#print axioms original_bytes_supply_observed_mean_rule
#print axioms original_shape_with_changed_center_fails_arithmetic
#print axioms original_shape_with_too_small_radius_fails_arithmetic
#print axioms original_packet_retains_exact_root_and_ordered_graph
#print axioms original_observed_arithmetic_checks_the_typed_report_graph
#print axioms original_packet_has_expected_canonical_size
#print axioms original_request_serializes_separately
#print axioms staged_original_byte_request_retains_exact_references
#print axioms staged_original_byte_request_keeps_the_original_report_claim
#print axioms separate_original_bytes_reconstruct_exact_typed_request
#print axioms original_graph_selects_exact_typed_report_and_procedure
#print axioms original_packet_bytes_select_the_exact_ordered_graph
#print axioms original_packet_bytes_reconstruct_exact_typed_graph
#print axioms original_byte_certificate_denotes_exact_observed_report
#print axioms exact_original_graph_refuses_changed_claim_and_dropped_premise

end GeoLean.OriginalMeanReportFixture
