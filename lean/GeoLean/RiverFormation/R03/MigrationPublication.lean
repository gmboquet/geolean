import GeoLean.RiverFormation.R03.MigrationReceipt

/-! The host supplies the independently approved installed candidate and authenticated archive review.
Reopen the original review and check its numerical comparison against the ordered original geometry. -/
namespace GeoLean.RiverFormation.R03.MigrationPublication

open GeoLean.Wire GeoLean.Wire.Fields MigrationOriginals MigrationReceipt

structure Candidate where
  source : String
  build : String
  registry : String

structure Approval where
  originals : List String
  review : String
  selection : String
  protocol : String
  trustSnapshot : String
  candidate : Candidate
  archive : String
  centerlines : String
  layer : String
  provider : String
  prospective : Bool
  unavailable : List String := []

private def require (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def candidateValue (candidate : Candidate) : Value :=
  Canonical.normalize (.object [("source_digest", .string candidate.source),
    ("build_digest", .string candidate.build), ("registry_digest", .string candidate.registry)])

private def exact (fields : List (String × Value)) (name expected : String) : Option Unit :=
  field? fields name >>= literal? expected

private def archiveKeys := ["archive_sha256", "archive_bytes", "layer", "projected_crs", "feature_ids",
  "empty_feature_ids", "centerlines_sha256"]

def review? (approved : Approval) (prepared : Prepared) (comparison : Value) (value : Value) : Option Unit := do
  let fields ← object? ["format", "status", "mode", "candidate", "selection_sha256", "protocol_sha256",
    "trust_snapshot_sha256", "comparison_provider", "inputs_available_s", "attestations", "comparison",
    "survey_archive", "forecast_commitment_authenticated", "survey_release_authenticated",
    "prospective_forecast_issue_authenticated", "installed_producer_execution_established",
    "physical_field_qualification_established"] value
  let .object expectedComparison := Canonical.normalize comparison | none
  exact fields "format" "scicert-river-r03-authenticated-migration-review/2"
  exact fields "mode" (if approved.prospective then "prospective" else "blinded-retrospective")
  exact fields "selection_sha256" approved.selection
  exact fields "protocol_sha256" approved.protocol
  exact fields "trust_snapshot_sha256" approved.trustSnapshot
  exact fields "comparison_provider" approved.provider
  require (field? fields "candidate" = some (candidateValue approved.candidate) ∧
    field? fields "comparison" = some (.object expectedComparison) ∧
    field? fields "status" = field? expectedComparison "status")
  require (field? fields "forecast_commitment_authenticated" = some (.bool true) ∧
    field? fields "survey_release_authenticated" = some (.bool true) ∧
    field? fields "prospective_forecast_issue_authenticated" = some (.bool approved.prospective) ∧
    field? fields "installed_producer_execution_established" = some (.bool false) ∧
    field? fields "physical_field_qualification_established" = some (.bool false))
  let survey ← field? fields "survey_archive" >>= object? archiveKeys
  exact survey "archive_sha256" approved.archive
  exact survey "projected_crs" prepared.chart.crs
  exact survey "layer" approved.layer
  exact survey "centerlines_sha256" approved.centerlines

def roots? (approved : Approval) (documents : Documents) (review : Original) (limits : Limits) : Option Unit :=
  let candidate := approved.candidate
  let software := if candidate.source = candidate.build then [candidate.source] else [candidate.source, candidate.build]
  let pins := documents.pins ++ [approved.review, approved.selection, approved.protocol, approved.trustSnapshot,
    candidate.registry, approved.archive,
    approved.centerlines] ++ software
  require (review.measuredDigest = approved.review ∧ documents.pins = approved.originals ∧ pins.Nodup ∧
    pins.all Graph.digestSyntax = true ∧ pins.all (fun pin => decide (pin ∉ approved.unavailable)) = true ∧
    (documents.all.map (·.bytes.length)).sum + review.bytes.length ≤ limits.bytes)

structure Checked (approved : Approval) (documents : Documents) (review : Original) (limits : Limits) where
  prepared : Prepared
  comparison : Value
  selected : roots? approved documents review limits = some ()
  reopened : reopen documents approved.originals approved.archive limits = some prepared
  computed : comparisonValue documents prepared = some comparison
  originalReview : decodeBytes (review? approved prepared comparison) review.bytes limits = some ()

def check (approved : Approval) (documents : Documents) (review : Original) (limits : Limits) :
    Option (Checked approved documents review limits) :=
  match selected : roots? approved documents review limits with
  | none => none
  | some () =>
    match reopened : reopen documents approved.originals approved.archive limits with
    | none => none
    | some prepared =>
      match computed : comparisonValue documents prepared with
      | none => none
      | some comparison =>
        match originalReview : decodeBytes (review? approved prepared comparison) review.bytes limits with
        | none => none
        | some () => some ⟨prepared, comparison, selected, reopened, computed, originalReview⟩

theorem Checked.reviewByteMeaning {approved documents review limits}
    (checked : Checked approved documents review limits) :
    ∃ value, Grammar.ByteDocument review.bytes value ∧ Grammar.Admissible limits review.bytes value ∧
      review? approved checked.prepared checked.comparison value = some () :=
  decodeBytes_sound checked.originalReview

end GeoLean.RiverFormation.R03.MigrationPublication
