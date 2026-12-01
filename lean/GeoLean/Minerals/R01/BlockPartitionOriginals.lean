import GeoLean.Minerals.R01.BlockPartition
import GeoLean.Minerals.R01.WeightedGrade
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Decode and compare the selected original Minerals R01 geometry, mass and grade report. -/
namespace GeoLean.Minerals.R01.BlockPartitionOriginals

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Minerals.R01.BlockPartition
open GeoLean.Minerals.R01.GradeTonnage (Band)
open GeoLean.FEM.ConservativeCellTransfer (Interval)

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  registration : Original
  model : Original
  report : Original

structure Support where
  site : String
  frame : String
  datum : String
  target : String
  commodity : String
  epoch : Int
  deriving DecidableEq

structure Registration where
  support : Support
  bounds : Box
  modelDigest : String

structure Alternative where
  name : String
  contributions : List Contribution
  deriving DecidableEq

private def basis := "in-situ-dry-bulk-and-commodity-mass-fraction"

private def label? : Value → Option String
  | .string text => do
    let first :: rest := text.toList | none
    guard (text.length ≤ 128 ∧ first.isAlphanum = true ∧
      rest.all (fun c => c.isAlphanum || ['_', '.', ':', '/', '-'].contains c) = true)
    pure text
  | _ => none

private def band? (bits : Nat) : Value → Option Band
  | .array [lower, upper] => do
    let a ← rational? bits lower
    let b ← rational? bits upper
    if a ≤ b then some ⟨a, b⟩ else none
  | _ => none

private def axis? (original : Value) : Option Interval := do
  let band ← band? 256 original
  if band.lower < band.upper then some ⟨band.lower, band.upper⟩ else none

private def box? (original : Value) : Option Box := do
  let fields ← object? ["x_m", "y_m", "z_m"] original
  return ⟨← field? fields "x_m" >>= axis?, ← field? fields "y_m" >>= axis?, ← field? fields "z_m" >>= axis?⟩

private def support? (original : Value) : Option Support := do
  let fields ← object? ["site_id", "frame", "elevation_datum", "target_id", "commodity", "epoch_s"] original
  let .integer epoch ← field? fields "epoch_s" | none
  return ⟨← field? fields "site_id" >>= label?, ← field? fields "frame" >>= label?,
    ← field? fields "elevation_datum" >>= label?, ← field? fields "target_id" >>= label?,
    ← field? fields "commodity" >>= label?, epoch⟩

private def registration? (original : Value) : Option Registration := do
  let fields ← object? ["format", "support", "basis", "target_bounds", "block_model_sha256"] original
  literal? "scicert-minerals-r01-grade-support-registration/1" (← field? fields "format")
  literal? basis (← field? fields "basis")
  let .string pin ← field? fields "block_model_sha256" | none
  return ⟨← field? fields "support" >>= support?, ← field? fields "target_bounds" >>= box?, pin⟩

private def block? (original : Value) : Option Block := do
  let fields ← object? ["block_id", "material_id", "bounds", "dry_density_kg_m3", "grade_mass_fraction"] original
  return ⟨← field? fields "block_id" >>= label?, ← field? fields "material_id" >>= label?,
    ← field? fields "bounds" >>= box?, ← field? fields "dry_density_kg_m3" >>= band? 256,
    ← field? fields "grade_mass_fraction" >>= band? 256⟩

private def model? (registration : Registration) (original : Value) : Option (List Alternative) := do
  let fields ← object? ["format", "support", "basis", "alternatives"] original
  literal? "scicert-minerals-r01-grade-block-model/1" (← field? fields "format")
  literal? basis (← field? fields "basis")
  let support ← field? fields "support" >>= support?
  guard (support = registration.support)
  let .object choices ← field? fields "alternatives" | none
  guard (0 < choices.length ∧ choices.length ≤ 16)
  choices.mapM fun (key, value) => do
    let name ← label? (.string key)
    let selected ← array? block? value
    return ⟨name, ← checkedPartition registration.bounds selected⟩

private def contribution? (name : String) (original : Value) : Option Contribution := do
  let fields ← object? ["material_id", "matched_bounds", "volume_m3", "dry_rock_kg",
    "grade_mass_fraction", "commodity_kg"] original
  return ⟨name, ← field? fields "material_id" >>= label?, ← field? fields "matched_bounds" >>= box?,
    ← field? fields "volume_m3" >>= rational? 262144, ← field? fields "dry_rock_kg" >>= band? 262144,
    ← field? fields "grade_mass_fraction" >>= band? 256, ← field? fields "commodity_kg" >>= band? 262144⟩

private def gradeInputs (row : Contribution) : WeightedGrade.Block ℚ :=
  ⟨row.dryKg.lower, row.dryKg.upper, row.grade.lower, row.grade.upper⟩

private def compareAlternative (target : Box) (alternative : Alternative) (value : Value) : Option Unit := do
  let fields ← object? ["coverage_m3", "dry_rock_tonnes", "commodity_tonnes", "mass_weighted_grade",
    "block_contributions"] value
  let coverage ← field? fields "coverage_m3" >>= rational? 262144
  let dry ← field? fields "dry_rock_tonnes" >>= band? 262144
  let commodity ← field? fields "commodity_tonnes" >>= band? 262144
  let grade ← field? fields "mass_weighted_grade" >>= band? 262144
  let exactGrade := WeightedGrade.compute alternative.contributions gradeInputs
  guard (coverage = target.volume ∧ dry = tonnes (alternative.contributions.map Contribution.dryKg) ∧
    commodity = tonnes (alternative.contributions.map Contribution.commodityKg) ∧
    (grade.lower, grade.upper) = exactGrade)
  let contributions ← object? (alternative.contributions.map Contribution.name) (← field? fields "block_contributions")
  let observed ← alternative.contributions.mapM fun row => field? contributions row.name >>= contribution? row.name
  guard (observed = alternative.contributions)

private def noFieldClaims := ["dry_density_calibration_authenticated", "independent_block_assay_established",
  "excavation_work_balance_established", "resource_or_reserve_estimate_established"]

private def report? (documents : Documents) (registration : Registration)
    (choices : List Alternative) (original : Value) : Option Unit := do
  let fields ← object? (["format", "status", "basis", "support", "registration_sha256", "block_model_sha256",
    "target_bounds", "alternatives"] ++ noFieldClaims) original
  literal? "scicert-minerals-r01-block-grade-result/1" (← field? fields "format")
  literal? "CONDITIONAL_GRADE_AND_TONNAGE" (← field? fields "status")
  literal? basis (← field? fields "basis")
  literal? documents.registration.measuredDigest (← field? fields "registration_sha256")
  literal? documents.model.measuredDigest (← field? fields "block_model_sha256")
  let support ← field? fields "support" >>= support?
  let target ← field? fields "target_bounds" >>= box?
  guard (support = registration.support ∧ target = registration.bounds)
  noFieldClaims.forM fun name => do
    let .bool false ← field? fields name | none
    pure ()
  let alternatives ← object? (choices.map Alternative.name) (← field? fields "alternatives")
  choices.forM fun choice => do
    let observed ← field? alternatives choice.name
    compareAlternative target choice observed

def check (selected : List String) (documents : Documents) (limits : Limits) : Option (List Alternative) := do
  guard ([documents.registration.measuredDigest, documents.model.measuredDigest, documents.report.measuredDigest] =
    selected ∧ selected.Nodup ∧ selected.all Graph.digestSyntax = true)
  let registration ← decodeBytes registration? documents.registration.bytes limits
  guard (registration.modelDigest = documents.model.measuredDigest)
  let choices ← decodeBytes (model? registration) documents.model.bytes limits
  decodeBytes (report? documents registration choices) documents.report.bytes limits
  return choices

theorem checked_originals {selected documents limits choices}
    (checked : check selected documents limits = some choices) :
    ∃ registration,
      registration.modelDigest = documents.model.measuredDigest ∧
      decodeBytes registration? documents.registration.bytes limits = some registration ∧
      decodeBytes (model? registration) documents.model.bytes limits = some choices ∧
      decodeBytes (report? documents registration choices) documents.report.bytes limits = some () := by
  unfold check at checked
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨registration, regRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, modelPin, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨decoded, modelRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨result, reportRead, final⟩ := Option.bind_eq_some_iff.mp rest
  cases result
  obtain rfl := Option.some.inj final
  by_cases same : registration.modelDigest = documents.model.measuredDigest
  · exact ⟨registration, same, regRead, modelRead, reportRead⟩
  · simp [guard, same] at modelPin

#print axioms checked_originals

end GeoLean.Minerals.R01.BlockPartitionOriginals
