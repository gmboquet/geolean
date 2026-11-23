import GeoLean.UQ.PilotUtilitySource

/-! Tie the approved family of pilot criteria to the exact checked forward,
inverse and risk originals. Attach each proof to the published row that
selected it, including adverse rows and unnormalized inverse outputs. -/
namespace GeoLean.UQ.PilotUtilityEvidence

open GeoLean.Statistics.DependentRiskSource (OriginalCertificate)
open GeoLean.Wire (Limits)
open CoupledHistoryOriginals (World)
open CoupledChronologyMixture (Rows)
open CoupledChronologyPosteriorLaw (OrderTables)
open CoupledModeApproximationBatch (Entry)
open PilotUtilitySource (Registration RowSelection PublishedRow)

structure InverseOriginals where
  dimension : ℕ
  source : CoupledModeApproximationSource.Originals
  pins : CoupledModeApproximationSource.Pins
  limits : Limits
  bits : ℕ
  lookup : String → String → Option (World dimension)
  rows : Rows
  tables : OrderTables

private abbrev Inverse (originals : InverseOriginals) :=
  CoupledModeApproximationSource.Certificate originals.source originals.pins originals.limits originals.bits
    originals.lookup originals.rows originals.tables

structure RowEvidence {riskRequest riskReport : List UInt8} {limits : Limits}
    (risk : OriginalCertificate riskRequest riskReport limits) where
  selected : RowSelection
  published : PublishedRow
  forwardOriginals : PilotForwardEvidence.Originals
  forwardBits : ℕ
  forward : PilotForwardEvidence.Certificate (published.asRow selected)
    selected.forwardSelection forwardOriginals forwardBits risk
  inverseOriginals : InverseOriginals
  inverseSource : Inverse inverseOriginals
  inverse : PilotInversePrecision.Certificate (published.asRow selected) selected.inverse inverseSource
  inverse_status : published.inverseStatus = inverse.entry.projection.status

def RowEvidence.forwardMember {riskRequest riskReport : List UInt8} {limits : Limits}
    {risk : OriginalCertificate riskRequest riskReport limits} (row : RowEvidence risk) : PilotBranchEvidence.Member risk :=
  ⟨row.published.asRow row.selected, row.selected.forwardSelection, row.forwardOriginals, row.forwardBits, row.forward⟩

inductive Failure
  | forwardRejected (reason : PilotForwardEvidence.Failure)
  | inverseOriginalRejected (reason : CoupledModeApproximationSource.Failure)
  | inverseRejected (reason : PilotInversePrecision.Failure)
  | inverseStatusMismatch
  | branchRejected (reason : PilotBranchEvidence.Failure)
  | branchRosterMismatch
  | selectedRowsMismatch
  | publishedRowsMismatch
  deriving DecidableEq, Repr

def replayRow {riskRequest riskReport : List UInt8} {limits : Limits}
    (risk : OriginalCertificate riskRequest riskReport limits) (selected : RowSelection) (published : PublishedRow)
    (forwardOriginals : PilotForwardEvidence.Originals) (forwardBits : ℕ)
    (inverseOriginals : InverseOriginals) (inverseEntry : Entry) : Except Failure (RowEvidence risk) := do
  let row := published.asRow selected
  let forward ← (PilotForwardEvidence.replay row selected.forwardSelection forwardOriginals forwardBits risk).mapError
    .forwardRejected
  let inverseSource ← (CoupledModeApproximationSource.replay inverseOriginals.source inverseOriginals.pins
    inverseOriginals.limits inverseOriginals.bits inverseOriginals.lookup inverseOriginals.rows inverseOriginals.tables).mapError
    .inverseOriginalRejected
  let inverse ← (PilotInversePrecision.check row selected.inverse inverseEntry inverseSource).mapError .inverseRejected
  if status : published.inverseStatus = inverse.entry.projection.status then
    return ⟨selected, published, forwardOriginals, forwardBits, forward, inverseOriginals, inverseSource, inverse, status⟩
  else throw .inverseStatusMismatch

structure BranchEvidence where
  selected : PilotBranchEvidence.Selection
  riskOriginals : PilotBranchEvidence.Originals
  riskLimits : Limits
  risk : PilotBranchEvidence.RiskCertificate selected riskOriginals riskLimits
  rows : List (RowEvidence risk.risk)
  forward : PilotBranchEvidence.Certificate risk (fun index => (rows.get index).forwardMember)

def checkBranch {selected originals limits} (risk : PilotBranchEvidence.RiskCertificate selected originals limits)
    (rows : List (RowEvidence risk.risk)) : Except Failure BranchEvidence := do
  let checked ← (PilotBranchEvidence.check risk (fun index => (rows.get index).forwardMember)).mapError .branchRejected
  return ⟨selected, originals, limits, risk, rows, checked⟩

variable {originals : PilotUtilitySource.Originals} {pins : PilotUtilitySource.Pins}
  {approved : Registration} {limits : Limits} {bits : ℕ}
  {source : PilotUtilitySource.Certificate originals pins approved limits bits}

structure Certificate (source : PilotUtilitySource.Certificate originals pins approved limits bits)
    (branches : List BranchEvidence) : Type where
  exact_branches : branches.map BranchEvidence.selected = approved.branches
  exact_row_selections : (branches.flatMap fun branch => branch.rows.map RowEvidence.selected) = approved.rows
  exact_publication : (branches.flatMap fun branch => branch.rows.map RowEvidence.published) = source.report.val.rows

def check (source : PilotUtilitySource.Certificate originals pins approved limits bits)
    (branches : List BranchEvidence) : Except Failure (Certificate source branches) := do
  if exactBranches : branches.map BranchEvidence.selected = approved.branches then
    if exactSelections : (branches.flatMap fun branch => branch.rows.map RowEvidence.selected) = approved.rows then
      if exactReport : (branches.flatMap fun branch => branch.rows.map RowEvidence.published) = source.report.val.rows then
        pure ⟨exactBranches, exactSelections, exactReport⟩
      else throw .publishedRowsMismatch
    else throw .selectedRowsMismatch
  else throw .branchRosterMismatch

theorem Certificate.every_published_inverse {branches} (checked : Certificate source branches)
    {published : PublishedRow} (retained : published ∈ source.report.val.rows) :
    ∃ branch ∈ branches, ∃ row ∈ branch.rows,
      row.published = published ∧ published.inverseStatus = row.inverse.entry.projection.status := by
  obtain ⟨branch, enrolled, publishedRow⟩ := List.mem_flatMap.mp (checked.exact_publication.symm ▸ retained)
  obtain ⟨row, bound, exact⟩ := List.mem_map.mp publishedRow
  exact ⟨branch, enrolled, row, bound, exact, exact ▸ row.inverse_status⟩

theorem Certificate.every_registered_selection {branches} (checked : Certificate source branches)
    {selected : RowSelection} (registered : selected ∈ approved.rows) :
    ∃ branch ∈ branches, ∃ row ∈ branch.rows, row.selected = selected := by
  obtain ⟨branch, enrolled, selectedRow⟩ := List.mem_flatMap.mp (checked.exact_row_selections.symm ▸ registered)
  obtain ⟨row, bound, exact⟩ := List.mem_map.mp selectedRow
  exact ⟨branch, enrolled, row, bound, exact⟩

#print axioms Certificate.every_published_inverse
#print axioms Certificate.every_registered_selection

end GeoLean.UQ.PilotUtilityEvidence
