import GeoLean.OneStrata.R03.PriorFeasible
import GeoLean.OneStrata.R03.PublishedPositions
import GeoLean.OneStrata.R03.ReportDigest
import GeoLean.OneStrata.R03.SectionSummary

/-! A single OneStrata R03 numerical ablation decision. The three projections
refer to one verifier-selected, original ablation report and its exact sources. -/
namespace GeoLean.OneStrata.R03.PriorReport

open GeoLean.Wire
open GeoLean.Proof.ControlledStudyOriginals (Pinned)
open GeoLean.Proof.OneStrataUseSource (CheckedSection)
open PriorContradiction (Originals CheckedInputs CheckedEnvelope bindInputs)
open PriorFeasible (Variant)
open PriorProjection (Feasible Row costChange squaredChange)

inductive PriorOutcome {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) where
  | feasible (constrained : PriorFeasible.Checked producer original .priorConstrained)
      (priorOnly : PriorFeasible.Checked producer original .priorOnly)
  | infeasible (contradiction : PriorContradiction.Checked producer original)

structure Checked {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits) (original : Originals) where
  inputs : CheckedInputs producer original
  envelope : CheckedEnvelope inputs
  internalDigest : ReportDigest.Checked hash envelope.value
  sectionSummary : SectionSummary.Checked envelope
  positions : PublishedPositions.Checked envelope
  independent : PriorFeasible.Checked producer original .independentMonotone
  priors : PriorOutcome producer original

/-- The independent projection must be feasible. The two prior variants
must both have checked optima or supply the same checked original contradiction. -/
def check {hash selected request sectionRaw service limits}
    (producer : CheckedSection hash selected request sectionRaw service limits)
    (original : Originals) : Option (Checked producer original) := do
  let inputs ← bindInputs producer original
  let envelope ← inputs.readEnvelope
  let internalDigest ← ReportDigest.check hash envelope.value
  let sectionSummary ← SectionSummary.check envelope
  let positions ← PublishedPositions.check envelope
  let independent ← PriorFeasible.checkEnvelope producer envelope .independentMonotone
  let priors ← match PriorContradiction.checkEnvelope producer envelope with
    | some contradiction => some (PriorOutcome.infeasible contradiction)
    | none => do
      let constrained ← PriorFeasible.checkEnvelope producer envelope .priorConstrained
      let priorOnly ← PriorFeasible.checkEnvelope producer envelope .priorOnly
      pure (PriorOutcome.feasible constrained priorOnly)
  return ⟨inputs, envelope, internalDigest, sectionSummary, positions, independent, priors⟩

def ProjectionVerified (rows : List Row) : Prop :=
  Feasible rows (rows.map Row.fitted) ∧
    ∀ ages, Feasible rows ages → 0 ≤ squaredChange rows ages ∧ squaredChange rows ages ≤ costChange rows ages

def PriorOutcome.Verified {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits}
    {original : Originals} : PriorOutcome producer original → Prop
  | .feasible constrained priorOnly => ProjectionVerified constrained.rows ∧ ProjectionVerified priorOnly.rows
  | .infeasible contradiction =>
    ∀ age, ¬ (PriorContradiction.BoundsHold contradiction.points age ∧
      PriorContradiction.Ordered contradiction.points age)

theorem Checked.original_report {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) :
    Pinned hash original.report original.reportPin ∧ Grammar.ByteDocument original.report checked.envelope.value :=
  ⟨checked.inputs.reportPin,
    (Grammar.decoder_sound _ _ _ checked.envelope.parsed).1⟩

/-- Bind the internal digest to the body of the same independently measured
report used by the original arithmetic and display checks. -/
theorem Checked.internal_result_digest {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) :
    Pinned hash original.report original.reportPin ∧
      ReportDigest.body? checked.envelope.value = some (checked.internalDigest.claim, checked.internalDigest.body) ∧
      Canonical.canonicalEncode checked.internalDigest.body PriorContradiction.ablationLimits =
        .ok checked.internalDigest.canonicalBody ∧
      Pinned hash checked.internalDigest.canonicalBody checked.internalDigest.claim :=
  ⟨checked.inputs.reportPin, checked.internalDigest.bodyRead,
    checked.internalDigest.canonical_preimage.1, checked.internalDigest.digest⟩

/-- The summary derives from the same admitted trajectory as the original
section, service metadata and scoped report used by the ablations. -/
theorem Checked.original_section_summary {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) :
    SectionSummary.published? producer.target selected checked.envelope.fields =
        some checked.sectionSummary.published ∧
      producer.trajectory = some checked.inputs.trajectory ∧ checked.inputs.trajectory.passes = true ∧
      SectionSummary.summarize checked.inputs.trajectory = checked.sectionSummary.published := by
  refine ⟨?_, checked.inputs.trajectoryRead, checked.inputs.trajectoryPasses, checked.sectionSummary.correspondence⟩
  simpa [Fields.decodeBytes, checked.envelope.parsed, checked.envelope.bound] using checked.sectionSummary.reportRead

/-- Every displayed position and exact value agrees with the corresponding
original section, chart, weights and prior, independent of object member order. -/
theorem Checked.original_positions {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) :
    PublishedPositions.published? checked.envelope.fields = some checked.positions.published ∧
      PublishedPositions.originalRows? checked.inputs.ablation producer.producer.domain checked.inputs.windows
        producer.observed.positions = some checked.positions.reconstructed ∧
      checked.positions.published.Perm checked.positions.reconstructed := by
  refine ⟨?_, checked.positions.originalRowsRead, checked.positions.sameRows⟩
  simpa [Fields.decodeBytes, checked.envelope.parsed, checked.envelope.bound] using checked.positions.reportRead

/-- The selected original yields one independently feasible optimum and the
registered paired outcome for both prior objectives. -/
theorem Checked.verified {hash selected request sectionRaw service limits}
    {producer : CheckedSection hash selected request sectionRaw service limits} {original : Originals}
    (checked : Checked producer original) :
    ProjectionVerified checked.independent.rows ∧ checked.priors.Verified := by
  refine ⟨checked.independent.optimal.2, ?_⟩
  cases checked.priors with
  | feasible constrained priorOnly => exact ⟨constrained.optimal.2, priorOnly.optimal.2⟩
  | infeasible contradiction => exact contradiction.infeasible

#print axioms Checked.original_report
#print axioms Checked.internal_result_digest
#print axioms Checked.original_section_summary
#print axioms Checked.original_positions
#print axioms Checked.verified

end GeoLean.OneStrata.R03.PriorReport
