import GeoLean.Statistics.InferenceTarget
import GeoLean.Statistics.StatisticalProgramMeaning

/-! Complete, aligned study pooling under one declared dependence law. -/
namespace GeoLean.Statistics.MetaAnalysisTarget

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request Alignment)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

structure Affine where
  coefficient : ℚ
  offset : ℚ
  deriving DecidableEq

def Affine.apply (mapping : Affine) (value : ℝ) : ℝ :=
  (mapping.coefficient : ℝ) * value + (mapping.offset : ℝ)

def Affine.image (mapping : Affine) (band : Band) : Band :=
  let a := mapping.coefficient * band.lower + mapping.offset
  let b := mapping.coefficient * band.upper + mapping.offset
  ⟨min a b, max a b⟩

theorem Affine.image_contains (mapping : Affine) (band : Band) (value : ℝ)
    (contained : band.Contains value) : (mapping.image band).Contains (mapping.apply value) := by
  simp only [Band.Contains, Affine.image, Affine.apply, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_mul]
  rcases le_or_gt (0 : ℝ) (mapping.coefficient : ℝ) with sign | sign
  · have lower := add_le_add_right (mul_le_mul_of_nonneg_left contained.1 sign) (mapping.offset : ℝ)
    have upper := add_le_add_right (mul_le_mul_of_nonneg_left contained.2 sign) (mapping.offset : ℝ)
    exact ⟨(min_le_left _ _).trans lower, upper.trans (le_max_right _ _)⟩
  · have lower := add_le_add_right (mul_le_mul_of_nonpos_left contained.2 sign.le) (mapping.offset : ℝ)
    have upper := add_le_add_right (mul_le_mul_of_nonpos_left contained.1 sign.le) (mapping.offset : ℝ)
    exact ⟨(min_le_right _ _).trans lower, upper.trans (le_max_left _ _)⟩

structure Study where
  original : SourceIndex
  estimand : SourceIndex
  genealogy : SourceIndex
  alignmentOriginal : SourceIndex
  alignment : Affine
  weight : ℚ
  fallback : Band
  deriving DecidableEq

def Study.Aligned (study : Study) (selected : Request) : Alignment → Prop
  | .commonTarget warrant =>
    study.alignmentOriginal = warrant ∧ study.estimand = selected.estimand ∧ study.alignment = ⟨1, 0⟩
  | .transported map => study.alignmentOriginal = map

instance (study : Study) (selected : Request) (alignment : Alignment) :
    Decidable (study.Aligned selected alignment) := by
  cases alignment <;> unfold Study.Aligned <;> infer_instance

structure Plan (selected : Request) where
  rosterOriginal : SourceIndex
  dependenceLaw : SourceIndex
  alignment : Alignment
  exact_target : selected.target = .metaAnalysis rosterOriginal dependenceLaw alignment
  studies : List Study
  nonempty : studies ≠ []
  unique : (studies.map Study.original).Nodup
  justified : ∀ study ∈ studies, study.Aligned selected alignment ∧ 0 ≤ study.weight ∧ study.fallback.Ordered
  normalized : (studies.map Study.weight).sum = 1

inductive Finding where
  | observed (original : SourceIndex) (band : Band) (event : SourceIndex)
  | missing
  deriving DecidableEq

structure Row where
  study : Study
  finding : Finding
  deriving DecidableEq

def Row.rawBand (row : Row) : Band :=
  match row.finding with
  | .observed _ band _ => band
  | .missing => row.study.fallback

def Row.threat (row : Row) : Option SourceIndex :=
  match row.finding with
  | .observed _ _ event => some event
  | .missing => none

def Row.alignedBand (row : Row) : Band := row.study.alignment.image row.rawBand

structure Report {selected : Request} (plan : Plan selected) where
  rows : List Row
  retained : rows.map Row.study = plan.studies
  ordered : ∀ row ∈ rows, row.rawBand.Ordered

variable {selected : Request} {plan : Plan selected}

def Report.pooledBand (report : Report plan) : Band :=
  ⟨(report.rows.map fun row => row.study.weight * row.alignedBand.lower).sum,
    (report.rows.map fun row => row.study.weight * row.alignedBand.upper).sum⟩

def Report.pooledValue (report : Report plan) (studyValue : Study → ℝ) : ℝ :=
  (report.rows.map fun row => (row.study.weight : ℝ) * row.study.alignment.apply (studyValue row.study)).sum

theorem Report.keeps_total_weight (report : Report plan) :
    (report.rows.map (fun row => row.study.weight)).sum = 1 := by
  rw [← plan.normalized, ← report.retained, List.map_map]
  rfl

theorem Report.encloses_aligned_target (report : Report plan) (studyValue : Study → ℝ)
    (enclosed : ∀ row ∈ report.rows, row.rawBand.Contains (studyValue row.study)) :
    report.pooledBand.Contains (report.pooledValue studyValue) := by
  apply StatisticalProgram.weighted_sum_enclosure report.rows (fun row => row.study.weight) Row.alignedBand
  intro row member
  have retained : row.study ∈ plan.studies := by
    rw [← report.retained]
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  exact ⟨(plan.justified row.study retained).2.1, row.study.alignment.image_contains row.rawBand _
    (enclosed row member)⟩

theorem Row.missing_retains_fallback (row : Row) (missing : row.finding = .missing) :
    row.rawBand = row.study.fallback ∧ row.threat = none := by
  simp [Row.rawBand, Row.threat, missing]

/-- Each row uses its exact registered threat. Shared threats are charged once
by the risk calculus on a single joint law, even when several studies use them. -/
structure Interpretation (Ω : Type*) [MeasurableSpace Ω] (report : Report plan)
    (risk : DependentRiskSource.Declaration) where
  exact_law : risk.law = plan.dependenceLaw
  exact_uses : risk.uses = report.rows.filterMap Row.threat
  law : DependentRiskSource.Interpretation (Ω := Ω) risk
  studyValue : Study → Ω → ℝ
  target : Ω → ℝ
  aligned_target : ∀ world, target world = report.pooledValue (fun study => studyValue study world)
  enclosure : ∀ row ∈ report.rows, ∀ world,
    (∀ event, row.threat = some event → world ∉ law.event event) →
      row.rawBand.Contains (studyValue row.study world)

theorem Interpretation.conditional_pooled_failure {Ω : Type*} [MeasurableSpace Ω]
    {report : Report plan} {risk : DependentRiskSource.Declaration}
    (meaning : Interpretation Ω report risk) (validRisk : risk.Valid) :
    Risk.Bound meaning.law.law {world | ¬ report.pooledBand.Contains (meaning.target world)} (risk.total : ℝ) := by
  letI := meaning.law.probability
  have within : {world | ¬ report.pooledBand.Contains (meaning.target world)} ⊆
      DependentRiskSource.eventUnion meaning.law.event risk.uses := by
    intro world misses
    by_contra outside
    apply misses
    rw [meaning.aligned_target]
    apply report.encloses_aligned_target
    intro row retained
    apply meaning.enclosure row retained
    intro original exactEvent happens
    have enrolled : original ∈ risk.uses := by
      rw [meaning.exact_uses]
      exact List.mem_filterMap.mpr ⟨row, retained, exactEvent⟩
    exact outside ⟨original, enrolled, happens⟩
  exact ⟨(measureReal_mono within).trans (risk.dependent_union validRisk meaning.law).bound⟩

#print axioms Affine.image_contains
#print axioms Report.keeps_total_weight
#print axioms Report.encloses_aligned_target
#print axioms Row.missing_retains_fallback
#print axioms Interpretation.conditional_pooled_failure

end GeoLean.Statistics.MetaAnalysisTarget
