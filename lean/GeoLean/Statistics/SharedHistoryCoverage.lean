import Mathlib.Probability.Distributions.Uniform
import GeoLean.Statistics.BoundedIIDSource
import GeoLean.RecordedRun.ConfirmationWords

/-! The four outputs use the same word in each trial. The probability space is
the product over trial indices only. Failure masks may depend on the entire
word sequence, since all registered slots contribute to interval arithmetic. -/
namespace GeoLean.Statistics.SharedHistoryCoverage
open scoped BigOperators
open Set MeasureTheory ProbabilityTheory
open GeoLean.Wire

def grid : ℕ := 2 ^ 64

abbrev Word := Fin grid

local instance : Nonempty Word := ⟨⟨0, by decide⟩⟩

noncomputable def wordLaw : Measure Word :=
  (PMF.uniformOfFintype Word).toMeasure

instance wordLaw_probability : IsProbabilityMeasure wordLaw := by
  unfold wordLaw
  infer_instance

noncomputable def law (n : ℕ) : Measure (Fin n → Word) :=
  Measure.pi (fun _ : Fin n => wordLaw)

instance law_probability (n : ℕ) : IsProbabilityMeasure (law n) := by
  unfold law
  infer_instance

def hit (cut : ℕ) (w : Word) : ℝ :=
  if w.val < cut then 1 else 0

theorem hit_probability (cut : ℕ) (limit : cut ≤ grid) :
    ∫ w, hit cut w ∂wordLaw = (cut : ℝ) / (grid : ℝ) := by
  let marked : Set Word := {w | w.val < cut}
  have measurable : MeasurableSet marked := (Set.toFinite marked).measurableSet
  have indicator : hit cut = marked.indicator (fun _ => (1 : ℝ)) := by
    funext w
    simp [hit, marked, Set.indicator]
  rw [indicator, integral_indicator_const 1 measurable, smul_eq_mul, mul_one]
  have cardinal : Fintype.card marked = cut := Fintype.card_fin_lt_of_le limit
  simp only [Measure.real_def, wordLaw, PMF.toMeasure_uniformOfFintype_apply marked measurable,
    cardinal, Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_natCast]

def hitAt (n cut : ℕ) (i : Fin n) (words : Fin n → Word) : ℝ :=
  hit cut (words i)

theorem hit_tail (p : BoundedIID.Parameters) (valid : BoundedIID.Valid p)
    (cut : ℕ) (limit : cut ≤ grid)
    (support : p.lower = 0 ∧ p.upper = 1) :
    (law p.count).real {words |
      (p.samplingRadius : ℝ) <
        |(∑ i, hitAt p.count cut i words) / (p.count : ℝ) - (cut : ℝ)/(grid : ℝ)|} ≤
      (p.risk : ℝ) := by
  have exp := BoundedIID.exponential_witness_sound p valid
  obtain ⟨count, _, _, radius, risk, _, _, _, _⟩ := valid
  have radiusReal : 0 ≤ (p.samplingRadius : ℝ) := by exact_mod_cast radius
  have riskReal : 0 < (p.risk : ℝ) := by exact_mod_cast risk
  have measured : Measurable (hit cut) := measurable_of_finite _
  have independent : iIndepFun (hitAt p.count cut) (law p.count) :=
    iIndepFun_pi (μ := fun _ : Fin p.count => wordLaw) (X := fun _ => hit cut)
      (fun _ => measured.aemeasurable)
  have bounded (i : Fin p.count) (words : Fin p.count → Word) :
      hitAt p.count cut i words ∈ Icc (0 : ℝ) 1 := by
    by_cases inside : (words i).val < cut <;> simp [hitAt, hit, inside]
  have means (i : Fin p.count) :
      ∫ words, hitAt p.count cut i words ∂law p.count = (cut : ℝ) / (grid : ℝ) := by
    have mapped : (law p.count).map (fun words => words i) = wordLaw :=
      (measurePreserving_eval (fun _ : Fin p.count => wordLaw) i).map_eq
    have pull := integral_map (μ := law p.count) (measurable_pi_apply i).aemeasurable
      measured.aestronglyMeasurable
    rw [mapped, hit_probability cut limit] at pull
    exact pull.symm
  have bound := GeoLean.Analysis.bounded_mean_tail (law p.count) p.count count (hitAt p.count cut)
    0 1 ((cut : ℝ)/(grid : ℝ)) p.samplingRadius (by norm_num) radiusReal independent
    (fun i => (measured.comp (measurable_pi_apply i)).aemeasurable)
    (fun i => Filter.Eventually.of_forall (bounded i)) means
  have witness : 2 / (p.risk : ℝ) ≤ Real.exp (2 * p.count * (p.samplingRadius : ℝ)^2) := by
    simpa [support.1, support.2] using exp
  have tail := GeoLean.Analysis.exponential_tail_from_lower _ _ riskReal witness
  have simple : (law p.count).real {words |
      (p.samplingRadius : ℝ) <
        |(∑ i, hitAt p.count cut i words) / (p.count : ℝ) - (cut : ℝ)/(grid : ℝ)|} ≤
      2 * Real.exp (-(2 * p.count * (p.samplingRadius : ℝ)^2)) := by
    simpa only [sub_zero, one_pow, div_one, neg_mul] using bound
  exact simple.trans tail

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Band.midpoint (b : Band) : ℚ := (b.lower + b.upper)/2

def Band.Compatible (b : Band) (error : ℚ) : Prop :=
  0 ≤ b.lower ∧ b.lower ≤ b.upper ∧ b.upper ≤ 1 ∧ b.upper - b.lower ≤ 2 * error

instance (b : Band) (error : ℚ) : Decidable (b.Compatible error) := by
  unfold Band.Compatible
  infer_instance

def Band.Contains (b : Band) (x : ℝ) : Prop := (b.lower : ℝ) ≤ x ∧ x ≤ (b.upper : ℝ)

theorem midpoint_bounds {b : Band} {error : ℚ} {x : ℝ}
    (compatible : b.Compatible error) (contained : b.Contains x) :
    x ∈ Icc (0 : ℝ) 1 ∧
      (b.midpoint : ℝ) - (error : ℝ) ≤ x ∧ x ≤ (b.midpoint : ℝ) + (error : ℝ) := by
  obtain ⟨lower, _, upper, width⟩ := compatible
  have h₁ : 0 ≤ (b.lower : ℝ) := by exact_mod_cast lower
  have h₂ : (b.upper : ℝ) ≤ 1 := by exact_mod_cast upper
  have h₃ : (b.upper : ℝ) - (b.lower : ℝ) ≤ 2 * (error : ℝ) := by exact_mod_cast width
  obtain ⟨lo,hi⟩ := contained
  refine ⟨⟨h₁.trans lo, hi.trans h₂⟩, ?_⟩
  simp only [Band.midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  constructor <;> linarith

abbrev Target := Fin 4

structure Design where
  params : BoundedIID.Parameters
  cut : ℕ
  posterior : Band
  transport : ℚ
  radius : ℚ
  first : Target → Band
  second : Target → Band

def Design.gridProbability (d : Design) : ℚ := (d.cut : ℚ) / (grid : ℚ)

def Design.Valid (d : Design) : Prop :=
  BoundedIID.Valid d.params ∧ d.params.lower = 0 ∧ d.params.upper = 1 ∧ d.cut ≤ grid ∧
  d.gridProbability - d.transport ≤ d.posterior.lower ∧
  d.posterior.upper ≤ d.gridProbability + d.transport ∧
  d.params.totalRadius + d.transport ≤ d.radius ∧
  ∀ j, (d.first j).Compatible d.params.numericalError ∧ (d.second j).Compatible d.params.numericalError

instance (d : Design) : Decidable d.Valid := by
  unfold Design.Valid
  infer_instance

def mix (weight a b : ℝ) : ℝ := b + weight * (a-b)

def component (cut : ℕ) (w : Word) (a b : ℝ) : ℝ :=
  if w.val < cut then a else b

lemma component_mean (n cut : ℕ) (hn : 0 < n) (words : Fin n → Word) (a b : ℝ) :
    (∑ i, component cut (words i) a b) / (n : ℝ) =
      mix ((∑ i, hitAt n cut i words) / (n : ℝ)) a b := by
  have point (i : Fin n) :
      component cut (words i) a b = b + hitAt n cut i words * (a-b) := by
    by_cases inside : (words i).val < cut <;> simp [component, hitAt, hit, inside]
  simp_rw [point]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  simp only [mix, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have nonzero : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  field_simp [nonzero]

abbrev Words (d : Design) := Fin d.params.count → Word

def lower (d : Design) (j : Target) (word : Word) (kept : Bool) : ℝ :=
  if kept then component d.cut word (d.first j).midpoint (d.second j).midpoint else 0

def upper (d : Design) (j : Target) (word : Word) (kept : Bool) : ℝ :=
  if kept then component d.cut word (d.first j).midpoint (d.second j).midpoint else 1

def Covers (d : Design) (retain : Words d → Fin d.params.count → Bool)
    (words : Words d) (j : Target) (trueMean : ℝ) : Prop :=
  (∑ i, lower d j (words i) (retain words i)) / (d.params.count : ℝ) - (d.radius : ℝ) ≤ trueMean ∧
    trueMean ≤ (∑ i, upper d j (words i) (retain words i)) / (d.params.count : ℝ) + (d.radius : ℝ)

/-- Every target is covered on the same good history-count event. The
transport error is a shift of the mean, while the midpoint error applies to
individual successful records. A failed record encloses the full unit range. -/
theorem coverage (d : Design) (valid : d.Valid)
    (weight : ℝ) (a b : Target → ℝ)
    (posterior : d.posterior.Contains weight)
    (contained : ∀ j, (d.first j).Contains (a j) ∧ (d.second j).Contains (b j))
    (retain : Words d → Fin d.params.count → Bool) :
    (law d.params.count).real {words | ∃ j, ¬ Covers d retain words j (mix weight (a j) (b j))} ≤
      (d.params.risk : ℝ) := by
  obtain ⟨parameters, lo, hi, threshold, left, right, radius, bands⟩ := valid
  have count := parameters.1
  have tail := hit_tail d.params parameters d.cut threshold ⟨lo, hi⟩
  unfold Design.gridProbability at left right
  have leftReal : (d.cut : ℝ)/(grid : ℝ) - (d.transport : ℝ) ≤ (d.posterior.lower : ℝ) := by
    have cast : (((d.cut : ℚ) / (grid : ℚ) - d.transport : ℚ) : ℝ) ≤ (d.posterior.lower : ℝ) := by
      exact_mod_cast left
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast] using cast
  have rightReal : (d.posterior.upper : ℝ) ≤ (d.cut : ℝ)/(grid : ℝ) + (d.transport : ℝ) := by
    have cast : (d.posterior.upper : ℝ) ≤ (((d.cut : ℚ) / (grid : ℚ) + d.transport : ℚ) : ℝ) := by
      exact_mod_cast right
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast] using cast
  have radiusReal : (d.params.totalRadius : ℝ) + (d.transport : ℝ) ≤ (d.radius : ℝ) := by
    exact_mod_cast radius
  obtain ⟨_, _, numericalBound, _, _, _, allocatedBound, _, _⟩ := parameters
  have allocated : (d.params.samplingRadius : ℝ) + (d.params.numericalError : ℝ) ≤
      (d.params.totalRadius : ℝ) := by exact_mod_cast allocatedBound
  have numerical : 0 ≤ (d.params.numericalError : ℝ) := by exact_mod_cast numericalBound
  apply (measureReal_mono ?_).trans tail
  rintro words ⟨j, failure⟩
  change (d.params.samplingRadius : ℝ) <
    |(∑ i, hitAt d.params.count d.cut i words) / (d.params.count : ℝ) - (d.cut : ℝ)/(grid : ℝ)|
  by_contra! good
  apply failure
  let frequency := (∑ i, hitAt d.params.count d.cut i words) / (d.params.count : ℝ)
  let gridWeight := (d.cut : ℝ)/(grid : ℝ)
  have delta : |frequency - weight| ≤ (d.params.samplingRadius : ℝ) + (d.transport : ℝ) := by
    have shift : |gridWeight - weight| ≤ (d.transport : ℝ) := by
      obtain ⟨weightLow, weightHigh⟩ := posterior
      apply abs_le.mpr
      dsimp [gridWeight]
      constructor <;> linarith
    calc
      |frequency - weight| = |(frequency - gridWeight) + (gridWeight - weight)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add good shift)
  have firstBand := midpoint_bounds (bands j).1 (contained j).1
  have secondBand := midpoint_bounds (bands j).2 (contained j).2
  have spread : |a j - b j| ≤ 1 := abs_le.mpr ⟨by linarith [firstBand.1.1, secondBand.1.2],
    by linarith [firstBand.1.2, secondBand.1.1]⟩
  have between : |mix frequency (a j) (b j) - mix weight (a j) (b j)| ≤
      (d.params.samplingRadius : ℝ) + (d.transport : ℝ) := by
    rw [show mix frequency (a j) (b j) - mix weight (a j) (b j) =
        (frequency - weight) * (a j - b j) by unfold mix; ring, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) spread).trans delta
  have record (i : Fin d.params.count) :
      lower d j (words i) (retain words i) - (d.params.numericalError : ℝ) ≤
        component d.cut (words i) (a j) (b j) ∧
      component d.cut (words i) (a j) (b j) ≤
        upper d j (words i) (retain words i) + (d.params.numericalError : ℝ) := by
    cases present : retain words i <;> by_cases hit : (words i).val < d.cut <;>
      simp [lower, upper, component, hit]
    all_goals first
      | exact firstBand.2
      | exact secondBand.2
      | exact ⟨by linarith [firstBand.1.1], by linarith [firstBand.1.2]⟩
      | exact ⟨by linarith [secondBand.1.1], by linarith [secondBand.1.2]⟩
  have countReal : (0 : ℝ) < d.params.count := by exact_mod_cast count
  have enclosed := GeoLean.Analysis.mean_enclosure
    (fun i => lower d j (words i) (retain words i) - (d.params.numericalError : ℝ))
    (fun i => component d.cut (words i) (a j) (b j))
    (fun i => upper d j (words i) (retain words i) + (d.params.numericalError : ℝ))
    d.params.count countReal.le record
  rw [component_mean _ _ count] at enclosed
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, sub_div, add_div,
    mul_div_cancel_left₀ _ countReal.ne'] at enclosed
  obtain ⟨meanLo,meanHi⟩ := abs_le.mp between
  unfold Covers
  change (∑ i, lower d j (words i) (retain words i)) / (d.params.count : ℝ) - (d.radius : ℝ)
      ≤ mix weight (a j) (b j) ∧
    mix weight (a j) (b j) ≤
      (∑ i, upper d j (words i) (retain words i)) / (d.params.count : ℝ) + (d.radius : ℝ)
  change _ ≤ mix frequency (a j) (b j) ∧ mix frequency (a j) (b j) ≤ _ at enclosed
  constructor <;> linarith [enclosed.1, enclosed.2]

theorem simultaneous (d : Design) (valid : d.Valid)
    (weight : ℝ) (a b : Target → ℝ)
    (posterior : d.posterior.Contains weight)
    (contained : ∀ j, (d.first j).Contains (a j) ∧ (d.second j).Contains (b j))
    (retain : Words d → Fin d.params.count → Bool) :
    1 - (d.params.risk : ℝ) ≤
      (law d.params.count).real {words | ∀ j, Covers d retain words j (mix weight (a j) (b j))} := by
  classical
  let bad : Set (Words d) := {words | ∃ j, ¬ Covers d retain words j (mix weight (a j) (b j))}
  have bound : (law d.params.count).real bad ≤ (d.params.risk : ℝ) :=
    coverage d valid weight a b posterior contained retain
  have good : {words | ∀ j, Covers d retain words j (mix weight (a j) (b j))} = badᶜ := by
    ext words
    simp [bad]
  rw [good, measureReal_compl (Set.toFinite bad).measurableSet, measureReal_univ_eq_one]
  linarith

private def hexDigit (byte : UInt8) : Option ℕ :=
  let n := byte.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def decodeWord (encoded : String) : Option ℕ := do
  let bytes := encoded.toUTF8.data.toList
  guard (bytes.length = 16)
  bytes.foldlM (fun value byte => do
    return 16 * value + (← hexDigit byte)) 0

section ConfirmationArchive

private def confirmationTargets : List String :=
  ["diffusion_qoi", "reservoir_slow", "reservoir_fast", "history_posterior_probability"]

private def sampleKeys : List String :=
  ["record_id", "archive_identity", "specimen_identity", "exposure_id", "source_observation_id",
    "campaign_id", "origin"]

private def outcomeKeys : List String :=
  sampleKeys ++ ["partition", "status", "diagnostic", "values", "encoding_digest", "history_draw"]

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def member? (key : String) : Value → Option Value
  | .object fields => Fields.field? fields key
  | _ => none

private def fieldRational? (value : Value) (name : String) : Option ℚ :=
  member? name value >>= Fields.rational? 4096

private def band? (value : Value) : Option Band := do
  return ⟨← fieldRational? value "lower", ← fieldRational? value "upper"⟩

structure FittedDesign where
  first : String
  second : String
  design : Design

/-- Read the actual branch midpoints and their enclosures even if no
successful confirmation slot selected one of the two branches. -/
def decodeFittedDesign (procedure : Value) : Option FittedDesign := do
  let params ← member? "diffusion_qoi" (← member? "bounded_iid" procedure) >>= BoundedIIDSource.decodePacket
  let law ← member? "law" procedure
  let projection ← member? "posterior_projection" law
  let some [first, second] := Fields.array? text? (← member? "history_order" projection) | none
  guard (!first.isEmpty ∧ !second.isEmpty ∧ first ≠ second)
  let probabilities ← Fields.object? [first, second] (← member? "posterior_probability_enclosures" projection)
  let posterior ← Fields.field? probabilities first >>= band?
  let complement ← Fields.field? probabilities second >>= band?
  guard (0 ≤ posterior.lower ∧ posterior.lower ≤ posterior.upper ∧ posterior.upper ≤ 1 ∧
    complement.lower = 1 - posterior.upper ∧ complement.upper = 1 - posterior.lower)
  let sampler ← member? "sampler" projection
  let cut ← member? "first_history_bucket_count" sampler >>= text? >>= String.toNat?
  let transport ← fieldRational? projection "absolute_expectation_transport_limit"
  let measuredTransport ← fieldRational? projection "absolute_expectation_transport_upper"
  let perDraw ← fieldRational? projection "per_draw_reservoir_error_limit"
  let gridWeight := (cut : ℚ) / (grid : ℚ)
  guard (measuredTransport = max (gridWeight - posterior.lower) (posterior.upper - gridWeight) ∧
    measuredTransport ≤ transport ∧ perDraw = params.numericalError)
  let diffusion ← fieldRational? (← member? "diffusion_projection" law) "exact_mean_at_all_times"
  let enclosure ← member? "terminal_enclosures" projection
  let branch := fun history indicator => do
    let terminal ← member? history enclosure
    let slow ← member? "reservoir_slow" terminal >>= band?
    let fast ← member? "reservoir_fast" terminal >>= band?
    return ![(⟨diffusion, diffusion⟩ : Band), slow, fast, ⟨indicator, indicator⟩]
  return ⟨first, second, ⟨params, cut, posterior, transport, params.totalRadius + transport,
    ← branch first 1, ← branch second 0⟩⟩

private def sampleIdentity (fields : List (String × Value)) : Option (List String) :=
  sampleKeys.mapM fun key => do
    let text ← Fields.field? fields key >>= text?
    guard (text ≠ "")
    return text

private def fittedLawForProcedure : String → Option String
  | "scicert-e2e-controlled-statistical-procedure/0.3" =>
      some "scicert-e2e-controlled-statistical-law/0.3"
  | "scicert-e2e-controlled-statistical-procedure/0.4" =>
      some "scicert-e2e-controlled-statistical-law/0.4"
  | "scicert-e2e-controlled-statistical-procedure/0.5" =>
      some "scicert-e2e-controlled-statistical-law/0.5"
  | _ => none

private def frozenConfirmationPolicy (d : Design) (execution procedure : Value) : Option Unit := do
  let statistics ← member? "statistics" execution
  let sampleSize ← member? "sample_size" statistics
  Fields.literal? "FIXED_N" (← member? "policy" sampleSize)
  let .bool true ← member? "derived_before_outcomes" sampleSize | none
  let count ← Fields.natural? d.params.count (← member? "N" sampleSize)
  guard (count = d.params.count)
  let stopping ← member? "stopping" statistics
  Fields.literal? "UNSUPPORTED_WITHOUT_SEPARATE_PROTOCOL_AND_RISK_ALLOCATION"
    (← member? "optional_stopping" stopping)
  Fields.literal? "INVALIDATE_CONFIRMATION" (← member? "changes_after_confirmation" stopping)
  Fields.literal?
    ("Execute all predeclared candidates, all N=" ++ toString count ++
      " draws per target and all 20 diagnostic campaigns; no early success, early failure, retries for new credit or outcome-based selection.")
    (← member? "rule" stopping)
  let selection ← member? "selection" (← member? "premises" procedure)
  Fields.literal? "all-predeclared-candidates-and-targets-no-outcome-selection/v1" (← member? "scope" selection)
  let risk ← member? "allocated_risk" selection >>= Fields.rational? 4096
  guard (risk = 0)

/-- Replace one existing string through the decoded original document. Failure
to find the requested field is distinct from rejection of the changed input. -/
def replaceConfirmationPolicyText (value : Value) (path : List String) (replacement : String) : Option Value :=
  match path with
  | [] =>
    match value with
    | .string _ => some (.string replacement)
    | _ => none
  | key :: rest => do
    let .object fields := value | none
    let original ← Fields.field? fields key
    let changed ← replaceConfirmationPolicyText original rest replacement
    return .object (fields.map fun (name, entry) => if name = key then (name, changed) else (name, entry))

/-- Replace one text field of a decoded confirmation row. A missing row or
field is different from a changed row that fails the confirmation check. -/
def replaceConfirmationRecordText (block : Value) (row : Nat)
    (path : List String) (replacement : String) : Option Value := do
  let .array records := block | none
  let original ← records[row]?
  let changed ← replaceConfirmationPolicyText original path replacement
  return .array (records.set row changed)

private def frozenConfirmationRoster (d : Design) (first second : String)
    (execution procedure : Value) : Option (List (List String)) := do
  let fields ← Fields.object? ["format", "protocol_sha256", "fixed_N", "targets", "law",
    "sample_identities", "exposure_identities", "bounded_iid", "exposure", "premises"] procedure
  let protocol ← member? "digest" (← member? "identity" execution) >>= text?
  Fields.literal? protocol (← Fields.field? fields "protocol_sha256")
  let lawFormat ← (Fields.field? fields "format" >>= text?) >>= fittedLawForProcedure
  let count ← Fields.natural? d.params.count (← Fields.field? fields "fixed_N")
  guard (count = d.params.count)
  frozenConfirmationPolicy d execution procedure
  let candidates ← Fields.array? (fun value => member? "history_id" value >>= text?)
    (← member? "candidates" execution)
  guard (candidates = [first, second])
  let targets ← Fields.array? text? (← Fields.field? fields "targets")
  guard (targets = confirmationTargets)
  let packets ← Fields.object? confirmationTargets (← Fields.field? fields "bounded_iid")
  for target in confirmationTargets do
    let params ← Fields.field? packets target >>= BoundedIIDSource.decodePacket
    guard (params = d.params)
  let law ← Fields.field? fields "law"
  Fields.literal? lawFormat (← member? "format" law)
  Fields.literal? protocol (← member? "protocol_sha256" law)
  Fields.literal? "fitted-two-history-uniform-grid-pushforward/v1" (← member? "kind" law)
  let projection ← member? "posterior_projection" law
  let histories ← Fields.array? text? (← member? "history_order" projection)
  guard (histories = [first, second])
  let sampler ← member? "sampler" projection
  Fields.literal? "independent-uniform-u64-per-registered-record/v1" (← member? "law" sampler)
  Fields.literal? "eight-byte-big-endian-lowercase-hex" (← member? "encoding" sampler)
  let cut ← member? "first_history_bucket_count" sampler >>= text?
  guard (cut.toNat? = some d.cut)
  let gridProbability ← member? "first_history_probability" sampler >>= Fields.rational? 4096
  guard (gridProbability = d.gridProbability)
  let transport ← member? "absolute_expectation_transport_limit" projection >>= Fields.rational? 4096
  guard (transport = d.transport)
  let posterior ← member? first (← member? "posterior_probability_enclosures" projection)
  let lo ← member? "lower" posterior >>= Fields.rational? 4096
  let hi ← member? "upper" posterior >>= Fields.rational? 4096
  guard (lo = d.posterior.lower ∧ hi = d.posterior.upper)
  let partitions ← Fields.object? ["fit", "calibration", "confirmation"]
    (← Fields.field? fields "sample_identities")
  let registered ← member? "confirmation" (← member? "partitions" execution)
  let sources ← Fields.array? text? (← member? "observation_ids" registered)
  let campaigns ← Fields.array? text? (← member? "campaign_ids" registered)
  let roster ← Fields.array? (fun value => do
    let sample ← Fields.object? sampleKeys value
    Fields.literal? "controlled-fixed-n-draw" (← Fields.field? sample "origin")
    let source ← Fields.field? sample "source_observation_id" >>= text?
    let campaign ← Fields.field? sample "campaign_id" >>= text?
    guard (source ∈ sources ∧ campaign ∈ campaigns)
    sampleIdentity sample) (← Fields.field? partitions "confirmation")
  guard (roster.length = count)
  return roster

/-- All successful and failed rows must have the seven frozen identity fields
in the declared order. This is independent of the reported target values. -/
def registeredConfirmationSlots (d : Design) (first second : String)
    (execution procedure : Value) (blocks : List Value) : Option Unit := do
  let roster ← frozenConfirmationRoster d first second execution procedure
  let checked ← blocks.mapM (Fields.array? fun value => do
    let row ← Fields.object? outcomeKeys value
    Fields.literal? "confirmation" (← Fields.field? row "partition")
    sampleIdentity row)
  guard (checked.flatten = roster)

private def confirmationDraw (d : Design) (first second : String)
    (value : Value) : Option (String × Bool) := do
  let fields ← Fields.object? ["uniform_u64_be", "history_id"] value
  let .string encoded ← Fields.field? fields "uniform_u64_be" | none
  let word ← decodeWord encoded
  guard (word < grid)
  let isFirst := decide (word < d.cut)
  Fields.literal? (if isFirst then first else second) (← Fields.field? fields "history_id")
  return (encoded, isFirst)

private def confirmationValues (bands : Target → Band) (value : Value) : Option Unit := do
  let fields ← Fields.object? confirmationTargets value
  let read (key : String) := Fields.field? fields key >>= Fields.rational? 4096
  guard ((← read "diffusion_qoi") = (bands 0).midpoint)
  guard ((← read "reservoir_slow") = (bands 1).midpoint)
  guard ((← read "reservoir_fast") = (bands 2).midpoint)
  guard ((← read "history_posterior_probability") = (bands 3).midpoint)

/-- A retained word determines all four reported values. A failed slot may
retain a word for custody, but always contributes the full support band. -/
def confirmationRecord (d : Design) (first second : String)
    (value : Value) : Option (Option String) := do
  let fields ← Fields.object? outcomeKeys value
  Fields.literal? "confirmation" (← Fields.field? fields "partition")
  let .string status ← Fields.field? fields "status" | none
  let diagnostic ← Fields.field? fields "diagnostic"
  let values ← Fields.field? fields "values"
  let draw ← Fields.field? fields "history_draw"
  if status = "COMPLETED" then
    let .null := diagnostic | none
    let (encoded, isFirst) ← confirmationDraw d first second draw
    confirmationValues (if isFirst then d.first else d.second) values
    return some encoded
  else
    guard (status = "FAILED" ∨ status = "ABORTED")
    let .null := values | none
    let .string reason := diagnostic | none
    guard (reason ≠ "")
    match draw with
    | .null => return none
    | other =>
      let _ ← confirmationDraw d first second other
      return none

def confirmationBlock (d : Design) (first second : String) : Value → Option (List (Option String)) :=
  Fields.array? (confirmationRecord d first second)

theorem confirmationBlocks_decoded {d : Design} {first second : String}
    {blocks : List Value} {traces : List (List (Option String))}
    (checked : List.Forall₂ (fun block trace => confirmationBlock d first second block = some trace)
      blocks traces) :
    blocks.mapM (confirmationBlock d first second) = some traces := by
  induction checked with
  | nil => rfl
  | cons head _ ih => simp [List.mapM_cons, head, ih]

/-- Preserve every slot in its archived order. The outer option denotes
successful validation and each inner option denotes retention. -/
def confirmationTrace (d : Design) (first second : String) (blocks : List Value) :
    Option (List (Option String)) := do
  let traces ← blocks.mapM (confirmationBlock d first second)
  let trace := traces.flatten
  guard (trace.length = d.params.count)
  return trace

end ConfirmationArchive

#print axioms confirmationBlocks_decoded

structure Counts where
  hits : ℕ
  misses : ℕ
  failed : ℕ
  deriving DecidableEq

def Counts.total (c : Counts) : ℕ := c.hits + c.misses + c.failed

/-- Only completed slots carry a modeled word. A failed slot remains in place. -/
def decodeConfirmationWords (trace : List (Option String)) : Option (List (Option Word)) :=
  trace.mapM fun draw => do
    match draw with
    | none => return none
    | some encoded =>
      let word ← decodeWord encoded
      if valid : word < grid then some (some ⟨word, valid⟩) else none

private def slotHit (cut : ℕ) : Option Word → ℕ
  | some word => if word.val < cut then 1 else 0
  | none => 0

private def slotMiss (cut : ℕ) : Option Word → ℕ
  | some word => if ¬ word.val < cut then 1 else 0
  | none => 0

private def slotFailure : Option Word → ℕ
  | some _ => 0
  | none => 1

def countSlots (cut : ℕ) (slots : List (Option Word)) : Counts :=
  ⟨(slots.map (slotHit cut)).sum, (slots.map (slotMiss cut)).sum, (slots.map slotFailure).sum⟩

/-- Count only success words. Each failed slot supplies a full support band. -/
def countWords (cut : ℕ) (trace : List (Option String)) : Option Counts :=
  (decodeConfirmationWords trace).map (countSlots cut)

structure Report where
  average : Band
  interval : Band
  deriving DecidableEq

/-- Group identical successful values and the full-support fallback by count. -/
def report (d : Design) (c : Counts) (j : Target) : Report :=
  let sum := (c.hits : ℚ) * (d.first j).midpoint + (c.misses : ℚ) * (d.second j).midpoint
  let avgLo := sum / d.params.count
  let avgHi := (sum + c.failed) / d.params.count
  ⟨⟨avgLo, avgHi⟩, ⟨avgLo - d.radius, avgHi + d.radius⟩⟩

structure PublishedStatistics where
  confirmation : List Report
  risk : ℚ
  coverage : ℚ
  deriving DecidableEq

private def fieldCount? (value : Value) (name : String) (maximum : ℕ) : Option ℕ :=
  member? name value >>= Fields.natural? maximum

def expectedStatistics (d : Design) (counts : Counts) : PublishedStatistics :=
  let risk := 4 * d.params.risk
  ⟨List.ofFn (report d counts), risk, 1 - risk⟩

/-- Read the published fixed-N confirmation quantities and their distinct
risk channels from the original statistical report. -/
private def validatePublishedStatistics (d : Design) (counts : Counts) (execution : Value)
    (procedureDigest : String) (witness : RecordedRun.ConfirmationWords.Replayed) (publication : Value) : Option Unit := do
  let protocol ← member? "digest" (← member? "identity" execution) >>= text?
  Fields.literal? "scicert-e2e-controlled-statistical-result/0.1" (← member? "format" publication)
  Fields.literal? protocol (← member? "protocol_sha256" publication)
  Fields.literal? procedureDigest (← member? "procedure_sha256" publication)
  Fields.literal? "all-four-frozen-confirmation-targets-on-one-controlled-law/v1"
    (← member? "coverage_scope" publication)
  let targets ← Fields.array? text? (← member? "targets" publication)
  let n ← fieldCount? publication "fixed_N" d.params.count
  guard (targets = confirmationTargets ∧ n = d.params.count ∧ counts.total = n)
  let .bool false ← member? "success_conditioning" publication | none
  let .bool false ← member? "independence_assumed" publication | none
  let .bool true ← member? "failure_outcomes_retained" publication | none
  let targetRisks ← Fields.object? confirmationTargets (← member? "target_risks" publication)
  for (_,value) in targetRisks do
    let risk ← Fields.rational? 4096 value
    guard (risk = d.params.risk)
  let channels ← member? "risk_channels" publication
  for name in ["calibration", "selection", "numerical_failure", "execution_failure"] do
    let risk ← fieldRational? channels name
    guard (risk = 0)
  let rules ← member? "risk_accounting" publication
  Fields.literal? "four-target-union-bound/v1" (← member? "rule" rules)
  let sampling ← fieldRational? channels "sampling"
  let deterministic ← fieldRational? channels "numerical_deterministic_error"
  let risk ← fieldRational? channels "total"
  let budget ← fieldRational? (← member? "statistics" execution) "statistical_failure_budget"
  let coverage ← fieldRational? publication "simultaneous_model_conditional_coverage_lower_bound"
  guard (sampling = (expectedStatistics d counts).risk ∧ risk = sampling ∧
    deterministic = d.params.numericalError + d.transport ∧ risk ≤ budget ∧
    0 ≤ coverage ∧ coverage = 1 - risk)
  let rows ← Fields.object? confirmationTargets (← member? "confirmation" (← member? "statistics" publication))
  let first ← witness.outcomes.head?
  let last ← witness.outcomes.getLast?
  for j in (List.ofFn fun j : Target => j) do
    let name ← confirmationTargets[j.val]?
    let row ← Fields.field? rows name
    let rowCount ← fieldCount? row "count" n
    let completed ← fieldCount? row "completed" n
    let failed ← fieldCount? row "failed_or_aborted" n
    guard (rowCount = n ∧ completed = counts.hits + counts.misses ∧ failed = counts.failed)
    Fields.literal? first.record (← member? "record_id_first" row)
    Fields.literal? last.record (← member? "record_id_last" row)
    let lo ← fieldRational? row "mean_lower"
    let hi ← fieldRational? row "mean_upper"
    let lower ← fieldRational? row "lower"
    let upper ← fieldRational? row "upper"
    let radius ← fieldRational? row "radius"
    let width ← fieldRational? row "width"
    let actual : Report := ⟨⟨lo,hi⟩,⟨lower,upper⟩⟩
    guard (actual = report d counts j ∧ radius = d.radius ∧ width = upper - lower)
    let center ← member? "center" row
    if lo = hi then
      guard ((← Fields.rational? 4096 center) = lo)
    else
      match center with
      | .null => pure ()
      | _ => none

def checkPublishedStatistics (d : Design) (counts : Counts) (execution : Value)
    (procedureDigest : String) (witness : RecordedRun.ConfirmationWords.Replayed)
    (publication : Value) : Option PublishedStatistics := do
  validatePublishedStatistics d counts execution procedureDigest witness publication
  return expectedStatistics d counts

theorem checkPublishedStatistics_exact {d counts execution procedureDigest witness publication result}
    (checked : checkPublishedStatistics d counts execution procedureDigest witness publication = some result) :
    result = expectedStatistics d counts := by
  obtain ⟨_, _, returned⟩ := Option.bind_eq_some_iff.mp checked
  exact (Option.some.inj returned).symm

def tally (d : Design) (words : Words d) (retain : Fin d.params.count → Bool) : Counts :=
  ⟨(Finset.univ.filter (fun i => retain i = true ∧ (words i).val < d.cut)).card,
   (Finset.univ.filter (fun i => retain i = true ∧ ¬ (words i).val < d.cut)).card,
   (Finset.univ.filter (fun i => retain i = false)).card⟩

/-- Fill a latent word at a failed slot so the word vector uses the fixed
sample space. Its value is immaterial under the retention mask. -/
def recordedWord (slots : List (Option Word)) {n : ℕ} (size : slots.length = n) (i : Fin n) : Word :=
  (slots.get (Fin.cast size.symm i)).getD ⟨0, by decide⟩

def recordedRetention (slots : List (Option Word)) {n : ℕ} (size : slots.length = n)
    (i : Fin n) : Bool :=
  (slots.get (Fin.cast size.symm i)).isSome

private theorem sum_slots (slots : List (Option Word)) {n : ℕ} (size : slots.length = n)
    (score : Option Word → ℕ) :
    (slots.map score).sum = ∑ i : Fin n, score (slots.get (Fin.cast size.symm i)) := by
  subst n
  exact ((congrArg List.sum (List.ofFn_getElem_eq_map slots score)).symm).trans (Fin.sum_ofFn _)

/-- The checked list of completed and failed slots has exactly the counts
used by the conditional product-law report at its indexed realization. -/
theorem countSlots_tally (d : Design) (slots : List (Option Word))
    (size : slots.length = d.params.count) :
    countSlots d.cut slots = tally d (recordedWord slots size) (recordedRetention slots size) := by
  have hits (i : Fin d.params.count) : slotHit d.cut (slots.get (Fin.cast size.symm i)) =
      (if recordedRetention slots size i = true ∧ (recordedWord slots size i).val < d.cut
        then 1 else 0) := by
    unfold recordedWord recordedRetention
    cases h : slots.get (Fin.cast size.symm i) <;> simp [slotHit]
  have misses (i : Fin d.params.count) : slotMiss d.cut (slots.get (Fin.cast size.symm i)) =
      (if recordedRetention slots size i = true ∧ ¬ (recordedWord slots size i).val < d.cut
        then 1 else 0) := by
    unfold recordedWord recordedRetention
    cases h : slots.get (Fin.cast size.symm i) <;> simp [slotMiss]
  have failures (i : Fin d.params.count) : slotFailure (slots.get (Fin.cast size.symm i)) =
      (if recordedRetention slots size i = false then 1 else 0) := by
    unfold recordedRetention
    cases h : slots.get (Fin.cast size.symm i) <;> simp [slotFailure]
  unfold countSlots tally
  rw [sum_slots slots size (slotHit d.cut), sum_slots slots size (slotMiss d.cut),
    sum_slots slots size slotFailure]
  simp_rw [hits, misses, failures, Finset.sum_boole] <;> rfl

/-- Only retained words enter the fixed-count tally. -/
theorem tally_congr_retained (d : Design) (words other : Words d)
    (retain : Fin d.params.count → Bool)
    (same : ∀ i, retain i = true → words i = other i) :
    tally d words retain = tally d other retain := by
  have keptSet (p : Word → Prop) [DecidablePred p] :
      (Finset.univ.filter (fun i => retain i = true ∧ p (words i))) =
        (Finset.univ.filter (fun i => retain i = true ∧ p (other i))) := by
    ext i
    by_cases keep : retain i = true
    · simp [keep, same i keep]
    · simp [keep]
  unfold tally
  rw [keptSet (fun w => w.val < d.cut), keptSet (fun w => ¬ w.val < d.cut)]

/-- The compressed interval has the same endpoints as the definition used
in the probability theorem, even when some slots contain fallback bands. -/
theorem tally_interval (d : Design) (words : Words d) (retain : Fin d.params.count → Bool)
    (j : Target) :
    ((report d (tally d words retain) j).interval.lower : ℝ) =
      (∑ i, lower d j (words i) (retain i)) / (d.params.count : ℝ) - (d.radius : ℝ) ∧
    ((report d (tally d words retain) j).interval.upper : ℝ) =
      (∑ i, upper d j (words i) (retain i)) / (d.params.count : ℝ) + (d.radius : ℝ) := by
  let c := tally d words retain
  let a := ((d.first j).midpoint : ℝ)
  let b := ((d.second j).midpoint : ℝ)
  have low (i : Fin d.params.count) : lower d j (words i) (retain i) =
      (if retain i = true ∧ (words i).val < d.cut then (1 : ℝ) else 0) * a +
      (if retain i = true ∧ ¬ (words i).val < d.cut then (1 : ℝ) else 0) * b := by
    cases kept : retain i <;> by_cases inside : (words i).val < d.cut <;>
      simp [lower, component, kept, inside, a, b]
  have high (i : Fin d.params.count) : upper d j (words i) (retain i) =
      lower d j (words i) (retain i) + if retain i = false then 1 else 0 := by
    cases kept : retain i <;> simp [lower, upper, kept]
  have lowerSum : (∑ i, lower d j (words i) (retain i)) = (c.hits : ℝ) * a + (c.misses : ℝ) * b := by
    simp_rw [low]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_boole, Finset.sum_boole] <;> rfl
  have upperSum : (∑ i, upper d j (words i) (retain i)) =
      (c.hits : ℝ) * a + (c.misses : ℝ) * b + (c.failed : ℝ) := by
    simp_rw [high]
    rw [Finset.sum_add_distrib, lowerSum, Finset.sum_boole] <;> rfl
  constructor
  · rw [lowerSum] <;> simp [report, c, a, b]
  · rw [upperSum] <;> simp [report, c, a, b]

lemma report_covers (d : Design) (retain : Words d → Fin d.params.count → Bool)
    (words : Words d) (j : Target) (mean : ℝ) :
    (report d (tally d words (retain words)) j).interval.Contains mean ↔ Covers d retain words j mean := by
  obtain ⟨lo, hi⟩ := tally_interval d words (retain words) j
  unfold Band.Contains Covers
  rw [lo, hi]

theorem simultaneous_report (d : Design) (valid : d.Valid)
    (weight : ℝ) (a b : Target → ℝ)
    (posterior : d.posterior.Contains weight)
    (contained : ∀ j, (d.first j).Contains (a j) ∧ (d.second j).Contains (b j))
    (retain : Words d → Fin d.params.count → Bool) :
    1 - (d.params.risk : ℝ) ≤ (law d.params.count).real {words | ∀ j,
      (report d (tally d words (retain words)) j).interval.Contains (mix weight (a j) (b j))} := by
  simpa only [report_covers d retain] using simultaneous d valid weight a b posterior contained retain

structure StatisticalOriginals where
  witness : RecordedRun.ConfirmationWords.Originals
  execution : List UInt8
  procedure : List UInt8
  publication : List UInt8

def checkWitnessedTrace (fitted : FittedDesign) (witness : RecordedRun.ConfirmationWords.Replayed)
    (block : Value) : Option {slots : List (Option Word) // slots.length = fitted.design.params.count} := do
  let trace ← confirmationTrace fitted.design fitted.first fitted.second [block]
  guard (trace = witness.words)
  let slots ← decodeConfirmationWords trace
  if size : slots.length = fitted.design.params.count then some ⟨slots, size⟩ else none

theorem checkWitnessedTrace_sound {fitted witness block result}
    (checked : checkWitnessedTrace fitted witness block = some result) :
    confirmationTrace fitted.design fitted.first fitted.second [block] = some witness.words ∧
    decodeConfirmationWords witness.words = some result.val := by
  obtain ⟨trace, traceRead, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, agreed, rest⟩ := Option.bind_eq_some_iff.mp rest
  have same : trace = witness.words := by
    by_contra different
    simp [guard, different] at agreed
  subst trace
  obtain ⟨slots, decoded, rest⟩ := Option.bind_eq_some_iff.mp rest
  by_cases size : slots.length = fitted.design.params.count
  · have returned : (⟨slots, size⟩ : {s : List (Option Word) // s.length = fitted.design.params.count}) = result := by
      simpa [size] using rest
    exact ⟨traceRead, decoded.trans (congrArg (fun s => some s.val) returned)⟩
  · simp [size] at rest

structure StatisticalReplay where
  fitted : FittedDesign
  witness : RecordedRun.ConfirmationWords.Replayed
  slots : {slots : List (Option Word) // slots.length = fitted.design.params.count}
  published : PublishedStatistics

def StatisticalReplay.counts (checked : StatisticalReplay) : Counts :=
  countSlots checked.fitted.design.cut checked.slots.val

private def confirmationOriginal? (value : Value) : Option Value := do
  let fields ← Fields.object? ["fit", "calibration", "confirmation"] value
  Fields.field? fields "confirmation"

inductive StatisticsRefusal where
  | witness | originals | design | roster | outcomes | publication | coverage

private def requireRead (reason : StatisticsRefusal) : Option α → Except StatisticsRefusal α
  | some value => .ok value
  | none => .error reason

private theorem requireRead_bind_ok {selected : Option α} {reason : StatisticsRefusal}
    {next : α → Except StatisticsRefusal β} {result : β}
    (accepted : (requireRead reason selected >>= next) = .ok result) :
    ∃ value, selected = some value ∧ next value = .ok result := by
  cases selected with
  | none => contradiction
  | some value => exact ⟨value, rfl, accepted⟩

/-- Replay the witnessed campaign, the frozen model and all four reported
intervals in one invocation. SHA-256 selection and signer trust are host inputs. -/
def replayWitnessedStatistics (pins : RecordedRun.ConfirmationWords.Pins) (raw : StatisticalOriginals)
    (limits : Limits := {}) : Except StatisticsRefusal StatisticalReplay := do
  let witness ← requireRead .witness (RecordedRun.ConfirmationWords.replay pins raw.witness limits)
  let execution ← requireRead .originals (Fields.decodeBytes some raw.execution limits)
  let procedure ← requireRead .originals (Fields.decodeBytes some raw.procedure limits)
  let fitted ← requireRead .design (decodeFittedDesign procedure)
  let block ← requireRead .outcomes (Fields.decodeBytes confirmationOriginal? raw.witness.outcomes limits)
  let () ← requireRead .roster (registeredConfirmationSlots fitted.design fitted.first fitted.second execution procedure [block])
  let slots ← requireRead .outcomes (checkWitnessedTrace fitted witness block)
  let counts := countSlots fitted.design.cut slots.val
  let published ← requireRead .publication (Fields.decodeBytes
    (checkPublishedStatistics fitted.design counts execution pins.procedure witness) raw.publication limits)
  if fitted.design.Valid ∧ (19/20 : ℚ) ≤ published.coverage then
    return ⟨fitted, witness, slots, published⟩
  throw .coverage

structure StatisticalEvidence (pins : RecordedRun.ConfirmationWords.Pins) (raw : StatisticalOriginals)
    (limits : Limits) (result : StatisticalReplay) : Prop where
  witness : RecordedRun.ConfirmationWords.Evidence pins raw.witness limits result.witness
  valid : result.fitted.design.Valid
  minimum : (19/20 : ℚ) ≤ result.published.coverage
  sources : ∃ execution procedure block,
    Fields.decodeBytes some raw.execution limits = some execution ∧
    Fields.decodeBytes some raw.procedure limits = some procedure ∧
    decodeFittedDesign procedure = some result.fitted ∧
    Fields.decodeBytes confirmationOriginal? raw.witness.outcomes limits = some block ∧
    registeredConfirmationSlots result.fitted.design result.fitted.first result.fitted.second
      execution procedure [block] = some () ∧
    checkWitnessedTrace result.fitted result.witness block = some result.slots ∧
    Fields.decodeBytes (checkPublishedStatistics result.fitted.design result.counts execution pins.procedure result.witness)
      raw.publication limits = some result.published

theorem replayWitnessedStatistics_sound {pins raw limits result}
    (accepted : replayWitnessedStatistics pins raw limits = .ok result) :
    StatisticalEvidence pins raw limits result := by
  obtain ⟨witness, witnessRead, rest⟩ := requireRead_bind_ok accepted
  obtain ⟨execution, executionRead, rest⟩ := requireRead_bind_ok rest
  obtain ⟨procedure, procedureRead, rest⟩ := requireRead_bind_ok rest
  obtain ⟨fitted, fittedRead, rest⟩ := requireRead_bind_ok rest
  obtain ⟨block, blockRead, rest⟩ := requireRead_bind_ok rest
  obtain ⟨ready, rosterRead, rest⟩ := requireRead_bind_ok rest
  cases ready
  obtain ⟨slots, slotsRead, rest⟩ := requireRead_bind_ok rest
  obtain ⟨published, publishedRead, rest⟩ := requireRead_bind_ok rest
  by_cases valid : fitted.design.Valid ∧ (19/20 : ℚ) ≤ published.coverage
  · have returned : Except.ok (StatisticalReplay.mk fitted witness slots published) =
        (Except.ok result : Except StatisticsRefusal StatisticalReplay) := by
      simpa only [if_pos valid] using rest
    have same := Except.ok.inj returned
    subst result
    exact ⟨RecordedRun.ConfirmationWords.replay_sound witnessRead, valid.1, valid.2,
      execution, procedure, block, executionRead, procedureRead, fittedRead, blockRead, rosterRead,
      slotsRead, publishedRead⟩
  · simp [valid] at rest

theorem StatisticalEvidence.published_exact {pins raw limits result}
    (checked : StatisticalEvidence pins raw limits result) :
    result.published = expectedStatistics result.fitted.design result.counts := by
  obtain ⟨_, _, _, _, _, _, _, _, _, published⟩ := checked.sources
  obtain ⟨_, _, _, values⟩ := Fields.decodeBytes_sound published
  exact checkPublishedStatistics_exact values

theorem StatisticalEvidence.observed_tally {pins raw limits result}
    (checked : StatisticalEvidence pins raw limits result) :
    decodeConfirmationWords result.witness.words = some result.slots.val ∧
    result.counts = tally result.fitted.design (recordedWord result.slots.val result.slots.property)
      (recordedRetention result.slots.val result.slots.property) := by
  obtain ⟨_, _, _, _, _, _, _, _, trace, _⟩ := checked.sources
  exact ⟨(checkWitnessedTrace_sound trace).2, countSlots_tally _ _ result.slots.property⟩

theorem StatisticalEvidence.conditional_coverage {pins raw limits result}
    (checked : StatisticalEvidence pins raw limits result) (weight : ℝ) (a b : Target → ℝ)
    (posterior : result.fitted.design.posterior.Contains weight)
    (refs : ∀ j, (result.fitted.design.first j).Contains (a j) ∧ (result.fitted.design.second j).Contains (b j))
    (retain : Words result.fitted.design → Fin result.fitted.design.params.count → Bool) :
    (result.published.coverage : ℝ) ≤ (law result.fitted.design.params.count).real {words | ∀ j,
      (report result.fitted.design (tally result.fitted.design words (retain words)) j).interval.Contains
        (mix weight (a j) (b j))} := by
  have nonnegative : 0 ≤ (result.fitted.design.params.risk : ℝ) := by
    have positive := checked.valid.1.2.2.2.2.1
    exact_mod_cast positive.le
  have conservative : (result.published.coverage : ℝ) ≤ 1 - (result.fitted.design.params.risk : ℝ) := by
    rw [checked.published_exact]
    simp only [expectedStatistics, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
    linarith
  exact conservative.trans (simultaneous_report result.fitted.design checked.valid weight a b posterior refs retain)

#print axioms hit_probability
#print axioms coverage
#print axioms simultaneous
#print axioms countSlots_tally
#print axioms tally_congr_retained
#print axioms tally_interval
#print axioms simultaneous_report
#print axioms checkPublishedStatistics_exact
#print axioms checkWitnessedTrace_sound
#print axioms replayWitnessedStatistics_sound
#print axioms StatisticalEvidence.published_exact
#print axioms StatisticalEvidence.observed_tally
#print axioms StatisticalEvidence.conditional_coverage

end GeoLean.Statistics.SharedHistoryCoverage
