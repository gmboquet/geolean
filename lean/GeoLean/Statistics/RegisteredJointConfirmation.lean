import GeoLean.Statistics.CoupledJointCoverage
import GeoLean.Statistics.PoissonCountBounds
import GeoLean.Wire.Fields

/-! Replay the registered seventeen-byte confirmation experiment. The
coverage theorem is conditional on the frozen scientific enclosures and the
uniform product law. The recorded tape gives realized campaign statistics. -/
namespace GeoLean.Statistics.RegisteredJointConfirmation

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.CoupledJoint

abbrev Target := Fin 4
abbrev Band := ℚ × ℚ

def targets : List String :=
  ["diffusion_qoi", "reservoir_slow", "reservoir_fast", "history_posterior_probability"]

def campaignNames : List String :=
  (List.range 20).map fun index =>
    let number := index + 1
    "campaign-" ++ (if number < 10 then "0" else "") ++ toString number

structure Branch where
  numerical : Target → ℚ
  reference : Target → Band

structure Science where
  posterior : Band
  gradual : Branch
  pulsed : Branch
  means : Target → Band

def mean (weight a b : ℚ) : ℚ := weight * a + (1 - weight) * b

def mixtureBand (posterior a b : Band) : Band :=
  (min (mean posterior.1 a.1 b.1) (mean posterior.2 a.1 b.1),
   max (mean posterior.1 a.2 b.2) (mean posterior.2 a.2 b.2))

def Science.Valid (science : Science) : Prop :=
  (99/128 - 1/200 ≤ science.posterior.1 ∧ science.posterior.1 ≤ science.posterior.2 ∧
    science.posterior.2 ≤ 99/128 + 1/200) ∧
  ∀ i : Target,
    let a := science.gradual.numerical i
    let b := science.pulsed.numerical i
    let u := science.gradual.reference i
    let v := science.pulsed.reference i
    |a - b| ≤ 1 ∧
    0 ≤ u.1 ∧ u.2 ≤ 1 ∧ a - 1/400 ≤ u.1 ∧ u.2 ≤ a + 1/400 ∧
    0 ≤ v.1 ∧ v.2 ≤ 1 ∧ b - 1/400 ≤ v.1 ∧ v.2 ≤ b + 1/400 ∧
    science.means i = mixtureBand science.posterior u v

instance (science : Science) : Decidable science.Valid := by
  unfold Science.Valid
  infer_instance

private def string? : Value → Option String
  | .string text => some text
  | _ => none

private def band? (value : Value) : Option Band := do
  let .array [lower, upper] := value | none
  let lo ← rational? 4096 lower
  let hi ← rational? 4096 upper
  guard (lo ≤ hi)
  return (lo, hi)

private def vector? {α : Type} (decode : Value → Option α) (value : Value) : Option (Target → α) := do
  let [a,b,c,d] ← array? decode value | none
  return ![a,b,c,d]

private def table? {α : Type} (decode : Value → Option α) (value : Value) : Option (Target → α) := do
  let fields ← object? targets value
  let values ← targets.mapM fun name => field? fields name
  vector? decode (.array values)

private def branch? (value : Value) : Option Branch := do
  let fields ← object? ["numerical", "reference"] value
  return ⟨← vector? (rational? 4096) (← field? fields "numerical"),
    ← vector? band? (← field? fields "reference")⟩

private def science? (value : Value) : Option Science := do
  let fields ← object? ["posterior", "branches", "mean_reference", "fitted_group_likelihoods"] value
  let branches ← object? ["history_gradual", "history_pulsed"] (← field? fields "branches")
  return ⟨← band? (← field? fields "posterior"),
    ← branch? (← field? branches "history_gradual"), ← branch? (← field? branches "history_pulsed"),
    ← table? band? (← field? fields "mean_reference")⟩

private def design? (value : Value) : Option Unit := do
  let .object fields := value | none
  for (name, text) in [
      ("version", "coupled-joint-iid/1"), ("parent_protocol", "e2e-geoscience-protocol/v1"),
      ("draw", "17 independent uniform bytes per row: k and a use big-endian u64 prior-bin midpoints; gradual iff last byte modulo 128 < 99"),
      ("stopping", "one fixed tape; all rows and campaigns; no replacement or new credit for replay"),
      ("history", "Round the midpoint of the fitted posterior enclosure to the nearest multiple of 1/128. Use that history for every output in the row."),
      ("estimands", "conditional means at t=3/4 given fixed fit and calibration archives"),
      ("observations", "Condition once on the registered fit and calibration fossils and their shared archive ages. New confirmation consists of replication draws, with no new fossil measurements."),
      ("interval_rule", "For each target, center at the mean of the two frozen branch values weighted by their observed counts. Clip center +/- 1/10 to [0,1]."),
      ("reference_rule", "Check every computed row and compare every band with the full conditional mean enclosure. Any execution error fails the diagnostic."),
      ("diagnostic_uncertainty", "two-sided 95 percent Clopper-Pearson interval for independent campaigns, endpoints rounded out on a 2^-32 grid"),
      ("risk_scope", "repeated independent uniform rows, conditional on scientific enclosures and fixed archives")] do
    literal? text (← field? fields name)
  for (name, number) in [("sample_size", 256), ("minimum_N_for_nominal_width_and_risk", 254),
      ("confirmation_target_evaluations", 20480), ("pass_minimum_campaigns", 19)] do
    let .integer count ← field? fields name | none
    guard (count = number)
  for (name, amount) in [("half_width", 1/10), ("posterior_bias_upper", 1/200),
      ("endpoint_error_upper", 1/400), ("per_target_risk_budget", 1/80), ("joint_coverage_required", 19/20)] do
    let found ← rational? 4096 (← field? fields name)
    guard (found = amount)
  let .array [.integer 175, .integer 221] ← field? fields "safe_gradual_count_inclusive" | none
  let bounds ← band? (← field? fields "clip_to")
  let roster ← array? string? (← field? fields "all_campaign_ids")
  let labels ← array? string? (← field? fields "targets")
  let outputs ← array? string? (← field? fields "row_outputs")
  guard (bounds = (0,1) ∧ roster = campaignNames ∧ labels = targets ∧
    outputs = ["two-cell mean", "slow RK2 endpoint", "fast RK2 endpoint", "gradual-history indicator"])

private def fittedIds? (value : Value) (key : String) : Option (List String) := do
  let .object fields ← Fields.field? (← object? ["fit", "calibration"] value) key | none
  let ids ← array? string? (← field? fields "observation_ids")
  let labels ← array? string? (← field? fields "checked_targets")
  guard (!ids.isEmpty ∧ ids.Nodup ∧ labels = targets)
  return ids

structure Registration where
  science : Science
  fitIds : List String
  calibrationIds : List String

def Registration.Valid (result : Registration) : Prop :=
  result.science.Valid ∧ result.fitIds.all (fun id => !result.calibrationIds.contains id) = true

instance (result : Registration) : Decidable result.Valid := by
  unfold Registration.Valid
  infer_instance

theorem Registration.Valid.disjoint {result : Registration} (valid : result.Valid) :
    List.Disjoint result.fitIds result.calibrationIds := by
  intro id fit calibration
  have separated := List.all_eq_true.mp valid.2 id fit
  simpa using (show id ∉ result.calibrationIds by simpa using separated) calibration

def decodeRegistration (document : Value) : Option Registration := do
  let fields ← object? ["format", "frozen_utc", "checker_build", "instance_sha256", "proof_sha256",
    "sources", "design", "partition_checks", "science"] document
  literal? "scicert-joint-registration/1" (← field? fields "format")
  design? (← field? fields "design")
  let checks ← field? fields "partition_checks"
  let fit ← fittedIds? checks "fit"
  let calibration ← fittedIds? checks "calibration"
  return ⟨← science? (← field? fields "science"), fit, calibration⟩

def replayRegistration (original : List UInt8) (limits : Limits := {}) : Option Registration := do
  let registration ← decodeBytes decodeRegistration original limits
  guard registration.Valid
  return registration

theorem registration_sound {original limits result}
    (accepted : replayRegistration original limits = some result) :
    (∃ document, Grammar.ByteDocument original document ∧ Grammar.Admissible limits original document ∧
      decodeRegistration document = some result) ∧ result.Valid := by
  obtain ⟨registration, decoded, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases valid : registration.Valid
  · have same : registration = result := by simpa [guard, valid] using remaining
    subst result
    exact ⟨Fields.decodeBytes_sound decoded, valid⟩
  · simp [guard, valid] at remaining

structure FittingPins where
  protocol : String
  request : String

private def historyPair? (read : Value → Option α) (value : Value) : Option (α × α) := do
  let fields ← object? ["history_gradual", "history_pulsed"] value
  return (← read (← field? fields "history_gradual"), ← read (← field? fields "history_pulsed"))

private def partitionIds? (partitions : List (String × Value)) (partition : String) : Option (List String) := do
  let .object fields ← field? partitions partition | none
  array? string? (← field? fields "observation_ids")

/-- Verify the fitted posterior arithmetic in the registration against the
original prior and the registered fit and calibration likelihood bounds. -/
def checkFitting (registration : Registration) (pins : FittingPins)
    (registered protocol request : Value) : Option Unit := do
  let .object orig := registered | none
  let .object sources ← field? orig "sources" | none
  literal? pins.protocol (← field? sources "examples/e2e_geoscience/protocol.json")
  literal? pins.request (← field? sources "examples/e2e_geoscience/coupled_diffusion/linked_fossils_request.json")
  let .object model := protocol | none
  literal? "e2e-geoscience-protocol/v1" (← field? model "protocol_id")
  let .object partition ← field? model "partitions" | none
  let fit ← partitionIds? partition "fit"
  let calibration ← partitionIds? partition "calibration"
  let confirmation ← partitionIds? partition "confirmation"
  guard (fit = registration.fitIds ∧ calibration = registration.calibrationIds ∧
    !confirmation.isEmpty ∧ confirmation.Nodup ∧
    confirmation.all (fun name => !(fit ++ calibration).contains name) = true)
  let .object requested := request | none
  literal? "scicert-coupled-fossil-request/1" (← field? requested "format")
  literal? pins.protocol (← field? requested "protocol_digest")
  literal? "history_gradual" (← field? requested "target")
  let .array [.string "fit", .string "calibration"] ← field? requested "fit_partitions" | none
  literal? "confirmation" (← field? requested "predictive_partition")
  let prior ← historyPair? (rational? 4096) (← field? requested "history_prior")
  guard (0 < prior.1 ∧ 0 < prior.2 ∧ prior.1 + prior.2 = 1)
  let .object science ← field? orig "science" | none
  let part ← object? ["fit", "calibration"] (← field? science "fitted_group_likelihoods")
  let fitBand ← historyPair? band? (← field? part "fit")
  let calBand ← historyPair? band? (← field? part "calibration")
  guard ([fitBand.1, fitBand.2, calBand.1, calBand.2].all (fun band => decide (0 ≤ band.1 ∧ band.2 ≤ 1)))
  let gl := prior.1 * fitBand.1.1 * calBand.1.1
  let gu := prior.1 * fitBand.1.2 * calBand.1.2
  let pl := prior.2 * fitBand.2.1 * calBand.2.1
  let pu := prior.2 * fitBand.2.2 * calBand.2.2
  let posterior := registration.science.posterior
  let midpoint := (posterior.1 + posterior.2) / 2
  guard (0 < gl + pu ∧ 0 < gu + pl ∧ posterior = (gl / (gl + pu), gu / (gu + pl)) ∧
    |midpoint - 99/128| < 1/256)

def replayFitting (registration : Registration) (pins : FittingPins)
    (registered protocol request : List UInt8) (limits : Limits := {}) : Option Unit := do
  let original ← decodeBytes some registered limits
  let frozen ← decodeBytes some protocol limits
  let fit ← decodeBytes some request limits
  checkFitting registration pins original frozen fit

theorem fitting_sound {registration pins registered protocol request limits}
    (accepted : replayFitting registration pins registered protocol request limits = some ()) :
    ∃ original frozen fit, Grammar.ByteDocument registered original ∧ Grammar.ByteDocument protocol frozen ∧
      Grammar.ByteDocument request fit ∧ checkFitting registration pins original frozen fit = some () := by
  obtain ⟨original, originalRead, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨frozen, frozenRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨fit, fitRead, checked⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, originalBytes, _, sameOriginal⟩ := Fields.decodeBytes_sound originalRead
  obtain ⟨_, protocolBytes, _, sameProtocol⟩ := Fields.decodeBytes_sound frozenRead
  obtain ⟨_, requestBytes, _, sameRequest⟩ := Fields.decodeBytes_sound fitRead
  cases Option.some.inj sameOriginal
  cases Option.some.inj sameProtocol
  cases Option.some.inj sameRequest
  exact ⟨_, _, _, originalBytes, protocolBytes, requestBytes, checked⟩

def CoversAll (science : Science) (θ : ℝ) (u v : Target → ℝ) (gradual : ℕ) : Prop :=
  ∀ i, covers (mix (gradual / 256) (science.gradual.numerical i : ℝ) (science.pulsed.numerical i : ℝ))
    (mix θ (u i) (v i))

theorem coverage (science : Science) (valid : science.Valid) (θ : ℝ) (u v : Target → ℝ)
    (post : (science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (science.posterior.2 : ℝ))
    (refA : ∀ i, ((science.gradual.reference i).1 : ℝ) ≤ u i ∧ u i ≤ ((science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((science.pulsed.reference i).1 : ℝ) ≤ v i ∧ v i ≤ ((science.pulsed.reference i).2 : ℝ)) :
    1 - tapeExpect (miss (CoversAll science θ u v)) 256 0 0 ≥ 19/20 := by
  rw [tapeExpect_eq]
  apply fromBounds θ _ _ _ _ _ _ _ _ u v post refA refB
  · have lo := (Rat.cast_le (K := ℝ)).mpr valid.1.1
    have hi := (Rat.cast_le (K := ℝ)).mpr valid.1.2.2
    exact ⟨by simpa [Rat.cast_div] using lo, by simpa [Rat.cast_div] using hi⟩
  · intro i
    obtain ⟨span, al, ah, ael, aeh, bl, bh, bel, beh, _⟩ := valid.2 i
    exact ⟨by exact_mod_cast span, by exact_mod_cast al, by exact_mod_cast ah,
      by simpa [Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr ael,
      by simpa [Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr aeh,
      by exact_mod_cast bl, by exact_mod_cast bh,
      by simpa [Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr bel,
      by simpa [Rat.cast_div] using (Rat.cast_le (K := ℝ)).mpr beh⟩

open GeoLean.Statistics.PoissonCountBounds (expNegativeBand expNegativeBand_sound)

/-- The nominal exponential-tail design reaches the per-target risk threshold
for the first time at 254 rows. The frozen experiment rounded up to 256. -/
theorem nominal_count_minimum (n : ℕ) :
    2 * Real.exp (-(n : ℝ) / 50) ≤ 1/80 ↔ 254 ≤ n := by
  have low253 : (1/160 : ℚ) < (expNegativeBand (253/50)).1 := by decide +kernel
  have high254 : (expNegativeBand (254/50)).2 < (1/160 : ℚ) := by decide +kernel
  have exp253 := (expNegativeBand_sound (253/50) (by norm_num) (by norm_num) (by decide +kernel)).1
  have exp254 := (expNegativeBand_sound (254/50) (by norm_num) (by norm_num) (by decide +kernel)).2
  have smaller : (1/160 : ℝ) < Real.exp (-(253 : ℝ) / 50) := by
    have strict : (1/160 : ℝ) < ((expNegativeBand (253/50)).1 : ℝ) := by
      simpa [Rat.cast_div] using (Rat.cast_lt (K := ℝ)).mpr low253
    simpa [neg_div] using strict.trans_le exp253
  have larger : Real.exp (-(254 : ℝ) / 50) < (1/160 : ℝ) := by
    have strict : ((expNegativeBand (254/50)).2 : ℝ) < (1/160 : ℝ) := by
      simpa [Rat.cast_div] using (Rat.cast_lt (K := ℝ)).mpr high254
    simpa [neg_div] using exp254.trans_lt strict
  constructor
  · intro bounded
    by_contra! short
    have rows : (n : ℝ) ≤ 253 := by exact_mod_cast (show n ≤ 253 by omega)
    have tail := Real.exp_le_exp.mpr (show -(253 : ℝ) / 50 ≤ -(n : ℝ) / 50 by linarith)
    linarith [smaller.trans_le tail]
  · intro enough
    have rows : (254 : ℝ) ≤ n := by exact_mod_cast enough
    have tail := Real.exp_le_exp.mpr (show -(n : ℝ) / 50 ≤ -(254 : ℝ) / 50 by linarith)
    linarith [tail.trans_lt larger]

def rowBytes : ℕ := 17
def sampleSize : ℕ := 256
def tapeSize : ℕ := campaignNames.length * sampleSize * rowBytes

def gradualCount (tape : Array UInt8) (campaign : ℕ) : ℕ :=
  (List.range sampleSize).countP fun row =>
    tape[((campaign * sampleSize + row) * rowBytes + 16)]!.toNat % 128 < 99

theorem history_byte_in_tape {tape : Array UInt8} (size : tape.size = tapeSize)
    {campaign row : ℕ} (campaignBound : campaign < campaignNames.length) (rowBound : row < sampleSize) :
    (campaign * sampleSize + row) * rowBytes + 16 < tape.size := by
  rw [size]
  simp only [tapeSize, sampleSize, rowBytes] at *
  omega

def center (science : Science) (count : ℕ) (target : Target) : ℚ :=
  mean ((count : ℚ) / 256) (science.gradual.numerical target) (science.pulsed.numerical target)

def interval (science : Science) (count : ℕ) (target : Target) : Band :=
  let middle := center science count target
  (max 0 (middle - 1/10), min 1 (middle + 1/10))

theorem interval_matches_event (science : Science) (count : ℕ) (target : Target) (truth : ℝ) :
    ((interval science count target).1 : ℝ) ≤ truth ∧ truth ≤ ((interval science count target).2 : ℝ) ↔
    covers (mix (count / 256) (science.gradual.numerical target : ℝ)
      (science.pulsed.numerical target : ℝ)) truth := by
  simp [interval, center, mean, mix, covers, Rat.cast_max, Rat.cast_min, Rat.cast_div]

def containsReference (science : Science) (count : ℕ) (target : Target) : Bool :=
  let band := interval science count target
  let reference := science.means target
  decide (band.1 ≤ reference.1 ∧ reference.2 ≤ band.2)

private theorem mix_between {lower upper θ : ℝ} (a b : ℝ) (lo : lower ≤ θ) (hi : θ ≤ upper) :
    min (mix lower a b) (mix upper a b) ≤ mix θ a b ∧
      mix θ a b ≤ max (mix lower a b) (mix upper a b) := by
  by_cases up : b ≤ a
  · have l : mix lower a b ≤ mix θ a b := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr up)]
    have h : mix θ a b ≤ mix upper a b := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr up)]
    exact ⟨(min_le_left ..).trans l, h.trans (le_max_right ..)⟩
  · have down : a - b ≤ 0 := by linarith
    have l : mix upper a b ≤ mix θ a b := by unfold mix; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) down]
    have h : mix θ a b ≤ mix lower a b := by unfold mix; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) down]
    exact ⟨(min_le_right ..).trans l, h.trans (le_max_left ..)⟩

theorem reference_containment_sound (science : Science) (valid : science.Valid) (count : ℕ)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (science.posterior.2 : ℝ))
    (refA : ∀ i, ((science.gradual.reference i).1 : ℝ) ≤ u i ∧ u i ≤ ((science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((science.pulsed.reference i).1 : ℝ) ≤ v i ∧ v i ≤ ((science.pulsed.reference i).2 : ℝ))
    (flags : ∀ i, containsReference science count i = true) : CoversAll science θ u v count := by
  have wlo : 0 ≤ θ := by
    have lower : (0 : ℚ) ≤ science.posterior.1 := (by norm_num : (0 : ℚ) ≤ 99/128 - 1/200).trans valid.1.1
    exact ((Rat.cast_nonneg (K := ℝ)).mpr lower).trans post.1
  have whi : 0 ≤ 1 - θ := by
    have upper : science.posterior.2 ≤ (1 : ℚ) := valid.1.2.2.trans (by norm_num)
    have bound : (science.posterior.2 : ℝ) ≤ 1 := by exact_mod_cast upper
    linarith [post.2]
  intro i
  let a := science.gradual.reference i
  let b := science.pulsed.reference i
  have a₁ : (a.1 : ℝ) ≤ u i := (refA i).1
  have a₂ : u i ≤ (a.2 : ℝ) := (refA i).2
  have b₁ : (b.1 : ℝ) ≤ v i := (refB i).1
  have b₂ : v i ≤ (b.2 : ℝ) := (refB i).2
  have low : mix θ (a.1 : ℝ) (b.1 : ℝ) ≤ mix θ (u i) (v i) :=
    add_le_add (mul_le_mul_of_nonneg_left a₁ wlo) (mul_le_mul_of_nonneg_left b₁ whi)
  have high : mix θ (u i) (v i) ≤ mix θ (a.2 : ℝ) (b.2 : ℝ) :=
    add_le_add (mul_le_mul_of_nonneg_left a₂ wlo) (mul_le_mul_of_nonneg_left b₂ whi)
  obtain ⟨_, _, _, _, _, _, _, _, _, means⟩ := valid.2 i
  have enclosed : ((science.means i).1 : ℝ) ≤ mix θ (u i) (v i) ∧
      mix θ (u i) (v i) ≤ ((science.means i).2 : ℝ) := by
    rw [means]
    change ((mixtureBand science.posterior a b).1 : ℝ) ≤ _ ∧ _ ≤
      ((mixtureBand science.posterior a b).2 : ℝ)
    simp only [mixtureBand, mean, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_one]
    exact ⟨(mix_between (a.1 : ℝ) (b.1 : ℝ) post.1 post.2).1.trans low,
      high.trans (mix_between (a.2 : ℝ) (b.2 : ℝ) post.1 post.2).2⟩
  have positions : (interval science count i).1 ≤ (science.means i).1 ∧
      (science.means i).2 ≤ (interval science count i).2 := of_decide_eq_true (flags i)
  apply (interval_matches_event science count i (mix θ (u i) (v i))).mp
  exact ⟨((Rat.cast_le (K := ℝ)).mpr positions.1).trans enclosed.1,
    enclosed.2.trans ((Rat.cast_le (K := ℝ)).mpr positions.2)⟩

private def bool? : Value → Option Bool
  | .bool flag => some flag
  | _ => none

structure Campaign where
  gradual : ℕ
  tapeDigest : String
  rowOutputDigest : Option String
  success : Bool
  deriving DecidableEq

structure CampaignEvidence (science : Science) (count : ℕ) (campaign : Campaign) : Prop where
  gradual : campaign.gradual = count
  success : campaign.success = true →
    campaign.rowOutputDigest.isSome = true ∧ ∀ i, containsReference science count i = true

theorem CampaignEvidence.covers {science : Science} {count : ℕ} {campaign : Campaign}
    (checked : CampaignEvidence science count campaign) (valid : science.Valid) (success : campaign.success = true)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (science.posterior.2 : ℝ))
    (refA : ∀ i, ((science.gradual.reference i).1 : ℝ) ≤ u i ∧ u i ≤ ((science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((science.pulsed.reference i).1 : ℝ) ≤ v i ∧ v i ≤ ((science.pulsed.reference i).2 : ℝ)) :
    CoversAll science θ u v campaign.gradual := by
  rw [checked.gradual]
  exact reference_containment_sound science valid count θ u v post refA refB (checked.success success).2

private def execution? (fields : List (String × Value)) : Option (Option String) :=
  match field? fields "rows_and_outputs_sha256", field? fields "error" with
  | some (.string measured), none => some (some measured)
  | none, some (.string reason) => if reason.isEmpty then none else some none
  | _, _ => none

private def checkCampaign (science : Science) (count : ℕ) (value : Value) : Option Campaign := do
  let .object fields := value | none
  let execution ← execution? fields
  let common := ["rows", "tape_sha256", "gradual", "means", "intervals", "contains_reference", "joint_success"]
  guard ((fields.map Prod.fst).Perm (common ++ [if execution.isSome then "rows_and_outputs_sha256" else "error"]))
  let rows ← field? fields "rows" >>= natural? sampleSize
  let actualCount ← field? fields "gradual" >>= natural? sampleSize
  guard (rows = sampleSize ∧ actualCount = count)
  let verifiedMeans ← field? fields "means" >>= table? (rational? 4096)
  let verifiedBands ← field? fields "intervals" >>= table? band?
  let containment ← field? fields "contains_reference" >>= table? bool?
  guard (∀ i : Target, verifiedMeans i = center science count i ∧
    verifiedBands i = interval science count i ∧ containment i = containsReference science count i)
  let success ← field? fields "joint_success" >>= bool?
  guard (success = (execution.isSome && decide (∀ i : Target, containment i = true)))
  let tapeDigest ← field? fields "tape_sha256" >>= string?
  return ⟨count, tapeDigest, execution, success⟩

private theorem checkCampaign_sound {science count value result}
    (accepted : checkCampaign science count value = some result) :
    CampaignEvidence science count result := by
  unfold checkCampaign at accepted
  split at accepted
  next fields =>
    obtain ⟨execution, _, rem⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨rows, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨actualCount, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨means, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨bands, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨containment, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨_, checked, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨success, _, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨_, declared, rem⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨name, _, returned⟩ := Option.bind_eq_some_iff.mp rem
    have same : Campaign.mk count name execution success = result := Option.some.inj returned
    subst result
    have flags : ∀ i : Target, means i = center science count i ∧
        bands i = interval science count i ∧ containment i = containsReference science count i := by
      simpa [guard] using checked
    have declaredSuccess : success = (execution.isSome && decide (∀ i : Target, containment i = true)) := by
      simpa [guard] using declared
    refine ⟨rfl, fun passed => ?_⟩
    change success = true at passed
    rw [declaredSuccess] at passed
    obtain ⟨digestPresent, contained⟩ := Bool.and_eq_true_iff.mp passed
    exact ⟨digestPresent, fun i => (flags i).2.2.symm.trans (of_decide_eq_true contained i)⟩
  all_goals contradiction

structure Report where
  campaigns : List Campaign
  successful : ℕ
  diagnostic : Band

structure ReportEvidence (science : Science) (tape : Array UInt8) (result : Report) : Prop where
  tapeLength : tape.size = tapeSize
  campaigns : List.Forall₂ (fun (entry : String × ℕ) campaign =>
    CampaignEvidence science (gradualCount tape entry.2) campaign) campaignNames.zipIdx result.campaigns
  successCount : result.successful = result.campaigns.countP Campaign.success

theorem ReportEvidence.covers {science : Science} {tape : Array UInt8} {result : Report}
    (checked : ReportEvidence science tape result) (valid : science.Valid) (θ : ℝ) (u v : Target → ℝ)
    (post : (science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (science.posterior.2 : ℝ))
    (refA : ∀ i, ((science.gradual.reference i).1 : ℝ) ≤ u i ∧ u i ≤ ((science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((science.pulsed.reference i).1 : ℝ) ≤ v i ∧ v i ≤ ((science.pulsed.reference i).2 : ℝ)) :
    List.Forall₂ (fun (entry : String × ℕ) campaign => campaign.gradual = gradualCount tape entry.2 ∧
      (campaign.success = true → CoversAll science θ u v (gradualCount tape entry.2)))
      campaignNames.zipIdx result.campaigns := by
  refine checked.campaigns.imp (fun _ _ evidence => ⟨evidence.gradual, fun success => ?_⟩)
  rw [← evidence.gradual]
  exact evidence.covers valid success θ u v post refA refB

def checkReport (science : Science) (tape : Array UInt8) (registrationDigest tapeDigest : String)
    (document : Value) : Option Report := do
  let fields ← object? ["format", "registration", "tape_sha256", "all_campaigns", "successful_campaigns",
    "attempted_campaigns", "binomial_95pct_diagnostic_interval", "all_row_references_verified", "diagnostic_passed"]
    document
  field? fields "format" >>= literal? "scicert-joint-confirmation/1"
  field? fields "registration" >>= literal? registrationDigest
  field? fields "tape_sha256" >>= literal? tapeDigest
  guard (tape.size = tapeSize)
  let names ← field? fields "all_campaigns" >>= object? campaignNames
  let campaigns ← campaignNames.zipIdx.mapM fun (name, index) =>
    field? names name >>= checkCampaign science (gradualCount tape index)
  let attempted ← field? fields "attempted_campaigns" >>= natural? campaignNames.length
  let successful ← field? fields "successful_campaigns" >>= natural? campaignNames.length
  let verified ← field? fields "all_row_references_verified" >>= bool?
  let passed ← field? fields "diagnostic_passed" >>= bool?
  guard (attempted = campaigns.length ∧ successful = campaigns.countP Campaign.success ∧
    verified = campaigns.all (fun row => row.rowOutputDigest.isSome) ∧
    passed = (verified && decide (19 ≤ successful)))
  let diagnostic ← field? fields "binomial_95pct_diagnostic_interval" >>= band?
  guard (0 ≤ diagnostic.1 ∧ diagnostic.2 ≤ 1)
  return ⟨campaigns, successful, diagnostic⟩

private theorem checkCampaigns_sound {science tape fields entries results}
    (accepted : entries.mapM (fun (entry : String × ℕ) =>
      field? fields entry.1 >>= checkCampaign science (gradualCount tape entry.2)) = some results) :
    List.Forall₂ (fun (entry : String × ℕ) campaign =>
      CampaignEvidence science (gradualCount tape entry.2) campaign) entries results := by
  induction entries generalizing results with
  | nil =>
    simp at accepted
    subst results
    exact .nil
  | cons first rest ih =>
    simp only [List.mapM_cons] at accepted
    obtain ⟨campaign, head, rem⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, later, returned⟩ := Option.bind_eq_some_iff.mp rem
    obtain ⟨_, _, checked⟩ := Option.bind_eq_some_iff.mp head
    have same : campaign :: tail = results := Option.some.inj returned
    subst results
    exact .cons (checkCampaign_sound checked) (ih later)

theorem checkReport_evidence {science tape registrationDigest tapeDigest document result}
    (accepted : checkReport science tape registrationDigest tapeDigest document = some result) :
    ReportEvidence science tape result := by
  unfold checkReport at accepted
  obtain ⟨fields, _, rem⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_, length, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨names, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨campaigns, checked, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨attempted, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨successful, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨verified, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨passed, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_, counts, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨diagnostic, _, rem⟩ := Option.bind_eq_some_iff.mp rem
  obtain ⟨_, _, returned⟩ := Option.bind_eq_some_iff.mp rem
  have same : Report.mk campaigns successful diagnostic = result := Option.some.inj returned
  subst result
  have totals : attempted = campaigns.length ∧ successful = campaigns.countP Campaign.success ∧
      verified = campaigns.all (fun row => row.rowOutputDigest.isSome) ∧
      passed = (verified && decide (19 ≤ successful)) := by
    simpa [guard] using counts
  exact ⟨by simpa [guard] using length, checkCampaigns_sound checked, totals.2.1⟩

def replayReport (science : Science) (tape : Array UInt8) (registrationDigest tapeDigest : String)
    (original : List UInt8) (limits : Limits := {}) : Option Report :=
  decodeBytes (checkReport science tape registrationDigest tapeDigest) original limits

theorem report_sound {science tape registrationDigest tapeDigest original limits result}
    (accepted : replayReport science tape registrationDigest tapeDigest original limits = some result) :
    ∃ document, Grammar.ByteDocument original document ∧ Grammar.Admissible limits original document ∧
      checkReport science tape registrationDigest tapeDigest document = some result :=
  Fields.decodeBytes_sound accepted

theorem replayReport_evidence {science tape registrationDigest tapeDigest original limits result}
    (accepted : replayReport science tape registrationDigest tapeDigest original limits = some result) :
    ReportEvidence science tape result := by
  obtain ⟨_, _, _, checked⟩ := report_sound accepted
  exact checkReport_evidence checked

structure Originals where
  registration : List UInt8
  protocol : List UInt8
  fitRequest : List UInt8
  report : List UInt8
  tape : Array UInt8

structure Custody where
  registration : String
  tape : String
  fitting : FittingPins

structure Replayed where
  registration : Registration
  report : Report

inductive ReplayError where
  | registration
  | fitting
  | report

/-- Select one original registration, fitting record and reported tape outcome. -/
def replayOriginals (pins : Custody) (raw : Originals) (limits : Limits := {}) :
    Except ReplayError Replayed := do
  let some registration := replayRegistration raw.registration limits | throw .registration
  let some () := replayFitting registration pins.fitting raw.registration raw.protocol raw.fitRequest limits
    | throw .fitting
  let some report := replayReport registration.science raw.tape pins.registration pins.tape raw.report limits
    | throw .report
  return ⟨registration, report⟩

structure OriginalEvidence (pins : Custody) (raw : Originals) (limits : Limits) (result : Replayed) : Prop where
  registration : ∃ document, Grammar.ByteDocument raw.registration document ∧
    Grammar.Admissible limits raw.registration document ∧ decodeRegistration document = some result.registration
  valid : result.registration.Valid
  fitting : ∃ registered protocol request, Grammar.ByteDocument raw.registration registered ∧
    Grammar.ByteDocument raw.protocol protocol ∧ Grammar.ByteDocument raw.fitRequest request ∧
    checkFitting result.registration pins.fitting registered protocol request = some ()
  report : ∃ document, Grammar.ByteDocument raw.report document ∧ Grammar.Admissible limits raw.report document ∧
    checkReport result.registration.science raw.tape pins.registration pins.tape document = some result.report
  campaigns : ReportEvidence result.registration.science raw.tape result.report

theorem replayOriginals_sound {pins raw limits result}
    (accepted : replayOriginals pins raw limits = .ok result) : OriginalEvidence pins raw limits result := by
  unfold replayOriginals at accepted
  cases registrationRead : replayRegistration raw.registration limits with
  | none => simp [registrationRead] at accepted
  | some registration =>
    cases fittingRead : replayFitting registration pins.fitting raw.registration raw.protocol raw.fitRequest limits with
    | none => simp [registrationRead, fittingRead] at accepted
    | some fitted =>
      cases fitted
      cases reportRead : replayReport registration.science raw.tape pins.registration pins.tape raw.report limits with
      | none => simp [registrationRead, fittingRead, reportRead] at accepted
      | some report =>
        have returned : Except.ok (Replayed.mk registration report) =
            (Except.ok result : Except ReplayError Replayed) := by
          simpa only [registrationRead, fittingRead, reportRead] using accepted
        have same := Except.ok.inj returned
        subst result
        obtain ⟨registrationSource, valid⟩ := registration_sound registrationRead
        exact ⟨registrationSource, valid, fitting_sound fittingRead, report_sound reportRead,
          replayReport_evidence reportRead⟩

/-- Both the prospective bound and the realized success implications use
the science decoded from the same original registration and report. -/
theorem OriginalEvidence.coverage {pins raw limits result}
    (checked : OriginalEvidence pins raw limits result)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (result.registration.science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (result.registration.science.posterior.2 : ℝ))
    (refA : ∀ i, ((result.registration.science.gradual.reference i).1 : ℝ) ≤ u i ∧
      u i ≤ ((result.registration.science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((result.registration.science.pulsed.reference i).1 : ℝ) ≤ v i ∧
      v i ≤ ((result.registration.science.pulsed.reference i).2 : ℝ)) :
    (19/20 ≤ 1 - tapeExpect (miss (CoversAll result.registration.science θ u v)) 256 0 0) ∧
    List.Forall₂ (fun (entry : String × ℕ) campaign => campaign.gradual = gradualCount raw.tape entry.2 ∧
      (campaign.success = true → CoversAll result.registration.science θ u v (gradualCount raw.tape entry.2)))
      campaignNames.zipIdx result.report.campaigns :=
  ⟨RegisteredJointConfirmation.coverage result.registration.science checked.valid.1 θ u v post refA refB,
    checked.campaigns.covers checked.valid.1 θ u v post refA refB⟩

/-- An accepted tape replay gives the modeled four-target warrant and
preserves the frozen campaign roster and credited success count. -/
theorem replayOriginals_joint_warrant {pins raw limits result}
    (accepted : replayOriginals pins raw limits = .ok result)
    (θ : ℝ) (u v : Target → ℝ)
    (post : (result.registration.science.posterior.1 : ℝ) ≤ θ ∧ θ ≤ (result.registration.science.posterior.2 : ℝ))
    (refA : ∀ i, ((result.registration.science.gradual.reference i).1 : ℝ) ≤ u i ∧
      u i ≤ ((result.registration.science.gradual.reference i).2 : ℝ))
    (refB : ∀ i, ((result.registration.science.pulsed.reference i).1 : ℝ) ≤ v i ∧
      v i ≤ ((result.registration.science.pulsed.reference i).2 : ℝ)) :
    (19/20 ≤ 1 - tapeExpect (miss (CoversAll result.registration.science θ u v)) 256 0 0) ∧
    result.report.campaigns.length = campaignNames.length ∧
    result.report.successful = result.report.campaigns.countP Campaign.success ∧
    List.Forall₂ (fun (entry : String × ℕ) campaign => campaign.gradual = gradualCount raw.tape entry.2 ∧
      (campaign.success = true → CoversAll result.registration.science θ u v (gradualCount raw.tape entry.2)))
      campaignNames.zipIdx result.report.campaigns := by
  have checked := replayOriginals_sound accepted
  have ⟨bound, containment⟩ := checked.coverage θ u v post refA refB
  have roster : result.report.campaigns.length = campaignNames.length := by
    simpa using checked.campaigns.campaigns.length_eq.symm
  exact ⟨bound, roster, checked.campaigns.successCount, containment⟩

#print axioms registration_sound
#print axioms Registration.Valid.disjoint
#print axioms fitting_sound
#print axioms coverage
#print axioms nominal_count_minimum
#print axioms history_byte_in_tape
#print axioms interval_matches_event
#print axioms reference_containment_sound
#print axioms report_sound
#print axioms replayReport_evidence
#print axioms CampaignEvidence.covers
#print axioms ReportEvidence.covers
#print axioms replayOriginals_sound
#print axioms replayOriginals_joint_warrant
#print axioms OriginalEvidence.coverage

end GeoLean.Statistics.RegisteredJointConfirmation
