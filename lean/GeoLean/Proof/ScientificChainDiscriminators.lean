import GeoLean.Proof.ScientificChainTargetTransport
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Data.List.Forall2

/-! Conditional affine discriminator transport. The original roster commits
to a prediction source and to an error witness. The uniform error bound on the
declared support remains a premise of the result. -/
namespace GeoLean.Proof.ScientificChainDiscriminators

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Wire.Graph (digestSyntax)
open GeoLean.UQ.HistoricalUQ (Interval)
open ScientificChainTargetTransport (inside affineBand expand intersectionBand intersectionBand_sound)

def method : String := "affine-inverse-parameter-bands/v1"

structure ObservationBinding where
  id : String
  observed : Interval
  nominal : Interval
  predictionSource : String
  deriving DecidableEq

structure WorldBinding where
  id : String
  anchor : ℚ
  observations : List ObservationBinding
  deriving DecidableEq

structure Law where
  id : String
  slope : ℚ
  offset : ℚ
  radius : ℚ
  support : Interval
  observed : Interval
  predictionSource : String
  errorWitness : String
  deriving DecidableEq

/-- Check the nominal response in the observation's canonical chart. The
declared law may widen the original prediction error on the larger support. -/
def Law.Matches (law : Law) (anchor : ℚ) (binding : ObservationBinding) : Prop :=
  law.id = binding.id ∧ law.observed = binding.observed ∧ law.predictionSource = binding.predictionSource ∧
  digestSyntax law.predictionSource = true ∧ digestSyntax law.errorWitness = true ∧
  law.support.lower ≤ anchor ∧ anchor ≤ law.support.upper ∧
  binding.nominal.lower ≤ binding.nominal.upper ∧ binding.observed.lower ≤ binding.observed.upper ∧
  2 * (law.slope * anchor + law.offset) = binding.nominal.lower + binding.nominal.upper ∧
  binding.nominal.upper - binding.nominal.lower ≤ 2 * law.radius

instance (law : Law) (anchor : ℚ) (binding : ObservationBinding) : Decidable (law.Matches anchor binding) := by
  unfold Law.Matches
  infer_instance

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def band? (bits : Nat) (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  return ⟨← rational? bits (← field? fields "lower"), ← rational? bits (← field? fields "upper")⟩

private def parseLaw? (bits : Nat) (binding : ObservationBinding) (value : Value) : Option Law := do
  let fields ← object? ["slope", "offset", "error", "parameter_support", "source_digest", "error_witness_digest"] value
  return ⟨binding.id, ← rational? bits (← field? fields "slope"), ← rational? bits (← field? fields "offset"),
    ← rational? bits (← field? fields "error"), ← band? bits (← field? fields "parameter_support"),
    binding.observed, ← text? (← field? fields "source_digest"), ← text? (← field? fields "error_witness_digest")⟩

def readLaw (bits : Nat) (anchor : ℚ) (binding : ObservationBinding) (value : Value) : Option Law := do
  let law ← parseLaw? bits binding value
  if law.Matches anchor binding then some law else none

theorem readLaw_matches {bits anchor binding value law}
    (accepted : readLaw bits anchor binding value = some law) : law.Matches anchor binding := by
  unfold readLaw at accepted
  obtain ⟨parsed, _, bound⟩ := Option.bind_eq_some_iff.mp accepted
  split at bound
  · next valid =>
    cases bound
    exact valid
  · contradiction

def readLaws (bits : Nat) (world : WorldBinding) (value : Value) : Option (List Law) := do
  let names := world.observations.map ObservationBinding.id
  if names.Nodup then
    let fields ← object? names value
    (world.observations.mergeSort (fun a b => a.id ≤ b.id)).mapM fun observation => do
      readLaw bits world.anchor observation (← field? fields observation.id)
  else none

/-- Select exactly one law for every original observation of every original
world. Missing or extra keys refuse at their nesting level. -/
def readRoster (bits : Nat) (raw : Value) (worlds : List WorldBinding) : Option (List (String × List Law)) := do
  let names := worlds.map WorldBinding.id
  if names.Nodup then
    let fields ← object? names raw
    worlds.mapM fun world => do
      return (world.id, ← readLaws bits world (← field? fields world.id))
  else none

private theorem option_mapM_forall₂ {α β : Type} {f : α → Option β} {rel : α → β → Prop}
    (link : ∀ a b, f a = some b → rel a b) {inputs : List α} {outputs : List β}
    (accepted : inputs.mapM f = some outputs) : List.Forall₂ rel inputs outputs := by
  induction inputs generalizing outputs with
  | nil =>
    have empty : ([] : List β) = outputs := Option.some.inj accepted
    subst outputs
    exact .nil
  | cons a tail ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨b, bh, rest⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨bs, bsh, returned⟩ := Option.bind_eq_some_iff.mp rest
    have outputEq : b :: bs = outputs := Option.some.inj returned
    subst outputs
    exact .cons (link a b bh) (ih bsh)

theorem readLaws_match {bits world value laws} (accepted : readLaws bits world value = some laws) :
    (world.observations.map ObservationBinding.id).Nodup ∧
    List.Forall₂ (fun observation law => law.Matches world.anchor observation)
      (world.observations.mergeSort (fun a b => a.id ≤ b.id)) laws := by
  by_cases unique : (world.observations.map ObservationBinding.id).Nodup
  · simp only [readLaws, if_pos unique] at accepted
    obtain ⟨fields, _, choices⟩ := Option.bind_eq_some_iff.mp accepted
    refine ⟨unique, option_mapM_forall₂ ?_ choices⟩
    intro observation law checked
    obtain ⟨raw, _, bound⟩ := Option.bind_eq_some_iff.mp checked
    exact readLaw_matches bound
  · simp [readLaws, unique] at accepted

theorem readRoster_matches {bits raw worlds roster} (accepted : readRoster bits raw worlds = some roster) :
    (worlds.map WorldBinding.id).Nodup ∧ List.Forall₂ (fun (world : WorldBinding) (entry : String × List Law) =>
      entry.1 = world.id ∧ (world.observations.map ObservationBinding.id).Nodup ∧
      List.Forall₂ (fun observation law => law.Matches world.anchor observation)
        (world.observations.mergeSort (fun a b => a.id ≤ b.id)) entry.2) worlds roster := by
  by_cases unique : (worlds.map WorldBinding.id).Nodup
  · simp only [readRoster, if_pos unique] at accepted
    obtain ⟨fields, _, choices⟩ := Option.bind_eq_some_iff.mp accepted
    refine ⟨unique, option_mapM_forall₂ ?_ choices⟩
    intro world entry checked
    obtain ⟨original, _, choices⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨laws, acceptedLaws, published⟩ := Option.bind_eq_some_iff.mp choices
    have eq : (world.id, laws) = entry := Option.some.inj published
    subst entry
    exact ⟨rfl, readLaws_match acceptedLaws⟩
  · simp [readRoster, unique] at accepted

structure Check where
  id : String
  prediction : Interval
  permitted : Option Interval
  deriving DecidableEq

structure Conditioning where
  checks : List Check
  domain : Option Interval
  compatible : Bool
  deriving DecidableEq

def affinePreimage (slope offset : ℚ) (band : Interval) : Interval :=
  let first := (band.lower - offset) / slope
  let last := (band.upper - offset) / slope
  ⟨min first last, max first last⟩

def responseBand (domain : Interval) (law : Law) : Interval :=
  expand (affineBand law.slope law.offset domain) law.radius

def permittedBand (domain : Interval) (law : Law) : Option Interval :=
  if law.slope = 0 then
    if GeoLean.UQ.HistoricalUQ.overlaps (responseBand domain law) law.observed then some domain else none
  else
    intersectionBand domain (affinePreimage law.slope law.offset (expand law.observed law.radius))

def Law.Covers (law : Law) (domain : Interval) : Prop :=
  law.support.lower ≤ domain.lower ∧ domain.lower ≤ domain.upper ∧ domain.upper ≤ law.support.upper

instance (law : Law) (domain : Interval) : Decidable (law.Covers domain) := by
  unfold Law.Covers
  infer_instance

def check (domain : Interval) (law : Law) : Option Check :=
  if law.Covers domain then some ⟨law.id, responseBand domain law, permittedBand domain law⟩ else none

private def intersectPermitted (current : Option Interval) (report : Check) : Option Interval := do
  intersectionBand (← current) (← report.permitted)

/-- Each law must cover the entire incoming post-fit band. Report each
per-law preimage on that same band, then intersect them on one parameter.
`none` is a refusal when the supplied error support does not cover the band. -/
def condition (domain : Option Interval) (laws : List Law) : Option Conditioning := do
  let some start := domain | return ⟨[], none, false⟩
  let checks ← laws.mapM (check start)
  let retained := checks.foldl intersectPermitted (some start)
  return ⟨checks, retained, retained.isSome⟩

/-- A reading at a parameter lies in the observed band and satisfies the
original law's uniform error premise for that same parameter. -/
def Law.Agrees (law : Law) (parameter : ℝ) : Prop :=
  ∃ reading, inside law.observed reading ∧
    |reading - ((law.slope : ℝ) * parameter + law.offset)| ≤ (law.radius : ℝ)

theorem widenedObservation_sound {law : Law} {parameter : ℝ} (agrees : law.Agrees parameter) :
    inside (expand law.observed law.radius) ((law.slope : ℝ) * parameter + law.offset) := by
  obtain ⟨reading, ⟨lo, hi⟩, residual⟩ := agrees
  obtain ⟨under, over⟩ := abs_le.mp residual
  simp only [inside, expand, Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith only [lo, over], by linarith only [hi, under]⟩

/-- The extrema swap under a negative slope. The constant case is handled
separately because it keeps or rejects the whole original domain. -/
theorem affinePreimage_sound (slope offset : ℚ) {band : Interval} {parameter : ℝ}
    (nonzero : slope ≠ 0) (fits : inside band ((slope : ℝ) * parameter + offset)) :
    inside (affinePreimage slope offset band) parameter := by
  have h : (slope : ℝ) ≠ 0 := by exact_mod_cast nonzero
  obtain ⟨lo, hi⟩ := fits
  simp only [inside, affinePreimage, Rat.cast_min, Rat.cast_max, Rat.cast_div, Rat.cast_sub]
  rcases lt_or_gt_of_ne h with negative | positive
  · have lower := (div_le_iff_of_neg' negative).mpr
      (show (slope : ℝ) * parameter ≤ (band.upper : ℝ) - offset by linarith only [hi])
    have upper := (le_div_iff_of_neg negative).mpr
      (show (band.lower : ℝ) - offset ≤ parameter * (slope : ℝ) by
        rw [mul_comm parameter (slope : ℝ)]; linarith only [lo])
    exact ⟨(min_le_right _ _).trans lower, upper.trans (le_max_left _ _)⟩
  · have lower := (div_le_iff₀ positive).mpr
      (show (band.lower : ℝ) - offset ≤ parameter * (slope : ℝ) by
        rw [mul_comm parameter (slope : ℝ)]; linarith only [lo])
    have upper := (le_div_iff₀ positive).mpr
      (show parameter * (slope : ℝ) ≤ (band.upper : ℝ) - offset by
        rw [mul_comm parameter (slope : ℝ)]; linarith only [hi])
    exact ⟨(min_le_left _ _).trans lower, upper.trans (le_max_right _ _)⟩

theorem permittedBand_sound {domain : Interval} {law : Law} {parameter : ℝ}
    (contained : inside domain parameter) (agrees : law.Agrees parameter) :
    ∃ band, permittedBand domain law = some band ∧ inside band parameter := by
  have bounded := widenedObservation_sound agrees
  by_cases constant : law.slope = 0
  · have lo : ((law.observed.lower - law.radius : ℚ) : ℝ) ≤ (law.offset : ℝ) := by
      simpa [constant, expand] using bounded.1
    have hi : (law.offset : ℝ) ≤ ((law.observed.upper + law.radius : ℚ) : ℝ) := by
      simpa [constant, expand] using bounded.2
    have loQ : law.observed.lower - law.radius ≤ law.offset := by exact_mod_cast lo
    have hiQ : law.offset ≤ law.observed.upper + law.radius := by exact_mod_cast hi
    have overlap : GeoLean.UQ.HistoricalUQ.overlaps (responseBand domain law) law.observed := by
      simp [GeoLean.UQ.HistoricalUQ.overlaps, responseBand, affineBand, expand, constant]
      exact ⟨by linarith only [hiQ], by linarith only [loQ]⟩
    exact ⟨domain, by simp [permittedBand, constant, overlap], contained⟩
  · have preimage := affinePreimage_sound law.slope law.offset constant bounded
    simpa only [permittedBand, if_neg constant] using intersectionBand_sound contained preimage

theorem check_covers {domain : Interval} {law : Law} {result : Check}
    (accepted : check domain law = some result) : law.Covers domain := by
  unfold check at accepted
  split at accepted
  · rename_i coverage
    exact coverage
  · contradiction

private theorem check_preserves {domain : Interval} {law : Law} {result : Check} {parameter : ℝ}
    (accepted : check domain law = some result) (contained : inside domain parameter) (agrees : law.Agrees parameter) :
    ∃ band, result.permitted = some band ∧ inside band parameter := by
  simp only [check, if_pos (check_covers accepted)] at accepted
  cases accepted
  exact permittedBand_sound contained agrees

private theorem checks_preserve {domain : Interval} {laws : List Law} {checks : List Check} {parameter : ℝ}
    (accepted : laws.mapM (check domain) = some checks) (contained : inside domain parameter)
    (agrees : ∀ law ∈ laws, law.Agrees parameter) :
    ∀ report ∈ checks, ∃ band, report.permitted = some band ∧ inside band parameter := by
  induction laws generalizing checks with
  | nil =>
    have empty : ([] : List Check) = checks := Option.some.inj accepted
    subst checks
    simp
  | cons law rest ih =>
    rw [List.mapM_cons] at accepted
    obtain ⟨head, headOk, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨tail, tailOk, returned⟩ := Option.bind_eq_some_iff.mp remaining
    have listEq : head :: tail = checks := Option.some.inj returned
    subst checks
    intro report member
    rcases List.mem_cons.mp member with rfl | member
    · exact check_preserves headOk contained (agrees law List.mem_cons_self)
    · exact ih tailOk (fun row present => agrees row (List.mem_cons_of_mem _ present)) report member

private theorem intersection_retains {domain : Interval} {checks : List Check} {parameter : ℝ}
    (contained : inside domain parameter)
    (fits : ∀ report ∈ checks, ∃ band, report.permitted = some band ∧ inside band parameter) :
    ∃ band, checks.foldl intersectPermitted (some domain) = some band ∧ inside band parameter := by
  induction checks generalizing domain with
  | nil => exact ⟨domain, rfl, contained⟩
  | cons head tail ih =>
    obtain ⟨permitted, headOk, headFits⟩ := fits head List.mem_cons_self
    obtain ⟨narrowed, next, still⟩ := intersectionBand_sound contained headFits
    obtain ⟨band, tailOk, kept⟩ := ih still (fun row present => fits row (List.mem_cons_of_mem _ present))
    refine ⟨band, ?_, kept⟩
    have narrowedOk : intersectPermitted (some domain) head = some narrowed := by
      simpa [intersectPermitted, headOk] using next
    simpa only [List.foldl_cons, narrowedOk] using tailOk

/-- The admitted conditioning result retains any one parameter satisfying
every original law's declared residual premise. Distinct observations may
depend on each other. An empty returned domain excludes all such parameters. -/
theorem condition_preserves {domain : Interval} {laws : List Law} {result : Conditioning} {parameter : ℝ}
    (accepted : condition (some domain) laws = some result) (contained : inside domain parameter)
    (agrees : ∀ law ∈ laws, law.Agrees parameter) :
    ∃ band, result.domain = some band ∧ result.compatible = true ∧ inside band parameter := by
  simp only [condition] at accepted
  obtain ⟨checks, checked, published⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨band, kept, includes⟩ := intersection_retains contained (checks_preserve checked contained agrees)
  rw [← Option.some.inj published]
  exact ⟨band, kept, by simp [kept], includes⟩

section Examples

private def predictionPin : String := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
private def witnessPin : String := "sha256:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"

private def exampleLaw (slope offset error source witness : String) : Value :=
  .object [("slope", .string slope), ("offset", .string offset), ("error", .string error),
    ("parameter_support", .object [("lower", .string "0/1"), ("upper", .string "10/1")]),
    ("source_digest", .string source), ("error_witness_digest", .string witness)]

private def marker : ObservationBinding := ⟨"marker", ⟨3, 3⟩, ⟨1, 3⟩, predictionPin⟩
private def trend : ObservationBinding := ⟨"trend", ⟨3, 3⟩, ⟨4, 4⟩, predictionPin⟩
private def markerLaw : Law := ⟨"marker", 1, 0, 1, ⟨0, 10⟩, marker.observed, predictionPin, witnessPin⟩
private def trendLaw : Law := ⟨"trend", -1, 6, 0, ⟨0, 10⟩, trend.observed, predictionPin, witnessPin⟩
private def originalRoster : Value := .object [("world", .object [
  ("trend", exampleLaw "-1/1" "6/1" "0/1" predictionPin witnessPin),
  ("marker", exampleLaw "1/1" "0/1" "1/1" predictionPin witnessPin)])]

#guard decide (readRoster 64 originalRoster [⟨"world", 2, [trend, marker]⟩] =
    some [("world", [markerLaw, trendLaw])])

example : readRoster 64 originalRoster [⟨"world", 2, [marker]⟩] = none := by decide +kernel

example : (readLaw 64 2 marker (exampleLaw "1/1" "0/1" "1/1" witnessPin predictionPin)).isNone =
    true := by decide +kernel

example : (readLaw 64 2 marker (exampleLaw "1/1" "1/1" "1/1" predictionPin witnessPin)).isNone =
    true := by decide +kernel

example : (readLaw 64 2 marker (exampleLaw "1/1" "0/1" "1/1" predictionPin "unbound")).isNone =
    true := by decide +kernel

example : condition (some ⟨0, 10⟩) [markerLaw, trendLaw] = some
    ⟨[⟨"marker", ⟨-1, 11⟩, some ⟨2, 4⟩⟩, ⟨"trend", ⟨-4, 6⟩, some ⟨3, 3⟩⟩], some ⟨3, 3⟩, true⟩ := by
  decide +kernel

-- Both individual preimages are nonempty, but no single parameter fits both.
example : condition (some ⟨0, 10⟩) [markerLaw, { trendLaw with observed := ⟨1, 1⟩ }] = some
    ⟨[⟨"marker", ⟨-1, 11⟩, some ⟨2, 4⟩⟩, ⟨"trend", ⟨-4, 6⟩, some ⟨5, 5⟩⟩], none, false⟩ := by
  decide +kernel

example : condition (some ⟨0, 11⟩) [markerLaw, trendLaw] = none := by decide +kernel

example : permittedBand ⟨0, 10⟩ { markerLaw with slope := 0, offset := 3 } = some ⟨0, 10⟩ := by decide +kernel

example : permittedBand ⟨0, 10⟩ { markerLaw with slope := 0 } = none := by decide +kernel

end Examples

#print axioms readLaw_matches
#print axioms readRoster_matches
#print axioms affinePreimage_sound
#print axioms check_covers
#print axioms condition_preserves

end GeoLean.Proof.ScientificChainDiscriminators
