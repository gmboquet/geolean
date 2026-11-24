import GeoLean.Statistics.E2EFossilCounts
import GeoLean.General.TemporalTargetSource
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Tactic

namespace GeoLean.Statistics.E2EChronologyObservations

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.E2EFossilCounts (OriginalCountRow decimalCell? plainCsv)
open scoped BigOperators

private def fields? : Value → Option (List (String × Value))
  | .object entries => some entries
  | _ => none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

structure DateGroup where
  name : String
  partition : String
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr

structure DateRow where
  name : String
  group : DateGroup
  deriving DecidableEq, Repr

structure Roster where
  rows : List DateRow
  groups : List DateGroup
  deriving DecidableEq, Repr

def DateGroup.size (group : DateGroup) : ℕ := group.upper - group.lower + 1

def DateGroup.ageMass (group : DateGroup) : ℚ := 1 / (group.size : ℚ)

def DateGroup.mean (group : DateGroup) : ℚ := (group.lower : ℚ) + ((group.size : ℚ)-1)/2

def DateGroup.variance (group : DateGroup) : ℚ := ((group.size : ℚ)^2 - 1)/12

def DateGroup.ageAt (group : DateGroup) (index : Fin group.size) : ℝ :=
  (group.lower : ℝ) + (index.val : ℝ)

/-- The controlled original group uses a uniform draw over its inclusive integer band. -/
noncomputable def DateGroup.ageIndexPMF (group : DateGroup) : PMF (Fin group.size) :=
  letI : Nonempty (Fin group.size) := ⟨⟨0, by simp [DateGroup.size]⟩⟩
  PMF.uniformOfFintype _

noncomputable def DateGroup.agePMF (group : DateGroup) : PMF ℝ :=
  group.ageIndexPMF.map group.ageAt

theorem DateGroup.ageIndexPMF_mass (group : DateGroup) (index : Fin group.size) :
    group.ageIndexPMF index = (group.size : ENNReal)⁻¹ := by
  letI : Nonempty (Fin group.size) := ⟨⟨0, by simp [DateGroup.size]⟩⟩
  simp [DateGroup.ageIndexPMF]

theorem DateGroup.agePMF_support {group : DateGroup} (ordered : group.lower ≤ group.upper) :
    group.agePMF.support ⊆ Set.Icc (group.lower : ℝ) (group.upper : ℝ) := by
  intro age supported
  rw [DateGroup.agePMF, PMF.support_map] at supported
  obtain ⟨index, _, rfl⟩ := supported
  have inside : index.val < group.upper - group.lower + 1 := index.isLt
  constructor
  · unfold DateGroup.ageAt
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  · have exactUpper : group.lower + index.val ≤ group.upper := by omega
    unfold DateGroup.ageAt
    exact_mod_cast exactUpper

/-- Two dates in the same original group use one shared age draw. -/
noncomputable def DateGroup.sharedAgePMF (group : DateGroup) : PMF (ℝ × ℝ) :=
  group.agePMF.map (fun age => (age, age))

theorem DateGroup.sharedAgePMF_support (group : DateGroup) :
    ∀ pair ∈ group.sharedAgePMF.support, pair.1 = pair.2 := by
  intro pair member
  rw [DateGroup.sharedAgePMF, PMF.support_map] at member
  obtain ⟨_, _, rfl⟩ := member
  rfl

def Roster.fittedScale (roster : Roster) : ℚ :=
  ((roster.groups.filter fun group => group.partition != "confirmation").map DateGroup.ageMass).prod

private def dateRow (cells : List String) : Option DateRow := do
  let [name, part, lo, hi, law, unit, group, origin] := cells | none
  guard (law = "uniform_discrete_integer" ∧ unit = "years_BP" ∧ origin = "controlled" ∧
    !name.isEmpty ∧ !group.isEmpty)
  let lower ← decimalCell? lo
  let upper ← decimalCell? hi
  guard (lower ≤ upper ∧ upper ≤ 10000000)
  return ⟨name,⟨group,part,lower,upper⟩⟩

def reconstruct (protocol : Value) (source : List UInt8) : Option Roster := do
  let root ← fields? protocol
  let model ← fields? (← field? root "model")
  let chronology ← object? ["bp_definition","dependence","epoch","law"] (← field? model "chronology")
  literal? "years_BP" (← field? chronology "epoch")
  literal? "uniform_discrete_integer over each inclusive age_min_bp/age_max_bp interval"
    (← field? chronology "law")
  literal? "Records sharing shared_error_group use one common age draw; partitions never share a group."
    (← field? chronology "dependence")
  literal? "Years before the protocol reference epoch; conversion to CE is forbidden without a separately versioned epoch map."
    (← field? chronology "bp_definition")
  let parts ← fields? (← field? root "partitions")
  let cells ← plainCsv source ["chronology_id","partition","age_min_bp","age_max_bp",
    "age_law","unit","shared_error_group","origin"]
  let rows ← cells.mapM dateRow
  guard ((rows.map DateRow.name).Nodup)
  for part in ["fit","calibration","confirmation"] do
    let fields ← fields? (← field? parts part)
    let roster ← array? text? (← field? fields "chronology_ids")
    guard (List.Perm roster ((rows.filter fun row => row.group.partition == part).map DateRow.name))
  guard (rows.all fun row => ["fit","calibration","confirmation"].contains row.group.partition)
  let groups := (rows.map DateRow.group).eraseDups
  guard ((groups.map DateGroup.name).Nodup)
  return ⟨rows,groups⟩

def comesFrom (roster : Roster) (fossils : List OriginalCountRow) : Bool :=
  fossils.all fun fossil => roster.rows.any fun date =>
    date.name == fossil.observation.ageGroup && date.group.partition == fossil.observation.partition

#print axioms DateGroup.ageIndexPMF_mass
#print axioms DateGroup.agePMF_support

namespace EpochFrame

open GeoLean.General.TemporalTargetSource
  (Axis Interval Target TargetKey decodeTarget decodeTarget_valid decodeInterval digest? timeDimension convert)

private def bpPin := "sha256:55032b0cc6f533ede920ba2dda5ef7a93a68f170047f20f62c8b3c7cf08b445b"
private def bpYear : Axis := ⟨"BP1950-year/v1", .year, .reverse, 1950, bpPin⟩
private def bpKiloyear : Axis := ⟨"BP1950-kyr/v1", .kiloyear, .reverse, 1950, bpPin⟩
private def ceYear : Axis := ⟨"calendar-CE-year/v1", .year, .forward, 0,
  "sha256:cc13c65df120c1e5e898f37952dd06f1837afd77ed1b55fe1fa43d2dd924794d"⟩

def calendarYear (age : ℚ) : ℚ := bpYear.toCanonical age

theorem calendarYear_eq (age : ℚ) : calendarYear age = 1950 - age := by
  simp [calendarYear, bpYear, Axis.toCanonical, Axis.sign, Axis.scale, sub_eq_add_neg]

noncomputable def calendarYearReal (age : ℝ) : ℝ := bpYear.toCanonicalReal age

theorem calendarYearReal_cast (age : ℚ) :
    calendarYearReal (age : ℝ) = (calendarYear age : ℝ) :=
  bpYear.toCanonicalReal_rational age

theorem calendar_order (first second : ℚ) :
    calendarYear first < calendarYear second ↔ second < first := by
  simp only [calendarYear_eq]
  constructor <;> intro h <;> linarith

private def checkEpoch (value : Value) : Option Unit := do
  let fields ← object? ["format", "id", "reference_epoch_ce", "bp_meaning", "canonical_meaning",
    "applies_to", "dimensionless_model_time_calibration_established", "empirical_calibration_established",
    "identity"] value
  literal? "scicert-e2e-bp1950-ce-epoch-map/0.1" (← field? fields "format")
  literal? "BP1950-CE/v1" (← field? fields "id")
  literal? "1950/1" (← field? fields "reference_epoch_ce")
  literal? "years before 1950 CE" (← field? fields "bp_meaning")
  literal? "years-CE/v1" (← field? fields "canonical_meaning")
  literal? "chronology nominal-age targets only" (← field? fields "applies_to")
  let .bool false ← field? fields "dimensionless_model_time_calibration_established" | none
  let .bool false ← field? fields "empirical_calibration_established" | none
  literal? "sha256:ce2ff8747f997fdfe5e30d3799be28fdfc6eb6fbef857a18ef9b73194e1c3884"
    (← field? fields "identity")

private structure PublishedTarget where
  target : Target
  identity : String
  valid : target.Valid

private def publishedTarget (value : Value) : Option PublishedTarget := do
  let keys := ["id", "kind", "dimension", "scale", "axis", "support", "operator"]
  let fields ← object? (keys ++ ["canonical_support", "identity"]) value
  match decoded : decodeTarget (.object (fields.filter fun row => keys.contains row.1)) with
  | none => none
  | some target =>
    let support ← decodeInterval (← field? fields "canonical_support")
    guard (support = target.canonicalSupport)
    return ⟨target, ← digest? (← field? fields "identity"), decodeTarget_valid decoded⟩

def originalTarget (original : DateRow) : Target :=
  ⟨"target:chronology/" ++ original.name, .nominalAge, timeDimension,
    1, some bpYear, ⟨original.group.lower, original.group.upper⟩, none⟩

structure DateCoordinates (original : DateRow) where
  identity : String
  bp : Target
  ce : Target
  kiloyear : Target
  roundtrip : Target
  bp_exact : bp = originalTarget original
  bp_valid : bp.Valid
  ce_valid : ce.Valid
  kiloyear_valid : kiloyear.Valid
  roundtrip_valid : roundtrip.Valid
  ce_key : ce.key = bp.key
  kiloyear_key : kiloyear.key = bp.key
  roundtrip_exact : roundtrip = bp
  ce_conversion : convert bp ceYear = some ce
  kiloyear_conversion : convert bp bpKiloyear = some kiloyear

/-- Retain the same four representations used by controlled-study replay. -/
def checkDateCoordinates (original : DateRow) (value : Value) : Option (DateCoordinates original) := do
  let row ← object? ["chronology_id", "partition", "shared_error_group", "bp_year", "ce_year",
    "bp_kiloyear", "roundtrip_bp_year", "target_identity", "observation_support_preserved"] value
  literal? original.name (← field? row "chronology_id")
  literal? original.group.partition (← field? row "partition")
  literal? original.group.name (← field? row "shared_error_group")
  let .bool true ← field? row "observation_support_preserved" | none
  let ⟨bp, bpId, bpValid⟩ ← publishedTarget (← field? row "bp_year")
  let ⟨ce, ceId, ceValid⟩ ← publishedTarget (← field? row "ce_year")
  let ⟨kyr, kyrId, kyrValid⟩ ← publishedTarget (← field? row "bp_kiloyear")
  let ⟨roundtrip, roundtripId, roundtripValid⟩ ← publishedTarget (← field? row "roundtrip_bp_year")
  literal? bpId (← field? row "target_identity")
  if exact : bp = originalTarget original ∧ ceId = bpId ∧ kyrId = bpId ∧ roundtripId = bpId then
    if converted : convert bp ceYear = some ce ∧ convert bp bpKiloyear = some kyr then
      let kyrCE ← convert kyr ceYear
      if returned : convert kyrCE bpYear = some roundtrip ∧ roundtrip = bp then
        if keys : ce.key = bp.key ∧ kyr.key = bp.key then
          return ⟨bpId, bp, ce, kyr, roundtrip, exact.1, bpValid, ceValid, kyrValid,
            roundtripValid, keys.1, keys.2, returned.2, converted.1, converted.2⟩
        else none
      else none
    else none
  else none

private def checkDate (original : DateRow) (value : Value) : Option (String × String) :=
  (checkDateCoordinates original value).map fun row => (original.name, row.identity)

theorem checkDate_projection {original value row} (accepted : checkDateCoordinates original value = some row) :
    checkDate original value = some (original.name, row.identity) := by
  simp [checkDate, accepted]

theorem DateCoordinates.canonical_support {original : DateRow} (checked : DateCoordinates original) :
    checked.bp = originalTarget original ∧
      checked.ce.canonicalSupport = checked.bp.canonicalSupport ∧
      checked.kiloyear.canonicalSupport = checked.bp.canonicalSupport ∧
      checked.roundtrip.canonicalSupport = checked.bp.canonicalSupport :=
  ⟨checked.bp_exact, congrArg TargetKey.canonicalSupport checked.ce_key,
    congrArg TargetKey.canonicalSupport checked.kiloyear_key,
    congrArg Target.canonicalSupport checked.roundtrip_exact⟩

theorem DateCoordinates.real_support {original : DateRow} (checked : DateCoordinates original) :
    checked.bp = originalTarget original ∧ checked.ce.realSupport = checked.bp.realSupport ∧
      checked.kiloyear.realSupport = checked.bp.realSupport ∧
      checked.roundtrip.realSupport = checked.bp.realSupport := by
  obtain ⟨source, ce, kiloyear, _⟩ := checked.canonical_support
  refine ⟨source, ?_, ?_, congrArg Target.realSupport checked.roundtrip_exact⟩
  · rw [checked.ce.realSupport_canonical checked.ce_valid.2.2.1,
      checked.bp.realSupport_canonical checked.bp_valid.2.2.1, ce]
  · rw [checked.kiloyear.realSupport_canonical checked.kiloyear_valid.2.2.1,
      checked.bp.realSupport_canonical checked.bp_valid.2.2.1, kiloyear]

theorem DateCoordinates.original_age_law {original : DateRow} (checked : DateCoordinates original) :
    checked.bp.axis = some bpYear ∧ original.group.agePMF.support ⊆ checked.bp.support.realSupport := by
  have ordered := checked.bp_valid.2.2.1
  rw [checked.bp_exact] at ordered ⊢
  change (original.group.lower : ℚ) ≤ (original.group.upper : ℚ) at ordered
  have naturalOrder : original.group.lower ≤ original.group.upper := by exact_mod_cast ordered
  refine ⟨rfl, ?_⟩
  simpa only [originalTarget, Interval.realSupport, Rat.cast_natCast] using
    DateGroup.agePMF_support naturalOrder

private theorem converted_axis {source : Target} {destination : Axis} {result : Target}
    (accepted : convert source destination = some result) : result.axis = some destination := by
  cases original : source.axis with
  | none => simp [convert, original] at accepted
  | some axis =>
    simp only [convert, original, Option.some.injEq] at accepted
    exact congrArg Target.axis accepted.symm

theorem DateCoordinates.canonical_group_law {original : DateRow} (checked : DateCoordinates original) :
    let law : MeasureTheory.Measure ℝ := original.group.agePMF.toMeasure
    checked.bp.axis = some bpYear ∧ checked.ce.axis = some ceYear ∧ checked.kiloyear.axis = some bpKiloyear ∧
      MeasureTheory.Measure.map ceYear.toCanonicalReal
        (MeasureTheory.Measure.map (bpYear.convertReal ceYear) law) =
          MeasureTheory.Measure.map bpYear.toCanonicalReal law ∧
      MeasureTheory.Measure.map bpKiloyear.toCanonicalReal
        (MeasureTheory.Measure.map (bpYear.convertReal bpKiloyear) law) =
          MeasureTheory.Measure.map bpYear.toCanonicalReal law :=
  ⟨checked.original_age_law.1, converted_axis checked.ce_conversion,
    converted_axis checked.kiloyear_conversion, bpYear.map_canonical_converted_law ceYear _,
    bpYear.map_canonical_converted_law bpKiloyear _⟩

private structure DateInputs (roster : Roster) where
  rows : List (DateRow × Value)
  original : rows.map Prod.fst = roster.rows

private def readDateRows (context : Value) (roster : Roster) : Option (DateInputs roster) := do
  let .object fields := context | none
  literal? "scicert-e2e-scientific-context/0.1" (← field? fields "format")
  literal? "e2e-geoscience/v1" (← field? fields "case_id")
  checkEpoch (← field? fields "epoch_map")
  let .array dates ← field? fields "chronology" | none
  if lengths : dates.length = roster.rows.length then
    return ⟨roster.rows.zip dates, List.map_fst_zip (Nat.le_of_eq lengths.symm)⟩
  else none

structure AcceptedDate where
  original : DateRow
  coordinates : DateCoordinates original

def AcceptedDate.identityProjection (date : AcceptedDate) : String × String :=
  (date.original.name, date.coordinates.identity)

theorem AcceptedDate.shared_age_law (first second : AcceptedDate)
    (shared : first.original.group = second.original.group) :
    let joint := first.original.group.sharedAgePMF
    (∀ pair ∈ joint.support, pair.1 = pair.2) ∧
      joint.map Prod.fst = first.original.group.agePMF ∧
      joint.map Prod.snd = second.original.group.agePMF := by
  refine ⟨first.original.group.sharedAgePMF_support, ?_, ?_⟩
  · rw [DateGroup.sharedAgePMF, PMF.map_comp]
    exact PMF.map_id _
  · rw [DateGroup.sharedAgePMF, PMF.map_comp, ← shared]
    exact PMF.map_id _

private def retainDate (row : DateRow × Value) : Option AcceptedDate :=
  (checkDateCoordinates row.1 row.2).map (AcceptedDate.mk row.1)

/-- The same checked roster now retains its exact per-row temporal evidence. -/
def replayCoordinates (context : Value) (roster : Roster) : Option (List AcceptedDate) := do
  let rows ← readDateRows context roster
  rows.rows.mapM retainDate

def replay (context : Value) (roster : Roster) : Option (List (String × String)) := do
  let rows ← readDateRows context roster
  rows.rows.mapM fun row => checkDate row.1 row.2

private theorem project_retained_dates (rows : List (DateRow × Value)) :
    (rows.mapM retainDate).map (List.map AcceptedDate.identityProjection) =
      rows.mapM (fun row => checkDate row.1 row.2) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases decoded : checkDateCoordinates row.1 row.2 with
    | none => simp [List.mapM_cons, retainDate, checkDate, decoded]
    | some accepted =>
      have head := checkDate_projection decoded
      cases tail : rows.mapM retainDate <;>
        simp [List.mapM_cons, retainDate, decoded, head, ← ih, tail, AcceptedDate.identityProjection]

theorem replayCoordinates_projection (context : Value) (roster : Roster) :
    (replayCoordinates context roster).map (List.map AcceptedDate.identityProjection) =
      replay context roster := by
  cases decoded : readDateRows context roster with
  | none => simp [replayCoordinates, replay, decoded]
  | some rows =>
    simpa [replayCoordinates, replay, decoded] using project_retained_dates rows.rows

private theorem retained_original {input result} (accepted : retainDate input = some result) :
    result.original = input.1 := by
  unfold retainDate at accepted
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp accepted
  cases same
  rfl

private theorem retained_date_order {inputs : List (DateRow × Value)} {results : List AcceptedDate}
    (accepted : inputs.mapM retainDate = some results) :
    results.map AcceptedDate.original = inputs.map Prod.fst := by
  induction inputs generalizing results with
  | nil =>
    have empty : results = [] := by simpa using accepted.symm
    simp [empty]
  | cons input rest ih =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at accepted
    obtain ⟨head, headAdmitted, tail, tailAdmitted, rfl⟩ := accepted
    simp [retained_original headAdmitted, ih tailAdmitted]

theorem replayCoordinates_original_order {context roster results}
    (accepted : replayCoordinates context roster = some results) :
    results.map AcceptedDate.original = roster.rows := by
  cases decoded : readDateRows context roster with
  | none => simp [replayCoordinates, decoded] at accepted
  | some input =>
    have retained : input.rows.mapM retainDate = some results := by
      simpa [replayCoordinates, decoded] using accepted
    exact (retained_date_order retained).trans input.original

theorem replayCoordinates_actual_support {context roster results}
    (accepted : replayCoordinates context roster = some results) :
    results.map AcceptedDate.original = roster.rows ∧
      ∀ row ∈ results, row.coordinates.bp = originalTarget row.original ∧
        row.coordinates.ce.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.kiloyear.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.roundtrip.realSupport = row.coordinates.bp.realSupport :=
  ⟨replayCoordinates_original_order accepted, fun row _ => row.coordinates.real_support⟩

def replayOriginalCoordinates (roster : Roster) (bytes : List UInt8) (limits : Limits) :
    Option (List AcceptedDate) :=
  decodeBytes (fun context => replayCoordinates context roster) bytes limits

/-- The exact original context bytes retain their admitted grammar and date support. -/
theorem replayOriginalCoordinates_support {roster bytes limits results}
    (accepted : replayOriginalCoordinates roster bytes limits = some results) :
    (∃ context, Grammar.ByteDocument bytes context ∧ Grammar.Admissible limits bytes context ∧
      replayCoordinates context roster = some results) ∧
      results.map AcceptedDate.original = roster.rows ∧
      ∀ row ∈ results, row.coordinates.bp = originalTarget row.original ∧
        row.coordinates.ce.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.kiloyear.realSupport = row.coordinates.bp.realSupport ∧
        row.coordinates.roundtrip.realSupport = row.coordinates.bp.realSupport := by
  obtain ⟨context, grammar, admitted, replayed⟩ := decodeBytes_sound accepted
  exact ⟨⟨context, grammar, admitted, replayed⟩, replayCoordinates_actual_support replayed⟩

#print axioms checkDate_projection
#print axioms DateCoordinates.canonical_support
#print axioms DateCoordinates.real_support
#print axioms DateCoordinates.original_age_law
#print axioms DateCoordinates.canonical_group_law
#print axioms AcceptedDate.shared_age_law
#print axioms replayCoordinates_projection
#print axioms replayCoordinates_original_order
#print axioms replayCoordinates_actual_support
#print axioms replayOriginalCoordinates_support

end EpochFrame

theorem comesFrom_sound {roster : Roster} {fossils : List OriginalCountRow}
    (bound : comesFrom roster fossils = true) :
    ∀ fossil ∈ fossils, ∃ date ∈ roster.rows,
      date.name = fossil.observation.ageGroup ∧ date.group.partition = fossil.observation.partition := by
  intro fossil member
  unfold comesFrom at bound
  have found := List.all_eq_true.mp bound fossil member
  obtain ⟨date,present,linked⟩ := List.any_eq_true.mp found
  have equalities : date.name = fossil.observation.ageGroup ∧
      date.group.partition = fossil.observation.partition := by simpa using linked
  exact ⟨date,present,equalities⟩

private theorem indexSum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem squareSum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℚ)^2) = (n : ℚ) * ((n : ℚ) - 1) * (2*(n : ℚ) - 1) / 6 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

theorem mean_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, ((group.lower : ℚ) + (i : ℚ))) / (group.size : ℚ) =
      group.mean := by
  have positive : 0 < group.size := by simp [DateGroup.size]
  have nonzero : (group.size : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  rw [Finset.sum_add_distrib,indexSum]
  simp only [DateGroup.mean,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  field_simp [nonzero]
  <;> ring

namespace EpochFrame

theorem calendar_mean_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, calendarYear ((group.lower : ℚ) + (i : ℚ))) / (group.size : ℚ) =
      calendarYear group.mean := by
  have positive : 0 < group.size := by simp [DateGroup.size]
  have nonzero : (group.size : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  simp only [calendarYear_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [sub_div, mean_formula]
  field_simp [nonzero] <;> ring

#print axioms calendar_order
#print axioms calendar_mean_formula

end EpochFrame

/-- Translation to the first integer leaves the variance unchanged. This sum
is the second centered moment of the uniform draw on the inclusive support. -/
theorem variance_formula (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, ((i : ℚ) - ((group.size : ℚ)-1)/2)^2) /
      (group.size : ℚ) = group.variance := by
  let n := group.size
  let center : ℚ := ((n : ℚ)-1)/2
  have expanded : (∑ i ∈ Finset.range n, ((i : ℚ) - center)^2) =
      ∑ i ∈ Finset.range n, ((i : ℚ)^2 - (2*center)*(i : ℚ) + center^2) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  have positive : 0 < n := by simp [n,DateGroup.size]
  have nonzero : (n : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
  change (∑ i ∈ Finset.range n, ((i : ℚ) - center)^2) / (n : ℚ) = ((n : ℚ)^2-1)/12
  rw [expanded,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,indexSum,squareSum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  dsimp only [center]
  field_simp [nonzero]
  <;> ring

/-- For a single common age draw the covariance matrix on its copies has
every entry equal to the group variance. Its quadratic form is nonnegative. -/
theorem shared_covariance_psd (group : DateGroup) (coefficients : List ℚ) :
    0 ≤ group.variance * coefficients.sum ^ 2 := by
  rw [← variance_formula]
  exact mul_nonneg (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (by positivity)) (sq_nonneg _)

private def DateGroup.centeredIndex (group : DateGroup) (index : ℕ) : ℚ :=
  (index : ℚ) - ((group.size : ℚ) - 1) / 2

private theorem centeredIndex_sum_zero (group : DateGroup) :
    (∑ i ∈ Finset.range group.size, group.centeredIndex i) = 0 := by
  simp only [DateGroup.centeredIndex, Finset.sum_sub_distrib, indexSum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Project the declared uniform product onto two group coordinates. A repeated
coordinate uses the same draw, while distinct coordinates range over their rectangle. -/
def registeredPairCovariance (first second : DateGroup) : ℚ :=
  if first = second then
    (∑ i ∈ Finset.range first.size, (first.centeredIndex i)^2) / (first.size : ℚ)
  else
    (∑ i ∈ Finset.range first.size, ∑ j ∈ Finset.range second.size,
      first.centeredIndex i * second.centeredIndex j) / ((first.size : ℚ) * second.size)

def registeredCovarianceEntry (first second : DateGroup) : ℚ :=
  if first = second then first.variance else 0

theorem registeredPairCovariance_eq (first second : DateGroup) :
    registeredPairCovariance first second = registeredCovarianceEntry first second := by
  by_cases common : first = second
  · subst second
    simpa only [registeredPairCovariance, registeredCovarianceEntry, if_pos rfl, DateGroup.centeredIndex]
      using variance_formula first
  · have zero (i : ℕ) : (∑ j ∈ Finset.range second.size,
        first.centeredIndex i * second.centeredIndex j) = 0 := by
      rw [← Finset.mul_sum, centeredIndex_sum_zero, mul_zero]
    simp [registeredPairCovariance, registeredCovarianceEntry, common, zero]

def registeredCovarianceTable (groups : List DateGroup) : List (List ℚ) :=
  groups.map fun first => groups.map fun second => registeredCovarianceEntry first second

theorem registeredCovarianceTable_eq (groups : List DateGroup) :
    (groups.map fun first => groups.map fun second => registeredPairCovariance first second) =
      registeredCovarianceTable groups := by
  simp only [registeredCovarianceTable, registeredPairCovariance_eq]

/-- Shared draws produce a positive semidefinite covariance on the dated
records, including repeated copies of a group. -/
theorem registeredCovariance_psd {ι : Type*} [Fintype ι]
    (group : ι → DateGroup) (weight : ι → ℚ) :
    0 ≤ ∑ i, ∑ j, weight i * weight j * registeredPairCovariance (group i) (group j) := by
  let groups := Finset.univ.image group
  let w := fun g i => if group i = g then weight i else 0
  have splitEntry (i j : ι) :
      weight i * weight j * registeredPairCovariance (group i) (group j) =
        ∑ g ∈ groups, (w g i * w g j) * g.variance := by
    rw [Finset.sum_eq_single (group i)]
    · rw [registeredPairCovariance_eq]
      by_cases equal : group i = group j
      · simp [w, registeredCovarianceEntry, equal]
      · simp [w, registeredCovarianceEntry, equal, Ne.symm equal]
    · intro g _ notGroup
      simp [w, Ne.symm notGroup]
    · intro absent
      exact (absent (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
  simp_rw [splitEntry]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := groups)]
  refine Finset.sum_nonneg (fun g _ => ?_)
  have diagonal : (∑ j, ∑ i, (w g i * w g j) * g.variance) =
      g.variance * (∑ i, w g i)^2 := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]
    ring
  rw [diagonal]
  have nonnegative : 0 ≤ g.variance := by simpa using shared_covariance_psd g [1]
  exact mul_nonneg nonnegative (sq_nonneg _)

#print axioms comesFrom_sound
#print axioms mean_formula
#print axioms variance_formula
#print axioms shared_covariance_psd
#print axioms registeredCovarianceTable_eq
#print axioms registeredCovariance_psd

end GeoLean.Statistics.E2EChronologyObservations
