import GeoLean.Statistics.ChronologyAffineCells

/-! Original chronology input for the version 2 stratigraphic projection.
The host binds SHA-256 identities to the byte documents. The decoder recovers
calendar coordinates, the complete cell roster, and the labelled constraints. -/
namespace GeoLean.Statistics.ChronologyOriginals

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Scientific
open AffineMeasurementOriginals (Fields Document read readFiles readFiles_sound)
open ChronologyAffineCells (DateBand Plane rectangle)

private def alnum (c : Char) : Bool :=
  decide (('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z') ∨ ('0' ≤ c ∧ c ≤ '9'))

private def id? (v : Value) : Option String := do
  let .string name := v | none
  let head :: tail := name.toList | none
  guard (alnum head && name.length ≤ 128 &&
    tail.all (fun c => alnum c || ['_', '.', ':', '/', '-'].contains c))
  return name

private def pin? (v : Value) : Option String := do
  let .string pin := v | none
  guard (Measures.digestSyntax pin)
  return pin

private def entries? (v : Value) (minimum maximum : Nat) : Option (List Value) := do
  let .array entries := v | none
  guard (minimum ≤ entries.length ∧ entries.length ≤ maximum)
  return entries

private def dictionary? (v : Value) : Option Fields := do
  let .object fields := v | none
  let keys := fields.map Prod.fst
  guard (!keys.isEmpty && keys.length ≤ 32 && keys.all (fun k => (id? (.string k)).isSome))
  guard keys.Nodup
  return fields

private def pair? (v : Value) : Option (ℚ × ℚ) := do
  let .array [a,b] := v | none
  return (← rational? 96 a, ← rational? 96 b)

private def interval? (v : Value) : Option (ℚ × ℚ) := do
  let (lower, upper) ← pair? v
  guard (lower ≤ upper)
  return (lower, upper)

private def axis? : Value → Option (ℚ × ℚ)
  | .string "calendar-year-BP1950" => some (0, 1)
  | .string "calendar-kyr-BP1950" => some (0, 1000)
  | .string "calendar-Myr-BP1950" => some (0, 1000000)
  | .string "year-CE" => some (1950, -1)
  | _ => none

private def pointInAxis (axis : ℚ × ℚ) (x : ℚ) : ℚ := axis.1 + axis.2 * x

private def affineInAxis (axis shape : ℚ × ℚ) : ℚ × ℚ :=
  (pointInAxis axis shape.1, axis.2 * shape.2)

private def atParameter (affine : ℚ × ℚ) (y : ℚ) : ℚ := affine.1 + affine.2 * y

structure Location where
  name : String
  «section» : String
  depth : ℚ
  side : String
  family : String
  deriving DecidableEq

private def location? (v : Value) : Option Location := do
  let f ← object? ["id","section","depth","side","family"] v
  let name ← id? (← field? f "id")
  let selectedSection ← id? (← field? f "section")
  let depth ← rational? 96 (← field? f "depth")
  let .string side ← field? f "side" | none
  guard (["unique","shallower","deeper"].contains side)
  let family ← id? (← field? f "family")
  return ⟨name, selectedSection, depth, side, family⟩

private structure Segment where
  depth : ℚ × ℚ
  startAge : ℚ × ℚ
  endAge : ℚ × ℚ
  contact : String
  depth_positive : depth.1 < depth.2

private def segmentFields? (axis : ℚ × ℚ) (v : Value) : Option Segment := do
  let f ← object? ["depth","start_age","end_age","contact"] v
  let depth ← interval? (← field? f "depth")
  if positive : depth.1 < depth.2 then
    let startAge := affineInAxis axis (← pair? (← field? f "start_age"))
    let endAge := affineInAxis axis (← pair? (← field? f "end_age"))
    let .string contact ← field? f "contact" | none
    return ⟨depth, startAge, endAge, contact, positive⟩
  else none

private def segment? (axis domain : ℚ × ℚ) (v : Value) : Option Segment :=
  (segmentFields? axis v).filter fun segment => decide
    (atParameter segment.startAge domain.1 ≤ atParameter segment.endAge domain.1 ∧
      atParameter segment.startAge domain.2 ≤ atParameter segment.endAge domain.2)

private def atParameterReal (affine : ℚ × ℚ) (parameter : ℝ) : ℝ :=
  (affine.1 : ℝ) + (affine.2 : ℝ) * parameter

theorem segment_order_on_support {axis domain : ℚ × ℚ} {original : Value} {segment : Segment}
    (accepted : segment? axis domain original = some segment) {parameter : ℝ}
    (support : (domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (domain.2 : ℝ)) :
    atParameterReal segment.startAge parameter ≤ atParameterReal segment.endAge parameter := by
  have endpoints : atParameter segment.startAge domain.1 ≤ atParameter segment.endAge domain.1 ∧
      atParameter segment.startAge domain.2 ≤ atParameter segment.endAge domain.2 :=
    of_decide_eq_true (Option.filter_eq_some_iff.mp accepted).2
  unfold atParameterReal
  apply ChronologyAffineCells.affine_order_on_interval ?_ ?_ support
  · exact_mod_cast endpoints.1
  · exact_mod_cast endpoints.2

private def connected (domain : ℚ × ℚ) (a b : Segment) : Bool :=
  decide (a.depth.2 = b.depth.1 ∧
    ((b.contact = "continuous" ∧ a.endAge = b.startAge) ∨
     (b.contact = "hiatus" ∧ atParameter a.endAge domain.1 < atParameter b.startAge domain.1 ∧
      atParameter a.endAge domain.2 < atParameter b.startAge domain.2)))

theorem connected_on_support {domain : ℚ × ℚ} {first second : Segment}
    (accepted : connected domain first second = true) {parameter : ℝ}
    (support : (domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (domain.2 : ℝ)) :
    first.depth.2 = second.depth.1 ∧
      ((second.contact = "continuous" ∧
        atParameterReal first.endAge parameter = atParameterReal second.startAge parameter) ∨
       (second.contact = "hiatus" ∧
        atParameterReal first.endAge parameter < atParameterReal second.startAge parameter)) := by
  have contact : first.depth.2 = second.depth.1 ∧
      ((second.contact = "continuous" ∧ first.endAge = second.startAge) ∨
       (second.contact = "hiatus" ∧
         atParameter first.endAge domain.1 < atParameter second.startAge domain.1 ∧
         atParameter first.endAge domain.2 < atParameter second.startAge domain.2)) := by
    simpa [connected] using accepted
  obtain ⟨depth, continuous | hiatus⟩ := contact
  · exact ⟨depth, Or.inl ⟨continuous.1, congrArg (fun age => atParameterReal age parameter) continuous.2⟩⟩
  · refine ⟨depth, Or.inr ⟨hiatus.1, ?_⟩⟩
    unfold atParameterReal
    apply ChronologyAffineCells.affine_strict_order_on_interval ?_ ?_ support
    · exact_mod_cast hiatus.2.1
    · exact_mod_cast hiatus.2.2

private def profileSegments? (axis domain : ℚ × ℚ) (v : Value) : Option (List Segment) := do
  let original ← entries? v 1 64
  original.mapM (segment? axis domain)

private def profileContacts (domain : ℚ × ℚ) : List Segment → Bool
  | [] => false
  | head :: rest =>
    head.contact == "top" && ((head :: rest).zip rest).all (fun (first, second) => connected domain first second)

private def profile? (axis domain : ℚ × ℚ) (v : Value) : Option (List Segment) :=
  (profileSegments? axis domain v).filter (profileContacts domain)

private theorem decoded_entry_from_list {Input Output : Type} {decode : Input → Option Output}
    {originals : List Input} {decoded : List Output} (parsed : originals.mapM decode = some decoded) :
    ∀ entry ∈ decoded, ∃ original ∈ originals, decode original = some entry := by
  induction originals generalizing decoded with
  | nil => simp_all
  | cons original rest induction =>
    simp [List.mapM_cons, Option.bind_eq_some_iff] at parsed
    obtain ⟨head, first, tail, remaining, rfl⟩ := parsed
    intro entry member
    simp only [List.mem_cons] at member
    rcases member with rfl | member
    · exact ⟨original, List.mem_cons_self, first⟩
    · obtain ⟨item, found, admitted⟩ := induction remaining entry member
      exact ⟨item, List.mem_cons_of_mem _ found, admitted⟩

theorem original_profile_chronology {axis domain : ℚ × ℚ} {original : Value} {profile : List Segment}
    (accepted : profile? axis domain original = some profile) {parameter : ℝ}
    (support : (domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (domain.2 : ℝ)) :
    (∀ segment ∈ profile, atParameterReal segment.startAge parameter ≤ atParameterReal segment.endAge parameter) ∧
      ∀ adjacent ∈ profile.zip profile.tail,
        adjacent.1.depth.2 = adjacent.2.depth.1 ∧
          ((adjacent.2.contact = "continuous" ∧
            atParameterReal adjacent.1.endAge parameter = atParameterReal adjacent.2.startAge parameter) ∨
           (adjacent.2.contact = "hiatus" ∧
            atParameterReal adjacent.1.endAge parameter < atParameterReal adjacent.2.startAge parameter)) := by
  obtain ⟨segments, contacts⟩ := Option.filter_eq_some_iff.mp accepted
  have originalSegments : ∃ entries, entries? original 1 64 = some entries ∧
      entries.mapM (segment? axis domain) = some profile := by
    simpa [profileSegments?, Option.bind_eq_some_iff] using segments
  obtain ⟨entries, _, originalParsed⟩ := originalSegments
  constructor
  · intro segment member
    obtain ⟨_, _, admitted⟩ := decoded_entry_from_list originalParsed segment member
    exact segment_order_on_support admitted support
  · cases profile with
    | nil => simp [profileContacts] at contacts
    | cons head rest =>
      have exactContacts : ((head :: rest).zip rest).all
          (fun (first, second) => connected domain first second) = true :=
        (Bool.and_eq_true_iff.mp contacts).2
      intro pair member
      exact connected_on_support (List.all_eq_true.mp exactContacts _ member) support

private abbrev Sections := List (String × List Segment)

private structure Archive where
  parameter : String
  domain : ℚ × ℚ
  histories : List (String × Sections)

private structure ArchiveInputs where
  parameter : String
  domain : ℚ × ℚ
  axis : ℚ × ℚ
  histories : List Value

private def archiveInputs? (v : Value) : Option ArchiveInputs := do
  let f ← object? ["format","time_axis","depth_axis","deposition_parameter","parameter_range","histories"] v
  literal? "scicert-joint-age-depth-histories/1" (← field? f "format")
  literal? "metre-positive-down" (← field? f "depth_axis")
  let axis ← axis? (← field? f "time_axis")
  let parameter ← id? (← field? f "deposition_parameter")
  let domain ← interval? (← field? f "parameter_range")
  let histories ← entries? (← field? f "histories") 1 16
  return ⟨parameter, domain, axis, histories⟩

private def historyInput? (value : Value) : Option (String × List (String × Value)) := do
  let row ← object? ["id","sections"] value
  let name ← id? (← field? row "id")
  let sections ← dictionary? (← field? row "sections")
  return (name, sections)

private def profileEntry? (axis domain : ℚ × ℚ) (entry : String × Value) :
    Option (String × List Segment) :=
  (profile? axis domain entry.2).map (fun profile => (entry.1, profile))

private def history? (axis domain : ℚ × ℚ) (value : Value) : Option (String × Sections) := do
  let (name, original) ← historyInput? value
  return (name, ← original.mapM (profileEntry? axis domain))

private def archiveHistories? (input : ArchiveInputs) : Option (List (String × Sections)) :=
  (input.histories.mapM (history? input.axis input.domain)).filter
    (fun histories => decide (histories.map Prod.fst).Nodup)

private def archive? (v : Value) : Option Archive := do
  let input ← archiveInputs? v
  let histories ← archiveHistories? input
  return ⟨input.parameter, input.domain, histories⟩

private theorem lookup_original_pair {Output : Type} {key : String} {value : Output}
    {rows : List (String × Output)} (selected : rows.lookup key = some value) : (key,value) ∈ rows := by
  induction rows with
  | nil => simp at selected
  | cons row rest induction =>
    rcases row with ⟨name, item⟩
    by_cases same : key = name
    · subst name
      have exactItem : item = value := by simpa [List.lookup] using selected
      subst item
      exact List.mem_cons_self
    · have mismatch : (key == name) = false := by
        cases compared : key == name with
        | false => rfl
        | true => exact False.elim (same (beq_iff_eq.mp compared))
      have tail : rest.lookup key = some value := by simpa [List.lookup, mismatch] using selected
      exact List.mem_cons_of_mem _ (induction tail)

theorem selected_archive_profile_source {original : Value} {archive : Archive}
    {historyName sectionName : String} {sections : Sections} {profile : List Segment}
    (accepted : archive? original = some archive)
    (selectedHistory : archive.histories.lookup historyName = some sections)
    (selectedSection : sections.lookup sectionName = some profile) :
    ∃ input originalHistory originalSections rawSection,
      archiveInputs? original = some input ∧ archive.domain = input.domain ∧
      originalHistory ∈ input.histories ∧
      history? input.axis input.domain originalHistory = some (historyName, sections) ∧
      historyInput? originalHistory = some (historyName, originalSections) ∧
      (sectionName, rawSection) ∈ originalSections ∧
      profile? input.axis input.domain rawSection = some profile := by
  simp [archive?, Option.bind_eq_some_iff] at accepted
  obtain ⟨input, originalRead, histories, historiesRead, rfl⟩ := accepted
  have parsed := (Option.filter_eq_some_iff.mp historiesRead).1
  obtain ⟨originalHistory, member, originalChecked⟩ :=
    decoded_entry_from_list parsed _ (lookup_original_pair selectedHistory)
  have decodedHistory := originalChecked
  simp [history?, Option.bind_eq_some_iff] at decodedHistory
  obtain ⟨_, originalSections, originalInput, sectionsChecked, _, rfl⟩ := decodedHistory
  obtain ⟨originalSection, originalMember, sectionChecked⟩ :=
    decoded_entry_from_list sectionsChecked _ (lookup_original_pair selectedSection)
  obtain ⟨originalProfile, profileChecked, exactProfile⟩ := Option.map_eq_some_iff.mp sectionChecked
  have profileExact : originalProfile = profile := congrArg Prod.snd exactProfile
  have nameExact : originalSection.1 = sectionName := congrArg Prod.fst exactProfile
  have pairExact : originalSection = (sectionName, originalSection.2) := Prod.ext nameExact rfl
  refine ⟨input, originalHistory, originalSections, originalSection.2,
    originalRead, rfl, member, originalChecked, originalInput, ?_, ?_⟩
  · rwa [← pairExact]
  · rwa [← profileExact]

theorem selected_archive_profile_chronology {original : Value} {archive : Archive}
    {historyName sectionName : String} {sections : Sections} {profile : List Segment}
    (accepted : archive? original = some archive)
    (selectedHistory : archive.histories.lookup historyName = some sections)
    (selectedSection : sections.lookup sectionName = some profile) {parameter : ℝ}
    (support : (archive.domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (archive.domain.2 : ℝ)) :
    (∀ segment ∈ profile, atParameterReal segment.startAge parameter ≤ atParameterReal segment.endAge parameter) ∧
      ∀ adjacent ∈ profile.zip profile.tail,
        adjacent.1.depth.2 = adjacent.2.depth.1 ∧
          ((adjacent.2.contact = "continuous" ∧
            atParameterReal adjacent.1.endAge parameter = atParameterReal adjacent.2.startAge parameter) ∨
           (adjacent.2.contact = "hiatus" ∧
            atParameterReal adjacent.1.endAge parameter < atParameterReal adjacent.2.startAge parameter)) := by
  obtain ⟨input, _, _, _, _, exactDomain, _, _, _, _, admitted⟩ :=
    selected_archive_profile_source accepted selectedHistory selectedSection
  rw [exactDomain] at support
  exact original_profile_chronology admitted support

private noncomputable def interpolateAgeReal (segment : Segment) (depth parameter : ℝ) : ℝ :=
  let start := atParameterReal segment.startAge parameter
  let finish := atParameterReal segment.endAge parameter
  let fraction := (depth - (segment.depth.1 : ℝ)) / ((segment.depth.2 : ℝ) - (segment.depth.1 : ℝ))
  start + fraction * (finish - start)

theorem segment_interpolated_age_bounds {segment : Segment} {depth parameter : ℝ}
    (extent : segment.depth.1 < segment.depth.2)
    (within : (segment.depth.1 : ℝ) ≤ depth ∧ depth ≤ (segment.depth.2 : ℝ))
    (ordered : atParameterReal segment.startAge parameter ≤ atParameterReal segment.endAge parameter) :
    atParameterReal segment.startAge parameter ≤ interpolateAgeReal segment depth parameter ∧
      interpolateAgeReal segment depth parameter ≤ atParameterReal segment.endAge parameter := by
  let denominator : ℝ := (segment.depth.2 : ℝ) - (segment.depth.1 : ℝ)
  let numerator : ℝ := depth - (segment.depth.1 : ℝ)
  have positive : 0 < denominator := sub_pos.mpr (by exact_mod_cast extent)
  have nonnegative : 0 ≤ numerator / denominator := div_nonneg (sub_nonneg.mpr within.1) positive.le
  have atMostOne : numerator / denominator ≤ 1 := by
    rw [div_le_iff₀ positive, one_mul]
    exact sub_le_sub_right within.2 _
  have gap := sub_nonneg.mpr ordered
  have lower := mul_nonneg nonnegative gap
  have upper := mul_le_mul_of_nonneg_right atMostOne gap
  unfold interpolateAgeReal
  change _ ≤ _ + numerator / denominator * _ ∧ _ + numerator / denominator * _ ≤ _
  constructor <;> linarith

theorem original_segment_interpolated_age_bounds {axis domain : ℚ × ℚ} {original : Value}
    {segment : Segment} (accepted : segment? axis domain original = some segment)
    {depth parameter : ℝ}
    (within : (segment.depth.1 : ℝ) ≤ depth ∧ depth ≤ (segment.depth.2 : ℝ))
    (support : (domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (domain.2 : ℝ)) :
    atParameterReal segment.startAge parameter ≤ interpolateAgeReal segment depth parameter ∧
      interpolateAgeReal segment depth parameter ≤ atParameterReal segment.endAge parameter :=
  segment_interpolated_age_bounds segment.depth_positive within (segment_order_on_support accepted support)

private def coversDepth (loc : Location) (segment : Segment) : Bool :=
  decide (segment.depth.1 ≤ loc.depth ∧ loc.depth ≤ segment.depth.2)

private def allowsHiatusSide (loc : Location) : List Segment → Bool
  | [_, downstream] => downstream.contact != "hiatus" || loc.side != "unique"
  | _ => true

private def onSelectedSide (loc : Location) (segment : Segment) : Bool :=
  if loc.side = "shallower" then decide (segment.depth.1 < loc.depth)
  else if loc.side = "deeper" then decide (loc.depth < segment.depth.2) else true

private def sampleSegment (sections : Sections) (loc : Location) : Option Segment := do
  let profile ← sections.lookup loc.section
  let covering := profile.filter (coversDepth loc)
  if allowsHiatusSide loc covering then
    (covering.filter (onSelectedSide loc)).head?
  else none

theorem sampleSegment_source {sections : Sections} {loc : Location} {chosen : Segment}
    (selected : sampleSegment sections loc = some chosen) :
    ∃ profile, sections.lookup loc.section = some profile ∧ chosen ∈ profile ∧
      chosen.depth.1 ≤ loc.depth ∧ loc.depth ≤ chosen.depth.2 ∧
      allowsHiatusSide loc (profile.filter (coversDepth loc)) = true ∧ onSelectedSide loc chosen = true := by
  cases named : sections.lookup loc.section with
  | none => simp [sampleSegment, named] at selected
  | some profile =>
    by_cases permitted : allowsHiatusSide loc (profile.filter (coversDepth loc)) = true
    · have head : ((profile.filter (coversDepth loc)).filter (onSelectedSide loc)).head? =
          some chosen := by simpa [sampleSegment, named, permitted] using selected
      have checkedSide := List.mem_filter.mp (List.mem_of_head? head)
      have checkedDepth := List.mem_filter.mp checkedSide.1
      have bounded := of_decide_eq_true checkedDepth.2
      exact ⟨profile, rfl, checkedDepth.1, bounded.1, bounded.2, permitted, checkedSide.2⟩
    · simp [sampleSegment, named, permitted] at selected

private def ageCoefficients (loc : Location) (chosen : Segment) : ℚ × ℚ :=
  let t := (loc.depth - chosen.depth.1) / (chosen.depth.2 - chosen.depth.1)
  let start := chosen.startAge
  let finish := chosen.endAge
  (start.1 + t * (finish.1 - start.1), start.2 + t * (finish.2 - start.2))

theorem ageCoefficients_real (loc : Location) (chosen : Segment) (parameter : ℝ) :
    atParameterReal (ageCoefficients loc chosen) parameter =
      interpolateAgeReal chosen (loc.depth : ℝ) parameter := by
  simp only [ageCoefficients, interpolateAgeReal, atParameterReal,
    Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div]
  ring

private def sampleAge (sections : Sections) (loc : Location) : Option (ℚ × ℚ) :=
  (sampleSegment sections loc).map (ageCoefficients loc)

theorem sampleAge_source {sections : Sections} {loc : Location} {coefficients : ℚ × ℚ}
    (sampled : sampleAge sections loc = some coefficients) :
    ∃ chosen profile, sampleSegment sections loc = some chosen ∧
      sections.lookup loc.section = some profile ∧ chosen ∈ profile ∧
      chosen.depth.1 ≤ loc.depth ∧ loc.depth ≤ chosen.depth.2 ∧
      coefficients = ageCoefficients loc chosen := by
  obtain ⟨chosen, selection, generated⟩ := Option.map_eq_some_iff.mp sampled
  obtain ⟨profile, named, member, lower, upper, _, _⟩ := sampleSegment_source selection
  exact ⟨chosen, profile, selection, named, member, lower, upper, generated.symm⟩

theorem sampleAge_original_bounds {original : Value} {archive : Archive} {historyName : String}
    {sections : Sections} {loc : Location} {coefficients : ℚ × ℚ}
    (accepted : archive? original = some archive)
    (selectedHistory : archive.histories.lookup historyName = some sections)
    (sampled : sampleAge sections loc = some coefficients) {parameter : ℝ}
    (support : (archive.domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (archive.domain.2 : ℝ)) :
    ∃ chosen profile, sampleSegment sections loc = some chosen ∧
      sections.lookup loc.section = some profile ∧ chosen ∈ profile ∧
      atParameterReal chosen.startAge parameter ≤ atParameterReal coefficients parameter ∧
      atParameterReal coefficients parameter ≤ atParameterReal chosen.endAge parameter := by
  obtain ⟨chosen, profile, selected, named, member, lower, upper, rfl⟩ := sampleAge_source sampled
  have ordered := (selected_archive_profile_chronology accepted selectedHistory named support).1 chosen member
  have within : (chosen.depth.1 : ℝ) ≤ (loc.depth : ℝ) ∧ (loc.depth : ℝ) ≤ (chosen.depth.2 : ℝ) :=
    ⟨by exact_mod_cast lower, by exact_mod_cast upper⟩
  refine ⟨chosen, profile, selected, named, member, ?_⟩
  rw [ageCoefficients_real]
  exact segment_interpolated_age_bounds chosen.depth_positive within ordered

/-- Read the original age-depth archive and location through the same decoders as reconstruction. -/
def sampleOriginalArchive (archiveBytes locationBytes : List UInt8) (historyName : String) :
    Option (ℚ × ℚ) := do
  let archive ← archive? (← read archiveBytes)
  let location ← location? (← read locationBytes)
  let sections ← archive.histories.lookup historyName
  sampleAge sections location

structure RegisteredSample where
  location : Location
  segmentDepth : ℚ × ℚ
  incomingContact : String
  calibrationParameter : String
  parameterSupport : ℚ × ℚ
  coefficients : ℚ × ℚ
  deriving DecidableEq

/-- Recover the checked original location, segment geometry and full
calibration support with the sampled age in older-positive calendar years. -/
def sampleRegisteredArchive (archiveBytes locationBytes : List UInt8) (historyName : String) :
    Option RegisteredSample := do
  let archive ← archive? (← read archiveBytes)
  let location ← location? (← read locationBytes)
  let sections ← archive.histories.lookup historyName
  let chosen ← sampleSegment sections location
  return ⟨location, chosen.depth, chosen.contact, archive.parameter, archive.domain, ageCoefficients location chosen⟩

theorem sampleRegisteredArchive_projects {archiveBytes locationBytes historyName result}
    (accepted : sampleRegisteredArchive archiveBytes locationBytes historyName = some result) :
    sampleOriginalArchive archiveBytes locationBytes historyName = some result.coefficients := by
  simp [sampleRegisteredArchive, Option.bind_eq_some_iff] at accepted
  obtain ⟨archiveValue, archiveRead, archive, archiveExact, locationValue, locationRead, location,
    locationExact, sections, selected, chosen, returned, rfl⟩ := accepted
  simp [sampleOriginalArchive, archiveRead, archiveExact, locationRead, locationExact, selected, sampleAge, returned]

private structure Calibration where
  parameter : String
  knots : List ℚ
  groups : List (String × List ℚ)

private def calibration? (v : Value) : Option Calibration := do
  let f ← object? ["format","axis","calibration_parameter","knots","groups"] v
  literal? "scicert-shared-calibration-curve/1" (← field? f "format")
  literal? "calendar-year-BP1950" (← field? f "axis")
  let parameter ← id? (← field? f "calibration_parameter")
  let knots ← (← entries? (← field? f "knots") 2 32).mapM (rational? 96)
  guard (knots.Pairwise (· < ·))
  let groups ← (← dictionary? (← field? f "groups")).mapM fun (name, raw) => do
    let offsets ← array? (rational? 96) raw
    guard (offsets.length = knots.length)
    return (name, offsets)
  return ⟨parameter, knots, groups⟩

private structure Control where
  pin : String
  role : String
  location : Location
  group : String
  observed : ℚ × ℚ

private def control? (files : Fields) (curve : Calibration) (v : Value) : Option Control := do
  let f ← object? ["id","source","role"] v
  let name ← id? (← field? f "id")
  let pin ← pin? (← field? f "source")
  let .string role ← field? f "role" | none
  guard (["fit","withheld","tuned"].contains role)
  let raw ← object? ["format","location","axis","observation","group"] (← files.lookup pin)
  literal? "scicert-joint-dated-control/1" (← field? raw "format")
  let location ← location? (← field? raw "location")
  guard (location.name = name)
  let group ← id? (← field? raw "group")
  guard (curve.groups.lookup group).isSome
  let axis ← axis? (← field? raw "axis")
  let (lower, upper) ← interval? (← field? raw "observation")
  let a := pointInAxis axis lower
  let b := pointInAxis axis upper
  return ⟨pin, role, location, group, (min a b, max a b)⟩

private def selectWithheld (controls : List Control) (events : List Location)
    (selected : List String) : Option (List Control) := do
  guard (selected.length ≤ 64 ∧ selected.Nodup)
  let excluded := ((controls.filter fun c => c.role != "withheld").map fun c => c.location.family) ++
    events.map Location.family
  let result ← selected.mapM fun name =>
    controls.find? (fun c => c.location.name == name && c.role == "withheld" && !excluded.contains c.location.family)
  guard (result.map (fun c => c.location.family)).Nodup
  return result

abbrev LabelledPlane := List String × Plane

structure Cell where
  index : Nat
  fitRows : List LabelledPlane
  withheldRows : List LabelledPlane
  deriving DecidableEq

structure EventAge where
  location : Location
  yearsBP : ℚ × ℚ
  deriving DecidableEq

structure History where
  name : String
  events : List EventAge
  cells : List Cell
  deriving DecidableEq

structure Reconstruction where
  calibration : String
  deposition : String
  histories : List History
  deriving DecidableEq

private def band? (curve : Calibration) (ages : List (String × (ℚ × ℚ))) (i : Nat) (x0 x1 : ℚ)
    (c : Control) : Option (List LabelledPlane) := do
  let offsets ← curve.groups.lookup c.group
  let left ← offsets[i]?
  let right ← offsets[i+1]?
  let slope := (right - left) / (x1 - x0)
  let (ageBase, ageSlope) ← ages.lookup c.location.name
  let band : DateBand := ⟨ageBase, ageSlope, left - slope * x0, slope, c.observed.1, c.observed.2⟩
  return List.zipWith (fun side row => (["dated-control", c.location.name, side], row))
    ["lower","upper"] band.rows

private def cells? (curve : Calibration) (domain : ℚ × ℚ) (ages : List (String × (ℚ × ℚ)))
    (fitted withheld : List Control) : Option (List Cell) :=
  (List.range (curve.knots.length - 1)).mapM fun i => do
    let x0 ← curve.knots[i]?
    let x1 ← curve.knots[i+1]?
    let bounds := [
      ["chronology-bound","calibration","upper"], ["chronology-bound","calibration","lower"],
      ["chronology-bound","deposition","upper"], ["chronology-bound","deposition","lower"]]
    let fit ← fitted.mapM (band? curve ages i x0 x1)
    let held ← withheld.mapM (band? curve ages i x0 x1)
    return ⟨i, bounds.zip (rectangle x0 x1 domain.1 domain.2) ++ fit.flatten, held.flatten⟩

private def contrast? (names : List String) (v : Value) : Option String := do
  let row ← object? ["id","left","right"] v
  let name ← id? (← field? row "id")
  let left ← id? (← field? row "left")
  let right ← id? (← field? row "right")
  guard (names.contains left && names.contains right && left != right)
  return name

/-- The request and its entire original attachment inventory determine the
chronological affine rows and event curves. The selected withheld names come
from the separate composed study request. An empty selection emits fit rows. -/
def reconstructValues (request : Value) (files : Fields) (selected : List String)
    (released : Option (String × String)) : Option Reconstruction := do
  let q ← object? ["format","request_id","model","calibration","controls","events","contrasts"] request
  literal? "scicert-joint-chronology-request/1" (← field? q "format")
  let _ ← id? (← field? q "request_id")
  let modelPin ← pin? (← field? q "model")
  let curvePin ← pin? (← field? q "calibration")
  let model ← archive? (← files.lookup modelPin)
  let curve ← calibration? (← files.lookup curvePin)
  guard (model.parameter != curve.parameter)
  let events ← (← entries? (← field? q "events") 1 32).mapM location?
  let names := events.map Location.name
  guard names.Nodup
  let contrasts ← (← entries? (← field? q "contrasts") 1 32).mapM (contrast? names)
  guard contrasts.Nodup
  let registered ← entries? (← field? q "controls") 1 64
  let (roster, selected) ← match released with
    | none => some (registered, selected)
    | some (name, pin) => do
      guard (selected.isEmpty && registered.length < 64)
      let entry := Value.object [("id", .string name), ("source", .string pin), ("role", .string "withheld")]
      pure (registered ++ [entry], [name])
  let controls ← roster.mapM (control? files curve)
  guard (controls.map (fun c => c.location.name)).Nodup
  let pins := modelPin :: curvePin :: controls.map Control.pin
  guard (pins.Nodup ∧ (files.map Prod.fst).Perm pins)
  let fitted := controls.filter (fun c => c.role == "fit")
  guard (!fitted.isEmpty)
  let withheld ← selectWithheld controls events selected
  guard (model.histories.length * (curve.knots.length - 1) *
      (controls.length + events.length + contrasts.length) ≤ 32768)
  let histories ← model.histories.mapM fun (name, sections) => do
    let controlAges ← controls.mapM fun c => do
      return (c.location.name, ← sampleAge sections c.location)
    let eventAges ← events.mapM fun e => do
      return EventAge.mk e (← sampleAge sections e)
    let cells ← cells? curve model.domain controlAges fitted withheld
    return History.mk name eventAges cells
  return ⟨curve.parameter, model.parameter, histories⟩

def reconstruct (request : List UInt8) (files : List (String × List UInt8)) (selected : List String)
    (released : Option (String × String)) : Option Reconstruction := do
  reconstructValues (← read request) (← readFiles files) selected released

private theorem document_of_read {bytes value} (h : read bytes = some value) : Document bytes value := by
  obtain ⟨parsed, doc, adm, same⟩ := decodeBytes_sound h
  cases same
  exact ⟨doc, adm⟩

theorem selected_archive_profile_original_bytes {bytes : List UInt8} {original : Value}
    {archive : Archive} {historyName sectionName : String} {sections : Sections} {profile : List Segment}
    (decoded : read bytes = some original) (accepted : archive? original = some archive)
    (selectedHistory : archive.histories.lookup historyName = some sections)
    (selectedSection : sections.lookup sectionName = some profile) :
    Document bytes original ∧
      ∃ input originalHistory originalSections rawSection,
        archiveInputs? original = some input ∧ archive.domain = input.domain ∧
        originalHistory ∈ input.histories ∧
        historyInput? originalHistory = some (historyName, originalSections) ∧
        (sectionName, rawSection) ∈ originalSections ∧
        profile? input.axis input.domain rawSection = some profile := by
  obtain ⟨input, originalHistory, originalSections, rawSection,
    source, domain, historyMember, _, history, sectionMember, parsed⟩ :=
    selected_archive_profile_source accepted selectedHistory selectedSection
  exact ⟨document_of_read decoded, input, originalHistory, originalSections, rawSection,
    source, domain, historyMember, history, sectionMember, parsed⟩

theorem sampleOriginalArchive_sound {archiveBytes locationBytes historyName coefficients}
    (accepted : sampleOriginalArchive archiveBytes locationBytes historyName = some coefficients) :
    ∃ archiveOriginal locationOriginal archive location sections,
      Document archiveBytes archiveOriginal ∧ Document locationBytes locationOriginal ∧
      archive? archiveOriginal = some archive ∧ location? locationOriginal = some location ∧
      archive.histories.lookup historyName = some sections ∧ sampleAge sections location = some coefficients := by
  simp [sampleOriginalArchive, Option.bind_eq_some_iff] at accepted
  obtain ⟨archiveOriginal, archiveRead, archive, archived, locationOriginal, locationRead,
    location, located, sections, selected, sampled⟩ := accepted
  exact ⟨archiveOriginal, locationOriginal, archive, location, sections, document_of_read archiveRead,
    document_of_read locationRead, archived, located, selected, sampled⟩

theorem sampleOriginalArchive_real_bounds {archiveBytes locationBytes historyName coefficients}
    (accepted : sampleOriginalArchive archiveBytes locationBytes historyName = some coefficients) :
    ∃ archiveOriginal locationOriginal archive location,
      Document archiveBytes archiveOriginal ∧ Document locationBytes locationOriginal ∧
      archive? archiveOriginal = some archive ∧ location? locationOriginal = some location ∧
      ∀ parameter : ℝ, (archive.domain.1 : ℝ) ≤ parameter ∧ parameter ≤ (archive.domain.2 : ℝ) →
        ∃ sections profile chosen, archive.histories.lookup historyName = some sections ∧
          sections.lookup location.section = some profile ∧ chosen ∈ profile ∧
          atParameterReal chosen.startAge parameter ≤ atParameterReal coefficients parameter ∧
          atParameterReal coefficients parameter ≤ atParameterReal chosen.endAge parameter := by
  obtain ⟨archiveOriginal, locationOriginal, archive, location, sections, archiveBytesExact,
    locationBytesExact, archived, located, named, sampled⟩ := sampleOriginalArchive_sound accepted
  refine ⟨archiveOriginal, locationOriginal, archive, location,
    archiveBytesExact, locationBytesExact, archived, located, fun parameter support => ?_⟩
  obtain ⟨chosen, profile, _, selected, member, lower, upper⟩ :=
    sampleAge_original_bounds archived named sampled support
  exact ⟨sections, profile, chosen, named, selected, member, lower, upper⟩

theorem reconstruct_sound {request files selected released result}
    (h : reconstruct request files selected released = some result) :
    ∃ r originals, Document request r ∧
      List.Forall₂ (fun (b : String × List UInt8) (v : String × Value) => b.1 = v.1 ∧ Document b.2 v.2)
        files originals ∧ reconstructValues r originals selected released = some result := by
  cases hr : read request <;> simp [reconstruct, hr] at h
  rename_i r
  cases hf : readFiles files <;> simp [hf] at h
  rename_i originals
  exact ⟨r, originals, document_of_read hr, readFiles_sound hf, h⟩

#print axioms reconstruct_sound
#print axioms sampleRegisteredArchive_projects
#print axioms segment_order_on_support
#print axioms connected_on_support
#print axioms original_profile_chronology
#print axioms selected_archive_profile_source
#print axioms selected_archive_profile_chronology
#print axioms selected_archive_profile_original_bytes
#print axioms segment_interpolated_age_bounds
#print axioms original_segment_interpolated_age_bounds
#print axioms sampleSegment_source
#print axioms sampleAge_source
#print axioms ageCoefficients_real
#print axioms sampleAge_original_bounds
#print axioms sampleOriginalArchive_sound
#print axioms sampleOriginalArchive_real_bounds
end GeoLean.Statistics.ChronologyOriginals
