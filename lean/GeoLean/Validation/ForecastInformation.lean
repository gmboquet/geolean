import Mathlib.Tactic

/-! A necessary condition for deterministic separation on a fixed information
partition. A correctly measured result is not an input to the policy. -/
namespace GeoLean.Validation.ForecastInformation

theorem equal_information_forces_same_action {Info Slot : Type}
    (visible : Slot → Info) (policy : Info → Bool) {a b : Slot}
    (same : visible a = visible b) :
    policy (visible a) = policy (visible b) := congrArg policy same

theorem infeasible_timely_zero_error {Info Slot : Type} (visible : Slot → Info)
    (raises : Info → Bool) (timely bad : Slot → Prop)
    (conflict : ∀ a, timely a → ∃ b, bad b ∧ visible a = visible b)
    (neverBad : ∀ b, bad b → raises (visible b) = false) :
    ¬ ∃ a, timely a ∧ raises (visible a) = true := by
  rintro ⟨a, ha, send⟩
  obtain ⟨b, hb, same⟩ := conflict a ha
  rw [same, neverBad b hb] at send
  cases send

theorem duplicate_on_equal_information {Info Slot : Type}
    (visible : Slot → Info) (policy : Info → Bool) (sameEvent : Slot → Slot → Prop)
    {first second : Slot} (distinct : first ≠ second) (matchBoth : sameEvent first second)
    (same : visible first = visible second) (sent : policy (visible first) = true) :
    first ≠ second ∧ sameEvent first second ∧ policy (visible second) = true := by
  exact ⟨distinct, matchBoth, (congrArg policy same).symm.trans sent⟩

/-- The selected classes must be allowed and account for each target exactly once. -/
def ExactClassCover {Info Event : Type} (allowed : Info → Prop) (covers : Info → Event → Prop)
    (selected : Info → Prop) : Prop :=
  (∀ info, selected info → allowed info) ∧
    (∀ e, ∃! info, selected info ∧ covers info e)

/-- All slots in an allowed class are timely targets and no target occurs twice. -/
def AllowedClass {Info Slot Event : Type} (visible : Slot → Info) (target : Slot → Option Event)
    (timely : Slot → Prop) (info : Info) : Prop :=
  (∀ slot, visible slot = info → timely slot ∧ ∃ e, target slot = some e) ∧
    (∀ a b e, visible a = info → visible b = info → target a = some e → target b = some e → a = b)

def ClassCovers {Info Slot Event : Type} (visible : Slot → Info) (target : Slot → Option Event)
    (info : Info) (e : Event) : Prop :=
  ∃ slot, visible slot = info ∧ target slot = some e

/-- The type of events is the fixed target roster. Inputs and prior policy state
are fixed by the information map, and every slot is independently active. -/
def TimelyZeroError {Info Slot Event : Type} (visible : Slot → Info) (target : Slot → Option Event)
    (timely : Slot → Prop) (raises : Info → Bool) : Prop :=
  (∀ slot, raises (visible slot) = true → timely slot ∧ ∃ e, target slot = some e) ∧
    (∀ e, ∃! slot, raises (visible slot) = true ∧ target slot = some e)

theorem timely_zero_error_iff_exact_class_cover {Info Slot Event : Type}
    (visible : Slot → Info) (target : Slot → Option Event) (timely : Slot → Prop)
    (raises : Info → Bool) :
    TimelyZeroError visible target timely raises ↔
      ExactClassCover (AllowedClass visible target timely) (ClassCovers visible target)
        (fun info => raises info = true) := by
  constructor
  · rintro ⟨safe, exactSlot⟩
    constructor
    · intro info sent
      constructor
      · intro slot same
        apply safe slot
        simpa only [same] using sent
      · intro a b e aClass bClass aTarget bTarget
        have aSent : raises (visible a) = true := by simpa only [aClass] using sent
        have bSent : raises (visible b) = true := by simpa only [bClass] using sent
        obtain ⟨witness, _, unique⟩ := exactSlot e
        exact (unique a ⟨aSent, aTarget⟩).trans (unique b ⟨bSent, bTarget⟩).symm
    · intro e
      obtain ⟨slot, ⟨sent, atTarget⟩, unique⟩ := exactSlot e
      refine ⟨visible slot, ⟨sent, slot, rfl, atTarget⟩, ?_⟩
      rintro info ⟨infoSent, other, same, otherTarget⟩
      have otherSent : raises (visible other) = true := by simpa only [same] using infoSent
      exact same.symm.trans (congrArg visible (unique other ⟨otherSent, otherTarget⟩))
  · rintro ⟨allowed, exactClass⟩
    constructor
    · intro slot sent
      exact (allowed (visible slot) sent).1 slot rfl
    · intro e
      obtain ⟨info, ⟨infoSent, slot, slotClass, slotTarget⟩, unique⟩ := exactClass e
      have sent : raises (visible slot) = true := by simpa only [slotClass] using infoSent
      refine ⟨slot, ⟨sent, slotTarget⟩, ?_⟩
      rintro other ⟨otherSent, otherTarget⟩
      have same : visible other = info := unique (visible other) ⟨otherSent, other, rfl, otherTarget⟩
      exact (allowed info infoSent).2 other slot e same slotClass otherTarget slotTarget

theorem exists_timely_zero_error_iff_exact_class_cover {Info Slot Event : Type}
    (visible : Slot → Info) (target : Slot → Option Event) (timely : Slot → Prop) :
    (∃ raises, TimelyZeroError visible target timely raises) ↔
      (∃ selected, ExactClassCover (AllowedClass visible target timely) (ClassCovers visible target) selected) := by
  constructor
  · rintro ⟨raises, valid⟩
    exact ⟨_, (timely_zero_error_iff_exact_class_cover visible target timely raises).mp valid⟩
  · rintro ⟨selected, valid⟩
    classical
    let raises : Info → Bool := fun info => decide (selected info)
    refine ⟨raises, (timely_zero_error_iff_exact_class_cover visible target timely raises).mpr ?_⟩
    have chosen : (fun info => raises info = true) = selected := by
      funext info
      simp only [raises, decide_eq_true_eq]
    rwa [chosen]

/-- Two distinct forced choices that overlap on any target prevent a zero-error cover. -/
theorem no_exact_class_cover_of_forced_overlap {Info Event : Type}
    (allowed : Info → Prop) (covers : Info → Event → Prop)
    {first second : Info} {firstTarget secondTarget shared : Event}
    (distinct : first ≠ second)
    (forceFirst : ∀ info, allowed info → covers info firstTarget → info = first)
    (forceSecond : ∀ info, allowed info → covers info secondTarget → info = second)
    (firstShared : covers first shared) (secondShared : covers second shared) :
    ¬ ∃ selected, ExactClassCover allowed covers selected := by
  rintro ⟨selected, allowedSelected, exactTarget⟩
  obtain ⟨a, ⟨aSelected, aTarget⟩, _⟩ := exactTarget firstTarget
  obtain ⟨b, ⟨bSelected, bTarget⟩, _⟩ := exactTarget secondTarget
  have aFirst := forceFirst a (allowedSelected a aSelected) aTarget
  have bSecond := forceSecond b (allowedSelected b bSelected) bTarget
  have firstSelected : selected first := aFirst ▸ aSelected
  have secondSelected : selected second := bSecond ▸ bSelected
  obtain ⟨_, _, unique⟩ := exactTarget shared
  exact distinct ((unique first ⟨firstSelected, firstShared⟩).trans
    (unique second ⟨secondSelected, secondShared⟩).symm)

/-- The second deadline can send only after the first stays quiet. Its
information class refers to that hypothetical quiet state. -/
def twoDeadlineSend {Cycle : Type} (early late : Cycle → Bool) : Cycle × Bool → Bool
  | (cycle, false) => early cycle
  | (cycle, true) => !(early cycle) && late cycle

@[simp]
theorem late_send_iff_early_quiet {Cycle : Type} (early late : Cycle → Bool) (cycle : Cycle) :
    twoDeadlineSend early late (cycle, true) = true ↔ early cycle = false ∧ late cycle = true := by
  cases he : early cycle <;> cases hl : late cycle <;> simp [twoDeadlineSend, he, hl]

/-- The chosen cycle state and complementary class state cover each
Boolean column once if and only if the actions agree. -/
theorem opposite_action_columns_iff_agreement (cycleAction classAction : Bool) :
    (∀ state : Bool, (cycleAction = state ∨ classAction ≠ state) ∧
      ¬ (cycleAction = state ∧ classAction ≠ state)) ↔ cycleAction = classAction := by
  constructor
  · intro covered
    by_contra disagree
    exact (covered cycleAction).2 ⟨rfl, Ne.symm disagree⟩
  · rintro rfl state
    exact ⟨Classical.em _, fun both => both.2 both.1⟩

def ClassConsistent {Cycle Info : Type} (visible : Cycle → Info) (action : Cycle → Bool) : Prop :=
  ∀ a b, visible a = visible b → action a = action b

private noncomputable def recoverClassPolicy {Cycle Info : Type} (visible : Cycle → Info)
    (action : Cycle → Bool) (info : Info) : Bool := by
  classical
  exact if witness : ∃ c, visible c = info then action (Classical.choose witness) else false

private theorem recovered_policy_at {Cycle Info : Type} (visible : Cycle → Info)
    (action : Cycle → Bool) (consistent : ClassConsistent visible action) (cycle : Cycle) :
    recoverClassPolicy visible action (visible cycle) = action cycle := by
  classical
  have found : ∃ c, visible c = visible cycle := ⟨cycle, rfl⟩
  simpa only [recoverClassPolicy, dif_pos found] using
    consistent (Classical.choose found) cycle (Classical.choose_spec found)

/-- A class-consistent assignment on the two deadlines represents a
policy. Measured targets and timing enter only the evaluation predicate. -/
theorem two_deadline_policy_iff_consistent_assignments {Cycle EarlyInfo LateInfo Event : Type}
    (visibleEarly : Cycle → EarlyInfo) (visibleLate : Cycle → LateInfo)
    (target : Cycle × Bool → Option Event) (timely : Cycle × Bool → Prop) :
    (∃ (early : EarlyInfo → Bool) (late : LateInfo → Bool),
      TimelyZeroError id target timely (twoDeadlineSend (early ∘ visibleEarly) (late ∘ visibleLate))) ↔
    (∃ (early late : Cycle → Bool), ClassConsistent visibleEarly early ∧
      ClassConsistent visibleLate late ∧ TimelyZeroError id target timely (twoDeadlineSend early late)) := by
  constructor
  · rintro ⟨early, late, success⟩
    exact ⟨early ∘ visibleEarly, late ∘ visibleLate,
      fun _ _ same => congrArg early same, fun _ _ same => congrArg late same, success⟩
  · rintro ⟨early, late, earlyConsistent, lateConsistent, success⟩
    have earlyEq : recoverClassPolicy visibleEarly early ∘ visibleEarly = early :=
      funext (recovered_policy_at visibleEarly early earlyConsistent)
    have lateEq : recoverClassPolicy visibleLate late ∘ visibleLate = late :=
      funext (recovered_policy_at visibleLate late lateConsistent)
    refine ⟨recoverClassPolicy visibleEarly early, recoverClassPolicy visibleLate late, ?_⟩
    simpa only [earlyEq, lateEq] using success

#print axioms infeasible_timely_zero_error
#print axioms duplicate_on_equal_information
#print axioms timely_zero_error_iff_exact_class_cover
#print axioms exists_timely_zero_error_iff_exact_class_cover
#print axioms no_exact_class_cover_of_forced_overlap
#print axioms opposite_action_columns_iff_agreement
#print axioms two_deadline_policy_iff_consistent_assignments

/-- An unrecorded information history has its own diagnostic class. A
warranted common missing-input status can instead be a recorded class. -/
def optimisticClass {Cycle Recorded : Type} (recorded : Cycle → Option Recorded) (cycle : Cycle) :
    Recorded ⊕ Cycle :=
  match recorded cycle with
  | some name => .inl name
  | none => .inr cycle

/-- Preserve only equalities independently established between recorded
histories. This permits extra policies in the optimistic problem. -/
theorem optimisticClass_refines {Cycle Recorded Actual : Type} (recorded : Cycle → Option Recorded)
    (visible : Cycle → Actual)
    (certified : ∀ a b name, recorded a = some name → recorded b = some name → visible a = visible b) :
    ∀ a b, optimisticClass recorded a = optimisticClass recorded b → visible a = visible b := by
  intro a b same
  cases first : recorded a with
  | none =>
    cases second : recorded b with
    | none =>
      have identical : a = b := by simpa [optimisticClass, first, second] using same
      exact congrArg visible identical
    | some name => simp [optimisticClass, first, second] at same
  | some name =>
    cases second : recorded b with
    | none => simp [optimisticClass, first, second] at same
    | some other =>
      have identical : name = other := by simpa [optimisticClass, first, second] using same
      exact certified a b name first (by simpa only [identical] using second)

structure CapacityAssignment (Cycle Event : Type) where
  early : Cycle → Bool
  late : Cycle → Bool
  target : Cycle × Bool → Option Event

/-- Every effective send covers one permitted registered event. Every event
is covered at most once. The objective may leave some events uncovered. -/
structure CapacityFeasible {Cycle Event Early Late : Type} (targets : Finset Event)
    (earlyClass : Cycle → Early) (lateClass : Cycle → Late)
    (timely : Cycle × Bool → Event → Prop) (candidate : CapacityAssignment Cycle Event) : Prop where
  early_agrees : ClassConsistent earlyClass candidate.early
  late_agrees : ClassConsistent lateClass candidate.late
  send_valid : ∀ slot, twoDeadlineSend candidate.early candidate.late slot = true →
    ∃ event ∈ targets, candidate.target slot = some event ∧ timely slot event
  no_repeat : ∀ first second event,
    twoDeadlineSend candidate.early candidate.late first = true →
    twoDeadlineSend candidate.early candidate.late second = true →
    candidate.target first = some event → candidate.target second = some event → first = second

noncomputable def CapacityAssignment.covered {Cycle Event : Type} (candidate : CapacityAssignment Cycle Event)
    (targets : Finset Event) : Finset Event := by
  classical
  exact targets.filter fun event =>
    ∃ slot, twoDeadlineSend candidate.early candidate.late slot = true ∧ candidate.target slot = some event

/-- Retaining every genuinely timely target in the censoring envelope and
restricting class equalities to proved equalities preserves every exact
feasible assignment and its coverage. -/
theorem CapacityFeasible.relax {Cycle Event Early Late RecordedEarly RecordedLate : Type}
    {targets : Finset Event} {earlyClass : Cycle → Early} {lateClass : Cycle → Late}
    {earlyRecorded : Cycle → Option RecordedEarly} {lateRecorded : Cycle → Option RecordedLate}
    {timely possible : Cycle × Bool → Event → Prop} {candidate : CapacityAssignment Cycle Event}
    (checked : CapacityFeasible targets earlyClass lateClass timely candidate)
    (earlyCertified : ∀ a b name, earlyRecorded a = some name → earlyRecorded b = some name → earlyClass a = earlyClass b)
    (lateCertified : ∀ a b name, lateRecorded a = some name → lateRecorded b = some name → lateClass a = lateClass b)
    (timingEnclosed : ∀ slot event, timely slot event → possible slot event) :
    CapacityFeasible targets (optimisticClass earlyRecorded) (optimisticClass lateRecorded) possible candidate := by
  refine ⟨?_, ?_, ?_, checked.no_repeat⟩
  · exact fun a b same => checked.early_agrees a b (optimisticClass_refines earlyRecorded earlyClass earlyCertified a b same)
  · exact fun a b same => checked.late_agrees a b (optimisticClass_refines lateRecorded lateClass lateCertified a b same)
  · intro slot sent
    obtain ⟨event, registered, matched, exactTiming⟩ := checked.send_valid slot sent
    exact ⟨event, registered, matched, timingEnclosed slot event exactTiming⟩

/-- An upper bound independently proved for the relaxed problem is also
an upper bound for causal policies on the exact registered cycle type. -/
theorem CapacityFeasible.capacity_le_optimistic_upper {Cycle Event Early Late RecordedEarly RecordedLate : Type}
    {targets : Finset Event} {earlyClass : Cycle → Early} {lateClass : Cycle → Late}
    {earlyRecorded : Cycle → Option RecordedEarly} {lateRecorded : Cycle → Option RecordedLate}
    {timely possible : Cycle × Bool → Event → Prop} {candidate : CapacityAssignment Cycle Event}
    (checked : CapacityFeasible targets earlyClass lateClass timely candidate)
    (earlyCertified : ∀ a b name, earlyRecorded a = some name → earlyRecorded b = some name → earlyClass a = earlyClass b)
    (lateCertified : ∀ a b name, lateRecorded a = some name → lateRecorded b = some name → lateClass a = lateClass b)
    (timingEnclosed : ∀ slot event, timely slot event → possible slot event) {upper : ℕ}
    (optimisticUpper : ∀ proposed, CapacityFeasible targets (optimisticClass earlyRecorded)
      (optimisticClass lateRecorded) possible proposed → (proposed.covered targets).card ≤ upper) :
    (candidate.covered targets).card ≤ upper :=
  optimisticUpper candidate (checked.relax earlyCertified lateCertified timingEnclosed)

#print axioms optimisticClass_refines
#print axioms CapacityFeasible.relax
#print axioms CapacityFeasible.capacity_le_optimistic_upper

end GeoLean.Validation.ForecastInformation
