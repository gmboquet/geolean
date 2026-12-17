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

end GeoLean.Validation.ForecastInformation
