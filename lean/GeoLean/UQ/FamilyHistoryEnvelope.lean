import GeoLean.UQ.FamilyHistoryTransport

/-! The finite family contains the exact approved physical histories and
named prior alternatives. The upper envelope covers all of them. -/
namespace GeoLean.UQ.FamilyHistoryEnvelope

open GeoLean.UQ.PartitionedDualDomain (Parameters)
open GeoLean.UQ.PartitionedDualBound (Profile)
open GeoLean.UQ.RobustSource (affineReal)
open GeoLean.UQ.FamilyHistoryTransport (Budget Path physical_global_upper)
open MeasureTheory
open scoped BigOperators

local instance : Std.LawfulOrderMax ℚ where
  max_eq_or a b := by
    rcases le_total a b with left | right
    · exact Or.inr (max_eq_right left)
    · exact Or.inl (max_eq_left right)
  max_le_iff _ _ _ := max_le_iff

structure Key where
  history : String
  prior : String
  deriving DecidableEq

structure Member where
  key : Key
  profile : Profile
  budget : Budget
  deriving DecidableEq

def Member.Valid (member : Member) : Prop :=
  member.profile.Valid ∧ member.budget.Valid member.profile

instance (member : Member) : Decidable member.Valid := by
  unfold Member.Valid
  infer_instance

def Member.upper (member : Member) : ℚ := member.budget.upper member.profile

structure Certificate (members : List Member) (roster : List Key) (upper : ℚ) : Prop where
  exact_roster : members.map Member.key = roster
  unique : roster.Nodup
  exact_maximum : (members.map Member.upper).max? = some upper
  member_proofs : ∀ member ∈ members, member.Valid

def Valid (members : List Member) (roster : List Key) (upper : ℚ) : Prop :=
  members.map Member.key = roster ∧ roster.Nodup ∧
    (members.map Member.upper).max? = some upper ∧ ∀ member ∈ members, member.Valid

instance (members : List Member) (roster : List Key) (upper : ℚ) : Decidable (Valid members roster upper) := by
  unfold Valid
  infer_instance

theorem checked_certificate {members : List Member} {roster : List Key} {upper : ℚ}
    (verified : Valid members roster upper) : Certificate members roster upper :=
  ⟨verified.1, verified.2.1, verified.2.2.1, verified.2.2.2⟩

theorem Certificate.maximum_is_issued {members : List Member} {roster : List Key} {upper : ℚ}
    (checked : Certificate members roster upper) :
    ∃ member ∈ members, member.upper = upper := by
  have someAttained := (List.max?_eq_some_iff.mp checked.exact_maximum).1
  exact List.mem_map.mp someAttained

theorem Certificate.retains_key {members : List Member} {roster : List Key} {upper : ℚ}
    (checked : Certificate members roster upper) (key : Key) (registered : key ∈ roster) :
    ∃ member ∈ members, member.key = key :=
  List.mem_map.mp (checked.exact_roster.symm ▸ registered)

structure Application (member : Member) where
  law : Measure (Parameters member.profile.partition)
  probability : IsProbabilityMeasure law
  trace : Fin 7 → Parameters member.profile.partition → ℝ
  witnessed : Path member.profile member.budget law trace
  moment : (∫ point, affineReal member.profile.moment point.val ∂law) = (member.profile.target : ℝ)

noncomputable def Application.expectation {member : Member} (selected : Application member) : ℝ :=
  ∫ point, selected.trace 6 point ∂selected.law

theorem Certificate.member_bound {members : List Member} {roster : List Key} {upper : ℚ}
    (checked : Certificate members roster upper) (member : Member) (retained : member ∈ members)
    (selected : Application member) : selected.expectation ≤ (upper : ℝ) := by
  letI := selected.probability
  have physical := physical_global_upper (checked.member_proofs member retained).1 selected.witnessed selected.moment
  have bound := (List.max?_eq_some_iff.mp checked.exact_maximum).2 member.upper (List.mem_map_of_mem retained)
  exact physical.trans (by exact_mod_cast bound)

theorem Certificate.adopted_mixture_bound {members : List Member} {roster : List Key} {upper : ℚ}
    (checked : Certificate members roster upper) (selected : (i : Fin members.length) → Application (members.get i))
    (weight : Fin members.length → ℝ) (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1) :
    (∑ i, weight i * (selected i).expectation) ≤ (upper : ℝ) := by
  calc
    (∑ i, weight i * (selected i).expectation) ≤ ∑ i, weight i * (upper : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (checked.member_bound (members.get i) (List.get_mem members i) (selected i)) (nonnegative i)
    _ = (upper : ℝ) := by rw [← Finset.sum_mul, normalized, one_mul]

#print axioms Certificate.maximum_is_issued
#print axioms Certificate.retains_key
#print axioms Certificate.member_bound
#print axioms Certificate.adopted_mixture_bound

end GeoLean.UQ.FamilyHistoryEnvelope
