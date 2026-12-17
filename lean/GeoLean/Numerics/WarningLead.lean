import Mathlib.Tactic

/-!
Sampled receipt lead under a bounded delay, and finite event capacity.
A counted point is a native label, not a continuous first passage.
-/
namespace GeoLean.Numerics.WarningLead

def timely (onset first issue delay minimum : ℤ) : Prop :=
  minimum ≤ onset - issue - delay ∧ minimum ≤ first - issue - delay

theorem earlier {onset first issue a b minimum : ℤ} (h : a ≤ b)
    (ok : timely onset first issue b minimum) : timely onset first issue a minimum := by
  unfold timely at *
  omega

theorem possible {onset first issue a b minimum : ℤ} (h : a ≤ b) :
    (∃ d, a ≤ d ∧ d ≤ b ∧ timely onset first issue d minimum) ↔
      timely onset first issue a minimum := by
  constructor
  · rintro ⟨d, l, _, ok⟩
    exact earlier l ok
  · exact fun ok => ⟨a, le_rfl, h, ok⟩

theorem guaranteed {onset first issue a b minimum : ℤ} (h : a ≤ b) :
    (∀ d, a ≤ d → d ≤ b → timely onset first issue d minimum) ↔
      timely onset first issue b minimum := by
  constructor
  · exact fun ok => ok b h le_rfl
  · exact fun ok _ _ hi => earlier hi ok

/-- Every matched group must have a distinct eligible cycle. Applied
to any subset of groups, this bounds how many of them can be timely. -/
theorem neighbor_capacity {G C : Type} (served : Finset G) (neighbors : Finset C)
    (assign : G → C) (feasible : ∀ g ∈ served, assign g ∈ neighbors)
    (single : Set.InjOn assign (↑served : Set G)) :
    served.card ≤ neighbors.card := by
  classical
  have incl : served.image assign ⊆ neighbors := by
    intro c hc
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hc
    exact feasible g hg
  have eq : (served.image assign).card = served.card := Finset.card_image_iff.mpr single
  exact eq ▸ Finset.card_le_card incl

/-- An additional second of delivery delay consumes the equality margin. -/
theorem boundary :
    timely 39600 21600 18000 0 3600 ∧ ¬ timely 39600 21600 18000 1 3600 := by
  unfold timely
  omega

end GeoLean.Numerics.WarningLead
