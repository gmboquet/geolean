import Mathlib.Tactic

namespace GeoLean.Numerics.SwathDesign

/-- The nominal center is λ/4 away from either edge of a half-period
plateau. The worst offset and the beam half width consume that margin. -/
theorem support (lam beam nav : ℚ) :
    (-(lam/4) ≤ -nav-beam/2 ∧ nav+beam/2 ≤ lam/4) ↔
      2*(beam+2*nav) ≤ lam := by
  constructor
  · rintro ⟨h,k⟩
    linarith
  · intro h
    constructor <;> linarith

theorem navigation_boundary (nav : ℚ) :
    2*(12+2*nav) ≤ 40 ↔ nav ≤ 4 := by
  constructor <;> intro h <;> linarith

def anomaly (reference density left right : ℚ) :=
  density*(reference-(left+right)/2)/10

theorem gravity_alias :
    anomaly 240 1 180 220 = anomaly 240 2 220 220 ∧
    (180:ℚ) < 19979/100 ∧ (19979:ℚ)/100 < 220 := by
  norm_num [anomaly]

/-- At a fixed candidate speed, pairwise inequalities suffice to
construct a single vertical correction for both echo times. -/
theorem common_correction (a b c d e f : ℚ) :
    (∃ z : ℚ, (a ≤ z ∧ z ≤ d) ∧ (b ≤ z ∧ z ≤ e) ∧ (c ≤ z ∧ z ≤ f)) ↔
    ((a ≤ d ∧ a ≤ e ∧ a ≤ f) ∧ (b ≤ d ∧ b ≤ e ∧ b ≤ f) ∧ (c ≤ d ∧ c ≤ e ∧ c ≤ f)) := by
  constructor
  · rintro ⟨z,⟨ha,hd⟩,⟨hb,he⟩,hc,hf⟩
    exact ⟨⟨ha.trans hd,ha.trans he,ha.trans hf⟩,
      ⟨hb.trans hd,hb.trans he,hb.trans hf⟩,hc.trans hd,hc.trans he,hc.trans hf⟩
  · rintro ⟨⟨ad,ae,af⟩,⟨bd,be,bf⟩,cd,ce,cf⟩
    refine ⟨max a (max b c), ⟨le_max_left _ _,?_⟩,⟨?_,?_⟩,?_,?_⟩
    · exact max_le ad (max_le bd cd)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact max_le ae (max_le be ce)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
    · exact max_le af (max_le bf cf)

theorem incompatible_offsets :
    ¬ ∃ d : ℚ, 359/2+d = 180 ∧ 441/2+d = 220 := by
  rintro ⟨d,h,k⟩
  linarith

/-- Four equiprobable readouts with a common ±0.5 m audit correction.
CRPS is the mean absolute error less half the expected pair distance. -/
def score (a b c d y : ℚ) :=
  (|a-y|+|b-y|+|c-y|+|d-y|)/4 -
    (|a-b|+|a-c|+|a-d|+|b-c|+|b-d|+|c-d|)/16

def before (y : ℚ) := score (399/2) (401/2) (439/2) (441/2) y
def after (y : ℚ) := score (399/2) (401/2) (399/2) (401/2) y

theorem correct_gain : before (401/2) - after (401/2) = 37/8 := by
  norm_num [before, after, score, abs_of_nonneg, abs_of_nonpos]

theorem false_precision : before (441/2) - after (441/2) = -119/8 := by
  norm_num [before, after, score, abs_of_nonneg, abs_of_nonpos]

end GeoLean.Numerics.SwathDesign
