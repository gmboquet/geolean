import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Conditional consequences of an extrapolation error bound for a positive observation operator.
Time starts at the later reading. The older reading precedes it by G seconds. -/

namespace GeoLean.Numerics.DatedSecant

noncomputable def line (x y r : ℝ) : ℝ := y + (y-x)*r
noncomputable def weight (g t variance : ℝ) : ℝ := (t*(t+g) + variance)/2

theorem signed_readings {x₀ x x₁ y₀ y y₁ r : ℝ}
    (xa : x₀ ≤ x) (xb : x ≤ x₁) (ya : y₀ ≤ y) (yb : y ≤ y₁)
    (hr : 0 ≤ r) :
    line x₁ y₀ r ≤ line x y r ∧ line x y r ≤ line x₀ y₁ r := by
  unfold line
  exact ⟨add_le_add ya (mul_le_mul_of_nonneg_right (sub_le_sub ya xb) hr),
         add_le_add yb (mul_le_mul_of_nonneg_right (sub_le_sub yb xa) hr)⟩

/-- Averaging the quadratic weight needs the second moment, even for a centered kernel. -/
theorem moment_identity (g t variance : ℝ) :
    ((t^2 + variance) + g*t)/2 = weight g t variance := by
  unfold weight
  ring

theorem uniform_extra (g t width : ℝ) :
    weight g t (width^2/12) - weight g t 0 = width^2/24 := by
  unfold weight
  ring

/-- The pointwise premise is external. The averaging functional must preserve
order on the observation support and have the stated first two moments. -/
theorem aggregate {g t v lower upper x y : ℝ}
    (A : (ℝ → ℝ) → ℝ) (curve : ℝ → ℝ)
    (ordered : ∀ f h : ℝ → ℝ, (∀ z, 0 ≤ z → f z ≤ h z) → A f ≤ A h)
    (moments : ∀ a b c : ℝ, A (fun z => a + b*z + c*(z*(z+g)/2)) =
       a + b*t + c*weight g t v)
    (point : ∀ z, 0 ≤ z →
       y + ((y-x)/g)*z + (-lower)*(z*(z+g)/2) ≤ curve z ∧
       curve z ≤ y + ((y-x)/g)*z + upper*(z*(z+g)/2)) :
    line x y (t/g) - lower*weight g t v ≤ A curve ∧
    A curve ≤ line x y (t/g) + upper*weight g t v := by
  have lo := ordered (fun z => y + ((y-x)/g)*z + (-lower)*(z*(z+g)/2)) curve
    (fun z hz => (point z hz).1)
  have hi := ordered curve (fun z => y + ((y-x)/g)*z + upper*(z*(z+g)/2))
    (fun z hz => (point z hz).2)
  rw [moments] at lo hi
  unfold line
  have e : ((y-x)/g)*t = (y-x)*(t/g) := by ring
  rw [e] at lo hi
  constructor <;> linarith

end GeoLean.Numerics.DatedSecant
