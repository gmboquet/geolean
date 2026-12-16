import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Average fluxes on adjacent windows. All quantities must refer to one
control volume and common units. No interpolation of a sample into an
instantaneous discharge is used. -/
namespace GeoLean.Numerics.ReachSupply

/-- Compare a proposed high-supply window to a neighboring window.
The rating hypothesis is a one-sided bound on the change in mean export.
Each residual is a signed mean-rate closure error. -/
theorem necessary {i j o p u v e f hi lo jump r : ℝ}
    (left : u = i - o + e) (right : v = j - p + f)
    (upper : u ≤ hi) (lower : lo ≤ v) (exportFloor : jump ≤ p - o)
    (er : |e| ≤ r) (fr : |f| ≤ r) :
    lo - hi + jump - 2*r ≤ j - i := by
  rw [abs_le] at er fr
  linarith

/-- Loss and dispersion cannot be ignored in an upper bound on the
volume actually reaching the control volume in the specified window. -/
theorem insufficient {i j background extra duration cap overlap gain : ℝ}
    (dt : 0 < duration) (base : background ≤ i)
    (pulse : j * duration = background * duration + extra)
    (available : extra ≤ cap * overlap)
    (required : gain ≤ j - i)
    (short : cap * overlap < gain * duration) : False := by
  have h := mul_le_mul_of_nonneg_right
    (show gain ≤ j - background by linarith) dt.le
  rw [sub_mul] at h
  linarith

/-- A prefix bound on net accumulated volume and a lower bound on
storage between the initial level and the trigger exclude a crossing
at that prefix. Supply this premise for every possible passage time. -/
theorem before {volume limit : ℝ} {crossed : Prop}
    (budget : volume < limit) (storage : crossed → limit ≤ volume) : ¬crossed :=
  fun h => (not_le_of_gt budget) (storage h)

/-- Equality at the trigger counts as a crossing. -/
theorem reached {volume limit : ℝ} {below : Prop}
    (budget : limit ≤ volume) (storage : below → volume < limit) : ¬below :=
  fun h => (not_lt_of_ge budget) (storage h)

end GeoLean.Numerics.ReachSupply
