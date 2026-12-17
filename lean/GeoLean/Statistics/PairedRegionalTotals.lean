import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
Variance of totals in two weighted joint realizations. Marginal ranges
do not determine uncertainty of the sum. No independence hypothesis.
-/
namespace GeoLean.Statistics.PairedRegionalTotals

def mean (w x y : ℚ) := w*x+(1-w)*y

def covariance (w x y a b : ℚ) :=
  w*(x-mean w x y)*(a-mean w a b) + (1-w)*(y-mean w x y)*(b-mean w a b)

def variance (w x y : ℚ) := covariance w x y x y

theorem factor (w x y a b : ℚ) :
    covariance w x y a b = w*(1-w)*(x-y)*(a-b) := by
  unfold covariance mean
  ring

theorem sumVariance (w x y a b : ℚ) :
    variance w (x+a) (y+b) =
      variance w x y + variance w a b + 2*covariance w x y a b := by
  unfold variance
  simp only [factor]
  ring

theorem nonnegative {w : ℚ} (l : 0 ≤ w) (u : w ≤ 1) (x y : ℚ) :
    0 ≤ variance w x y := by
  unfold variance
  rw [factor, mul_assoc (w*(1-w)) (x-y)]
  exact mul_nonneg (mul_nonneg l (sub_nonneg.mpr u)) (mul_self_nonneg _)

theorem oppositePairings (m n r : ℚ) :
    mean (1/2) (n+r) (n-r) = mean (1/2) (n-r) (n+r) ∧
    variance (1/2) (n+r) (n-r) = variance (1/2) (n-r) (n+r) ∧
    variance (1/2) ((m-r)+(n+r)) ((m+r)+(n-r)) = 0 ∧
    variance (1/2) ((m-r)+(n-r)) ((m+r)+(n+r)) = 4*r^2 := by
  unfold variance covariance mean
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem canLoseSign {m n r : ℚ} (positive : 0 < m+n) (size : m+n ≤ 2*r) :
    0 < (m-r)+(n+r) ∧ 0 < (m+r)+(n-r) ∧
      (m-r)+(n-r) ≤ 0 ∧ 0 < (m+r)+(n+r) := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end GeoLean.Statistics.PairedRegionalTotals
