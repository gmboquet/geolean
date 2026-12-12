import GeoLean.Climate.DGPI.Predictors

/-!
# Conditional equation-(3) logarithmic regression algebra

Real logarithms are used with explicit `1 + Y > 0` and positive-predictor
premises.  Exponentiation is the inverse operation intended by equation (5).
The printed fitted coefficients are source-anchored hypotheses, not values
regenerated from observations.
-/

namespace GeoLean.Climate.DGPI

noncomputable section

/-- Domain condition for every predictor occurring under a real logarithm. -/
def PositivePredictors {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, 0 < x i

/-- `b + ∑ i, a_i log(X_i)` for any finite supplied selection. -/
def logLinear {ι : Type*} [Fintype ι] (b : ℝ) (a x : ι → ℝ) : ℝ :=
  b + ∑ i, a i * Real.log (x i)

/-- Inverse of the shifted logarithmic response: `exp(logLinear) - 1`. -/
def exponentialResponse {ι : Type*} [Fintype ι] (b : ℝ) (a x : ι → ℝ) : ℝ :=
  Real.exp (logLinear b a x) - 1

/-- Printed equation (3), with its real-domain hypotheses kept separate. -/
def Equation3 {ι : Type*} [Fintype ι] (b : ℝ) (a x : ι → ℝ) (Y : ℝ) : Prop :=
  Real.log (1 + Y) = logLinear b a x

theorem one_add_exponentialResponse {ι : Type*} [Fintype ι]
    (b : ℝ) (a x : ι → ℝ) :
    1 + exponentialResponse b a x = Real.exp (logLinear b a x) := by
  unfold exponentialResponse
  ring

theorem log_one_add_exponentialResponse {ι : Type*} [Fintype ι]
    (b : ℝ) (a x : ι → ℝ) :
    Real.log (1 + exponentialResponse b a x) = logLinear b a x := by
  rw [one_add_exponentialResponse, Real.log_exp]

/-- Equation (3) determines `Y` on its stated shifted-log domain. -/
theorem equation3_response {ι : Type*} [Fintype ι]
    {b Y : ℝ} {a x : ι → ℝ} (hY : 0 < 1 + Y) (hx : PositivePredictors x)
    (h : Equation3 b a x Y) : Y = exponentialResponse b a x := by
  have he := congrArg Real.exp h
  rw [show Real.exp (Real.log (1 + Y)) = 1 + Y from Real.exp_log hY] at he
  unfold exponentialResponse
  linarith

/-- The exponential response satisfies equation (3) for positive logged inputs. -/
theorem response_equation3 {ι : Type*} [Fintype ι]
    (b : ℝ) (a x : ι → ℝ) (hx : PositivePredictors x) :
    Equation3 b a x (exponentialResponse b a x) := by
  unfold Equation3
  exact log_one_add_exponentialResponse b a x

theorem equation3_iff_response {ι : Type*} [Fintype ι]
    {b Y : ℝ} {a x : ι → ℝ} (hY : 0 < 1 + Y) (hx : PositivePredictors x) :
    Equation3 b a x Y ↔ Y = exponentialResponse b a x := by
  constructor
  · exact equation3_response hY hx
  · intro h
    rw [h]
    exact response_equation3 b a x hx

/-- Exponentiating equation (3) gives a product of real powers on `X_i > 0`. -/
theorem exp_logLinear {ι : Type*} [Fintype ι]
    (b : ℝ) (a x : ι → ℝ) (hx : PositivePredictors x) :
    Real.exp (logLinear b a x) = Real.exp b * ∏ i, x i ^ a i := by
  unfold logLinear
  rw [Real.exp_add, Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.rpow_def_of_pos (hx i)]
  congr 1
  ring

/-- The four selected dynamic predictors, already transformed by Table 1. -/
@[ext] structure Dynamic where
  vs : ℝ
  uy : ℝ
  omega : ℝ
  zetaA : ℝ

/-- Positive domain for all four logged dynamic predictors. -/
def Dynamic.Positive (p : Dynamic) : Prop :=
  0 < p.vs ∧ 0 < p.uy ∧ 0 < p.omega ∧ 0 < p.zetaA

/-- Explicit four-factor form of the equation-(3) linear predictor. -/
def fourLogLinear (b aVs aUy aOmega aZeta : ℝ) (p : Dynamic) : ℝ :=
  b + aVs * Real.log p.vs + aUy * Real.log p.uy +
    aOmega * Real.log p.omega + aZeta * Real.log p.zetaA

/-- Explicit four-factor exponential inverse. -/
def fourResponse (b aVs aUy aOmega aZeta : ℝ) (p : Dynamic) : ℝ :=
  Real.exp (fourLogLinear b aVs aUy aOmega aZeta p) - 1

/-- Explicit four-factor equation (3). -/
def FourEquation3 (b aVs aUy aOmega aZeta : ℝ) (p : Dynamic) (Y : ℝ) : Prop :=
  Real.log (1 + Y) = fourLogLinear b aVs aUy aOmega aZeta p

theorem fourResponse_equation3 (b aVs aUy aOmega aZeta : ℝ) (p : Dynamic)
    (hp : p.Positive) :
    FourEquation3 b aVs aUy aOmega aZeta p (fourResponse b aVs aUy aOmega aZeta p) := by
  unfold FourEquation3 fourResponse
  rw [show 1 + (Real.exp (fourLogLinear b aVs aUy aOmega aZeta p) - 1) =
    Real.exp (fourLogLinear b aVs aUy aOmega aZeta p) by ring, Real.log_exp]

theorem fourEquation3_response {b aVs aUy aOmega aZeta Y : ℝ} {p : Dynamic}
    (hY : 0 < 1 + Y) (hp : p.Positive)
    (h : FourEquation3 b aVs aUy aOmega aZeta p Y) :
    Y = fourResponse b aVs aUy aOmega aZeta p := by
  have he := congrArg Real.exp h
  rw [Real.exp_log hY] at he
  unfold fourResponse
  linarith

/-- Four-factor exponential product, conditional on all four positive bases. -/
theorem exp_fourLogLinear (b aVs aUy aOmega aZeta : ℝ) (p : Dynamic)
    (hp : p.Positive) :
    Real.exp (fourLogLinear b aVs aUy aOmega aZeta p) =
      Real.exp b * p.vs ^ aVs * p.uy ^ aUy * p.omega ^ aOmega * p.zetaA ^ aZeta := by
  rcases hp with ⟨hvs, huy, homega, hzeta⟩
  simp only [fourLogLinear, Real.exp_add]
  rw [show Real.exp (aVs * Real.log p.vs) = p.vs ^ aVs by
      rw [Real.rpow_def_of_pos hvs]; congr 1; ring,
    show Real.exp (aUy * Real.log p.uy) = p.uy ^ aUy by
      rw [Real.rpow_def_of_pos huy]; congr 1; ring,
    show Real.exp (aOmega * Real.log p.omega) = p.omega ^ aOmega by
      rw [Real.rpow_def_of_pos homega]; congr 1; ring,
    show Real.exp (aZeta * Real.log p.zetaA) = p.zetaA ^ aZeta by
      rw [Real.rpow_def_of_pos hzeta]; congr 1; ring]

/-- Printed unrounded global coefficients, used only as source-supplied data. -/
def unroundedLogLinear (p : Dynamic) : ℝ :=
  fourLogLinear (-118 / 10 : ℝ) (-17 / 10 : ℝ) (23 / 10 : ℝ)
    (33 / 10 : ℝ) (24 / 10 : ℝ) p

/-- The unrounded response is distinct from the rounded equation-(5) definition. -/
def unroundedResponse (p : Dynamic) : ℝ :=
  Real.exp (unroundedLogLinear p) - 1

end

end GeoLean.Climate.DGPI
