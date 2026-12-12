import GeoLean.Climate.DGPI.Regression

/-!
# Approximate equation-(5) DGPI with explicit diagnostic masks

The unmasked expression uses transformed predictors and the printed rounded
powers.  `printedStrictMask` follows the literal inequalities `SST < 26` and
`|latitude| < 5`, leaving equality unmasked.  `strictProse` instead requires
`26 < SST` and `5 < |latitude|`, masking equality.  Keeping both conventions
avoids inventing an equality rule that the article does not settle.

The rounded response is not asserted to equal the unrounded fitted response,
and no numerical approximation bound is supplied.
-/

namespace GeoLean.Climate.DGPI

noncomputable section

/-- Two explicit conventions for the unresolved mask boundary equalities. -/
inductive MaskConvention where
  | printedStrictMask
  | strictProse
  deriving DecidableEq

/-- Diagnostic cold-SST/equatorial mask predicate. -/
def masked (convention : MaskConvention) (sst latitude : ℝ) : Prop :=
  match convention with
  | .printedStrictMask => sst < 26 ∨ |latitude| < 5
  | .strictProse => sst ≤ 26 ∨ |latitude| ≤ 5

/-- Positive multiplicative factor before the inverse-log shift by one. -/
def approximateFactor (p : Dynamic) : ℝ :=
  p.vs⁻¹ * p.uy ^ 2 * p.omega ^ 3 * p.zetaA ^ 2 * Real.exp (-12)

/-- Printed approximate equation (5), before applying the diagnostic mask. -/
def approximateDGPI (p : Dynamic) : ℝ := approximateFactor p - 1

/-- Masked scalar DGPI evaluation under a declared boundary convention. -/
def maskedDGPI (convention : MaskConvention) (p : Dynamic) (sst latitude : ℝ) : ℝ := by
  classical
  exact if masked convention sst latitude then 0 else approximateDGPI p

/-- Supplied scalar fields on an arbitrary grid index type. -/
structure GridInput (ι : Type*) where
  predictor : ι → Dynamic
  sst : ι → ℝ
  latitude : ι → ℝ

/-- Pointwise masked DGPI composition on any supplied grid. -/
def evaluateGrid {ι : Type*} (convention : MaskConvention)
    (input : GridInput ι) (i : ι) : ℝ :=
  maskedDGPI convention (input.predictor i) (input.sst i) (input.latitude i)

/-- The rounded four-factor linear predictor underlying equation (5). -/
def approximateLogLinear (p : Dynamic) : ℝ :=
  fourLogLinear (-12) (-1) 2 3 2 p

/-- A simple strictly positive witness used for nonvacuity checks. -/
def unitDynamic : Dynamic := ⟨1, 1, 1, 1⟩

theorem Dynamic.Positive.vs_ne_zero {p : Dynamic} (hp : p.Positive) : p.vs ≠ 0 :=
  ne_of_gt hp.1

/-- On the explicit nonzero-`Vs` domain, the inverse factor is ordinary division. -/
theorem approximateFactor_eq_div (p : Dynamic) (hvs : p.vs ≠ 0) :
    approximateFactor p =
      (p.uy ^ 2 * p.omega ^ 3 * p.zetaA ^ 2 * Real.exp (-12)) / p.vs := by
  unfold approximateFactor
  field_simp

theorem one_add_approximateDGPI (p : Dynamic) :
    1 + approximateDGPI p = approximateFactor p := by
  unfold approximateDGPI
  ring

theorem approximateFactor_pos {p : Dynamic} (hp : p.Positive) :
    0 < approximateFactor p := by
  rcases hp with ⟨hvs, huy, homega, hzeta⟩
  unfold approximateFactor
  positivity

theorem one_add_approximateDGPI_pos {p : Dynamic} (hp : p.Positive) :
    0 < 1 + approximateDGPI p := by
  rw [one_add_approximateDGPI]
  exact approximateFactor_pos hp

/-- The shifted approximate DGPI has the expected four logged powers. -/
theorem log_one_add_approximateDGPI {p : Dynamic} (hp : p.Positive) :
    Real.log (1 + approximateDGPI p) =
      -Real.log p.vs + 2 * Real.log p.uy + 3 * Real.log p.omega +
        2 * Real.log p.zetaA - 12 := by
  rcases hp with ⟨hvs, huy, homega, hzeta⟩
  rw [one_add_approximateDGPI]
  unfold approximateFactor
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (by positivity) (pow_ne_zero _ hzeta.ne'),
    Real.log_mul (by positivity) (pow_ne_zero _ homega.ne'),
    Real.log_mul (inv_ne_zero hvs.ne') (pow_ne_zero _ huy.ne')]
  simp only [Real.log_inv, Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  ring

theorem log_one_add_approximateDGPI_eq_approximateLogLinear {p : Dynamic}
    (hp : p.Positive) :
    Real.log (1 + approximateDGPI p) = approximateLogLinear p := by
  rw [log_one_add_approximateDGPI hp]
  unfold approximateLogLinear fourLogLinear
  ring

/-- Equation (5) is the rounded four-factor exponential response on its domain. -/
theorem approximateDGPI_eq_fourResponse {p : Dynamic} (hp : p.Positive) :
    approximateDGPI p = fourResponse (-12) (-1) 2 3 2 p := by
  have he := congrArg Real.exp (log_one_add_approximateDGPI_eq_approximateLogLinear hp)
  rw [Real.exp_log (one_add_approximateDGPI_pos hp)] at he
  unfold approximateLogLinear at he
  unfold fourResponse
  linarith

theorem maskedDGPI_eq_zero_of_masked (convention : MaskConvention)
    (p : Dynamic) {sst latitude : ℝ} (h : masked convention sst latitude) :
    maskedDGPI convention p sst latitude = 0 := by
  unfold maskedDGPI
  exact if_pos h

theorem maskedDGPI_eq_approximateDGPI_of_not_masked (convention : MaskConvention)
    (p : Dynamic) {sst latitude : ℝ} (h : ¬ masked convention sst latitude) :
    maskedDGPI convention p sst latitude = approximateDGPI p := by
  unfold maskedDGPI
  exact if_neg h

theorem maskedDGPI_eq_zero_or_approximateDGPI (convention : MaskConvention)
    (p : Dynamic) (sst latitude : ℝ) :
    maskedDGPI convention p sst latitude = 0 ∨
      maskedDGPI convention p sst latitude = approximateDGPI p := by
  by_cases h : masked convention sst latitude
  · exact Or.inl (maskedDGPI_eq_zero_of_masked convention p h)
  · exact Or.inr (maskedDGPI_eq_approximateDGPI_of_not_masked convention p h)

theorem maskedDGPI_zero_of_sst_lt (convention : MaskConvention)
    (p : Dynamic) {sst latitude : ℝ} (h : sst < 26) :
    maskedDGPI convention p sst latitude = 0 := by
  apply maskedDGPI_eq_zero_of_masked
  cases convention <;> simp [masked, h, h.le]

theorem maskedDGPI_zero_of_abs_latitude_lt (convention : MaskConvention)
    (p : Dynamic) {sst latitude : ℝ} (h : |latitude| < 5) :
    maskedDGPI convention p sst latitude = 0 := by
  apply maskedDGPI_eq_zero_of_masked
  cases convention <;> simp [masked, h, h.le]

/-- Literal-inequality convention: the `SST = 26` boundary is unmasked. -/
theorem printedStrictMask_sst_boundary (p : Dynamic) {latitude : ℝ}
    (h : 5 ≤ |latitude|) :
    maskedDGPI .printedStrictMask p 26 latitude = approximateDGPI p := by
  apply maskedDGPI_eq_approximateDGPI_of_not_masked
  simp [masked, not_lt_of_ge h]

/-- Literal-inequality convention: the `|latitude| = 5` boundary is unmasked. -/
theorem printedStrictMask_latitude_boundary (p : Dynamic) {sst latitude : ℝ}
    (hsst : 26 ≤ sst) (hlat : |latitude| = 5) :
    maskedDGPI .printedStrictMask p sst latitude = approximateDGPI p := by
  apply maskedDGPI_eq_approximateDGPI_of_not_masked
  simp [masked, not_lt_of_ge hsst, hlat]

/-- Strict-prose convention: the `SST = 26` boundary is masked. -/
theorem strictProse_sst_boundary (p : Dynamic) (latitude : ℝ) :
    maskedDGPI .strictProse p 26 latitude = 0 := by
  apply maskedDGPI_eq_zero_of_masked
  simp [masked]

/-- Strict-prose convention: the `|latitude| = 5` boundary is masked. -/
theorem strictProse_latitude_boundary (p : Dynamic) (sst latitude : ℝ)
    (hlat : |latitude| = 5) : maskedDGPI .strictProse p sst latitude = 0 := by
  apply maskedDGPI_eq_zero_of_masked
  simp [masked, hlat]

theorem maskedDGPI_of_warm_offEquatorial (convention : MaskConvention)
    (p : Dynamic) {sst latitude : ℝ} (hsst : 26 < sst) (hlat : 5 < |latitude|) :
    maskedDGPI convention p sst latitude = approximateDGPI p := by
  apply maskedDGPI_eq_approximateDGPI_of_not_masked
  cases convention <;>
    simp [masked, hsst, hlat, not_lt_of_ge hsst.le, not_lt_of_ge hlat.le]

/-- Both mask conventions are symmetric between northern and southern latitudes. -/
theorem maskedDGPI_neg_latitude (convention : MaskConvention)
    (p : Dynamic) (sst latitude : ℝ) :
    maskedDGPI convention p sst (-latitude) = maskedDGPI convention p sst latitude := by
  unfold maskedDGPI masked
  cases convention <;> simp

@[simp] theorem evaluateGrid_apply {ι : Type*} (convention : MaskConvention)
    (input : GridInput ι) (i : ι) :
    evaluateGrid convention input i =
      maskedDGPI convention (input.predictor i) (input.sst i) (input.latitude i) := rfl

theorem evaluateGrid_zero_of_masked {ι : Type*} (convention : MaskConvention)
    (input : GridInput ι) (i : ι)
    (h : masked convention (input.sst i) (input.latitude i)) :
    evaluateGrid convention input i = 0 :=
  maskedDGPI_eq_zero_of_masked convention (input.predictor i) h

theorem evaluateGrid_eq_approximateDGPI_of_not_masked {ι : Type*}
    (convention : MaskConvention) (input : GridInput ι) (i : ι)
    (h : ¬ masked convention (input.sst i) (input.latitude i)) :
    evaluateGrid convention input i = approximateDGPI (input.predictor i) :=
  maskedDGPI_eq_approximateDGPI_of_not_masked convention (input.predictor i) h

/-- At the unit predictor, the printed rounded and unrounded responses differ. -/
theorem unroundedResponse_unit_ne_approximateDGPI_unit :
    unroundedResponse unitDynamic ≠ approximateDGPI unitDynamic := by
  have he : Real.exp (-12) < Real.exp (-118 / 10 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  norm_num [unroundedResponse, unroundedLogLinear, fourLogLinear,
    approximateDGPI, approximateFactor, unitDynamic]

end

end GeoLean.Climate.DGPI
