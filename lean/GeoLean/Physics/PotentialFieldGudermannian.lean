import Mathlib
import GeoLean.Physics.MagnetostaticLaplace

/-!
# Source-bound Gudermannian potential-field filter guards

*Minerals* 13 (2023), 1312, DOI 10.3390/min13101312, physical PDF p. 4,
Eqs. (11) and (13). Both proposed edge filters have the printed form
`2 atan (tanh (2(-λ + vertical / horizontal)))`, with different inputs.

The theorems check range, shared-unit scaling and the exact zero and positive
response thresholds of the printed transform.
It does not prove the potential field arises from Maxwell or gravity field
equations, that the horizontal denominator is nonzero in measured data, that
Hilbert transforms or derivatives are discretized correctly, or that peaks
locate actual subsurface boundaries.
-/

namespace GeoLean.Physics.PotentialFieldGudermannian

/-- Common printed transform in the paper's GDT and GDH filters. -/
noncomputable def filter (lambda vertical horizontal : ℝ) : ℝ :=
  2 * Real.arctan (Real.tanh (2 * (-lambda + vertical / horizontal)))

/-- Both filters have an open output range of (-π, π), even before any
claim about subsurface edges or noise robustness. -/
theorem filter_range (lambda vertical horizontal : ℝ) :
    -Real.pi < filter lambda vertical horizontal ∧
      filter lambda vertical horizontal < Real.pi := by
  dsimp [filter]
  constructor
  · have h := Real.neg_pi_div_two_lt_arctan
      (Real.tanh (2 * (-lambda + vertical / horizontal)))
    linarith
  · have h := Real.arctan_lt_pi_div_two
      (Real.tanh (2 * (-lambda + vertical / horizontal)))
    linarith

/-- A shared nonzero scale on vertical and horizontal derivatives cancels
in the filter ratio. The denominator's nonzero premise is explicit. -/
theorem filter_common_unit_invariant
    (lambda vertical horizontal unitScale : ℝ)
    (horizontalNonzero : horizontal ≠ 0)
    (unitNonzero : unitScale ≠ 0) :
    filter lambda (unitScale * vertical) (unitScale * horizontal) =
      filter lambda vertical horizontal := by
  simp only [filter]
  congr 2
  field_simp

/-- The printed Gudermannian-domain transform crosses zero exactly when
its vertical-to-horizontal derivative ratio equals the selected `λ`.
The nonzero horizontal gradient is required by the physical formula. -/
theorem filter_zero_iff_ratio_eq_lambda
    (lambda vertical horizontal : ℝ)
    (horizontalNonzero : horizontal ≠ 0) :
    filter lambda vertical horizontal = 0 ↔
      vertical = lambda * horizontal := by
  constructor
  · intro hzero
    have hangle : Real.arctan
        (Real.tanh (2 * (-lambda + vertical / horizontal))) = 0 := by
      unfold filter at hzero
      linarith
    have htanh : Real.tanh (2 * (-lambda + vertical / horizontal)) = 0 :=
      Real.arctan_eq_zero_iff.mp hangle
    rw [Real.tanh_eq_sinh_div_cosh] at htanh
    have hcosh : Real.cosh (2 * (-lambda + vertical / horizontal)) ≠ 0 :=
      ne_of_gt (Real.cosh_pos _)
    have hsinh : Real.sinh (2 * (-lambda + vertical / horizontal)) = 0 := by
      exact (div_eq_zero_iff).mp htanh |>.resolve_right hcosh
    have hargument := Real.sinh_eq_zero.mp hsinh
    have hratio : vertical / horizontal = lambda := by linarith
    exact (div_eq_iff horizontalNonzero).mp hratio
  · intro hproduct
    have hratio : vertical / horizontal = lambda :=
      (div_eq_iff horizontalNonzero).mpr hproduct
    simp [filter, hratio]

/-- The response's sign is determined by the same ratio threshold.
This is an exact property of Eq. (11)/(13), not an edge-location theorem. -/
theorem filter_positive_iff_ratio_gt_lambda
    (lambda vertical horizontal : ℝ)
    (horizontalPositive : 0 < horizontal) :
    0 < filter lambda vertical horizontal ↔
      lambda * horizontal < vertical := by
  let argument := 2 * (-lambda + vertical / horizontal)
  have htanh_pos : 0 < Real.tanh argument ↔ 0 < argument := by
    rw [Real.tanh_eq_sinh_div_cosh,
      div_pos_iff_of_pos_right (Real.cosh_pos argument),
      Real.sinh_pos_iff]
  constructor
  · intro hfilter
    have hangle : 0 < Real.arctan (Real.tanh argument) := by
      unfold filter at hfilter
      dsimp [argument] at hfilter ⊢
      linarith
    have harg := htanh_pos.mp (Real.arctan_pos.mp hangle)
    dsimp [argument] at harg
    have hratio : lambda < vertical / horizontal := by linarith
    exact (lt_div_iff₀ horizontalPositive).mp hratio
  · intro hproduct
    have hratio : lambda < vertical / horizontal :=
      (lt_div_iff₀ horizontalPositive).mpr hproduct
    have harg : 0 < argument := by
      dsimp [argument]
      linarith
    have hangle : 0 < Real.arctan (Real.tanh argument) :=
      Real.arctan_pos.mpr (htanh_pos.mpr harg)
    unfold filter
    dsimp [argument] at hangle
    linarith

/-- Eq. (11): GDT uses the vertical and horizontal gradients of T. -/
noncomputable def gdt (lambda verticalT horizontalT : ℝ) : ℝ :=
  filter lambda verticalT horizontalT

/-- Eq. (13): GDH uses the vertical and horizontal gradients of HD. -/
noncomputable def gdh (lambda verticalHD horizontalHD : ℝ) : ℝ :=
  filter lambda verticalHD horizontalHD

theorem gdt_range (lambda verticalT horizontalT : ℝ) :
    -Real.pi < gdt lambda verticalT horizontalT ∧
      gdt lambda verticalT horizontalT < Real.pi :=
  filter_range lambda verticalT horizontalT

theorem gdh_range (lambda verticalHD horizontalHD : ℝ) :
    -Real.pi < gdh lambda verticalHD horizontalHD ∧
      gdh lambda verticalHD horizontalHD < Real.pi :=
  filter_range lambda verticalHD horizontalHD

theorem gdt_common_unit_invariant
    (lambda verticalT horizontalT unitScale : ℝ)
    (horizontalNonzero : horizontalT ≠ 0)
    (unitNonzero : unitScale ≠ 0) :
    gdt lambda (unitScale * verticalT) (unitScale * horizontalT) =
      gdt lambda verticalT horizontalT :=
  filter_common_unit_invariant lambda verticalT horizontalT unitScale
    horizontalNonzero unitNonzero

theorem gdh_common_unit_invariant
    (lambda verticalHD horizontalHD unitScale : ℝ)
    (horizontalNonzero : horizontalHD ≠ 0)
    (unitNonzero : unitScale ≠ 0) :
    gdh lambda (unitScale * verticalHD) (unitScale * horizontalHD) =
      gdh lambda verticalHD horizontalHD :=
  filter_common_unit_invariant lambda verticalHD horizontalHD unitScale
    horizontalNonzero unitNonzero

/-- The denominator printed in Eqs. (11) and (13). The input derivatives
must be supplied by a scientifically valid differentiation procedure. -/
noncomputable def horizontalGradient (dx dy : ℝ) : ℝ :=
  Real.sqrt (dx ^ 2 + dy ^ 2)

/-- Positive field-unit conversion commutes with the horizontal Euclidean
gradient magnitude printed in the two filter denominators. -/
theorem horizontalGradient_scale
    (unitScale dx dy : ℝ) (positiveUnit : 0 < unitScale) :
    horizontalGradient (unitScale * dx) (unitScale * dy) =
      unitScale * horizontalGradient dx dy := by
  dsimp [horizontalGradient]
  have algebra :
      (unitScale * dx) ^ 2 + (unitScale * dy) ^ 2 =
        unitScale ^ 2 * (dx ^ 2 + dy ^ 2) := by ring
  rw [algebra, Real.sqrt_mul (sq_nonneg unitScale), Real.sqrt_sq positiveUnit.le]

/-- The source's Eq. (12) uses an absolute value around a sum of squares. -/
def sourceT (dxdz dydz : ℝ) : ℝ :=
  |dxdz ^ 2 + dydz ^ 2|

theorem sourceT_eq_sum_squares (dxdz dydz : ℝ) :
    sourceT dxdz dydz = dxdz ^ 2 + dydz ^ 2 := by
  dsimp [sourceT]
  exact abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The ITH amplitude printed immediately below Eq. (14). The directional
Hilbert transform outputs are separate inputs, as in the source method. -/
noncomputable def ith (dxdz dydz : ℝ) : ℝ :=
  Real.sqrt (dxdz ^ 2 + dydz ^ 2)

/-- Eq. (12) and the ITH definition below Eq. (14) represent the same
nonnegative squared derivative amplitude. -/
theorem sourceT_eq_ith_sq (dxdz dydz : ℝ) :
    sourceT dxdz dydz = ith dxdz dydz ^ 2 := by
  rw [sourceT_eq_sum_squares]
  unfold ith
  rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

/-- Proposed source Eq. (14), with the source's literal `2 + sqrt(...)`
denominator. `hilbertX` and `hilbertY` are outputs of the declared two-
dimensional directional Hilbert transforms. -/
noncomputable def hd (hilbertX hilbertY ithValue : ℝ) : ℝ :=
  ithValue ^ 2 /
    (2 + Real.sqrt (hilbertX ^ 2 + hilbertY ^ 2 + ithValue ^ 2))

/-- The Eq. (14) denominator is at least two for every real input, so the
printed normalization never divides by zero. -/
theorem hd_denominator_ge_two (hilbertX hilbertY ithValue : ℝ) :
    2 ≤ 2 + Real.sqrt (hilbertX ^ 2 + hilbertY ^ 2 + ithValue ^ 2) := by
  have hsum : 0 ≤ hilbertX ^ 2 + hilbertY ^ 2 + ithValue ^ 2 := by
    positivity
  have hsqrt := Real.sqrt_nonneg (hilbertX ^ 2 + hilbertY ^ 2 + ithValue ^ 2)
  linarith

/-- Eq. (14) has a nonnegative value; it cannot create a negative edge
amplitude from any real directional Hilbert outputs. -/
theorem hd_nonnegative (hilbertX hilbertY ithValue : ℝ) :
    0 ≤ hd hilbertX hilbertY ithValue := by
  unfold hd
  have hden : 0 <
      2 + Real.sqrt (hilbertX ^ 2 + hilbertY ^ 2 + ithValue ^ 2) := by
    have h := hd_denominator_ge_two hilbertX hilbertY ithValue
    linarith
  exact div_nonneg (sq_nonneg _) (le_of_lt hden)

/-- Eq. (14) cannot exceed half of the squared ITH amplitude. -/
theorem hd_le_half_ith_sq (hilbertX hilbertY ithValue : ℝ) :
    hd hilbertX hilbertY ithValue ≤ ithValue ^ 2 / 2 := by
  unfold hd
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    (hd_denominator_ge_two hilbertX hilbertY ithValue)

/-- Eq. (11) with its printed horizontal-gradient denominator. -/
noncomputable def gdtFromDerivatives
    (lambda dTdz dTdx dTdy : ℝ) : ℝ :=
  gdt lambda dTdz (horizontalGradient dTdx dTdy)

/-- Eq. (13) with its printed horizontal-gradient denominator. -/
noncomputable def gdhFromDerivatives
    (lambda dHDdz dHDdx dHDdy : ℝ) : ℝ :=
  gdh lambda dHDdz (horizontalGradient dHDdx dHDdy)

theorem gdtFromDerivatives_range
    (lambda dTdz dTdx dTdy : ℝ)
    (nonzeroHorizontalGradient : 0 < dTdx ^ 2 + dTdy ^ 2) :
    0 < horizontalGradient dTdx dTdy ∧
      -Real.pi < gdtFromDerivatives lambda dTdz dTdx dTdy ∧
      gdtFromDerivatives lambda dTdz dTdx dTdy < Real.pi := by
  exact ⟨Real.sqrt_pos.2 nonzeroHorizontalGradient,
    gdt_range lambda dTdz (horizontalGradient dTdx dTdy)⟩

theorem gdhFromDerivatives_range
    (lambda dHDdz dHDdx dHDdy : ℝ)
    (nonzeroHorizontalGradient : 0 < dHDdx ^ 2 + dHDdy ^ 2) :
    0 < horizontalGradient dHDdx dHDdy ∧
      -Real.pi < gdhFromDerivatives lambda dHDdz dHDdx dHDdy ∧
      gdhFromDerivatives lambda dHDdz dHDdx dHDdy < Real.pi := by
  exact ⟨Real.sqrt_pos.2 nonzeroHorizontalGradient,
    gdh_range lambda dHDdz (horizontalGradient dHDdx dHDdy)⟩

theorem gdtFromDerivatives_unit_invariant
    (lambda dTdz dTdx dTdy unitScale : ℝ)
    (positiveUnit : 0 < unitScale)
    (nonzeroHorizontalGradient : 0 < dTdx ^ 2 + dTdy ^ 2) :
    gdtFromDerivatives lambda (unitScale * dTdz)
        (unitScale * dTdx) (unitScale * dTdy) =
      gdtFromDerivatives lambda dTdz dTdx dTdy := by
  dsimp [gdtFromDerivatives]
  rw [horizontalGradient_scale unitScale dTdx dTdy positiveUnit]
  exact gdt_common_unit_invariant lambda dTdz
    (horizontalGradient dTdx dTdy) unitScale
    (ne_of_gt (Real.sqrt_pos.2 nonzeroHorizontalGradient))
    (ne_of_gt positiveUnit)

theorem gdhFromDerivatives_unit_invariant
    (lambda dHDdz dHDdx dHDdy unitScale : ℝ)
    (positiveUnit : 0 < unitScale)
    (nonzeroHorizontalGradient : 0 < dHDdx ^ 2 + dHDdy ^ 2) :
    gdhFromDerivatives lambda (unitScale * dHDdz)
        (unitScale * dHDdx) (unitScale * dHDdy) =
      gdhFromDerivatives lambda dHDdz dHDdx dHDdy := by
  dsimp [gdhFromDerivatives]
  rw [horizontalGradient_scale unitScale dHDdx dHDdy positiveUnit]
  exact gdh_common_unit_invariant lambda dHDdz
    (horizontalGradient dHDdx dHDdy) unitScale
    (ne_of_gt (Real.sqrt_pos.2 nonzeroHorizontalGradient))
    (ne_of_gt positiveUnit)

#print axioms gdt_range
#print axioms gdh_range
#print axioms gdt_common_unit_invariant
#print axioms filter_zero_iff_ratio_eq_lambda
#print axioms filter_positive_iff_ratio_gt_lambda
#print axioms gdh_common_unit_invariant
#print axioms sourceT_eq_sum_squares
#print axioms horizontalGradient_scale
#print axioms sourceT_eq_ith_sq
#print axioms hd_denominator_ge_two
#print axioms hd_nonnegative
#print axioms hd_le_half_ith_sq
#print axioms gdtFromDerivatives_range
#print axioms gdhFromDerivatives_range
#print axioms gdtFromDerivatives_unit_invariant
#print axioms gdhFromDerivatives_unit_invariant
#print axioms GeoLean.Physics.MagnetostaticLaplace.laplacian_zero_of_gauss_magnetic
#print axioms GeoLean.Physics.MagnetostaticLaplace.separated_mode_laplacian_zero

end GeoLean.Physics.PotentialFieldGudermannian
