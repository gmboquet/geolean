import Mathlib

/-!
# Table 1 predictor transformations for the dynamic genesis potential index

The decimal constants below are exact rational scalings of the supplied real
fields.  Positivity is proved only from the bounds needed for real logarithms;
the climatological log ranges in the article are not used as hidden premises.

The printed `f` candidate has an opening absolute-value bar but no visible
closing bar.  `coriolisRatio` therefore takes the wrapping operation as an
explicit argument.  `coriolisAbsoluteValueReading` is only one explicitly named
reading, not a silent repair of the printed notation.
-/

namespace GeoLean.Climate.DGPI

noncomputable section

/-- Supplied physical fields and derivatives used by Table 1. -/
structure RawInputs where
  ws200 : ℝ
  ws850 : ℝ
  u200 : ℝ
  u850 : ℝ
  omega500 : ℝ
  zeta850 : ℝ
  coriolis : ℝ
  coriolisAt10N : ℝ
  du500dy : ℝ
  du850dx : ℝ
  rh600 : ℝ
  mpi : ℝ
  sst : ℝ
  tropicalMeanSst : ℝ

/-- The eleven transformed candidate predictors in their Table 1 order. -/
structure Values where
  vs : ℝ
  vzs : ℝ
  omega : ℝ
  zetaA : ℝ
  f : ℝ
  zetaR : ℝ
  uy : ℝ
  ux : ℝ
  r : ℝ
  vpot : ℝ
  sstA : ℝ

/-- `Vs = 2.0 + 0.1 |ws200 - ws850|`. -/
def verticalWindShear (ws200 ws850 : ℝ) : ℝ :=
  2 + (1 / 10 : ℝ) * |ws200 - ws850|

/-- `Vzs = 10 - 0.1 (u200 - u850)`. -/
def zonalWindShear (u200 u850 : ℝ) : ℝ :=
  10 - (1 / 10 : ℝ) * (u200 - u850)

/-- `omega = 5.0 - 20 omega500`. -/
def verticalVelocity (omega500 : ℝ) : ℝ :=
  5 - 20 * omega500

/-- `zeta_a = 5.5 + |(zeta850 + f) × 10^5|`. -/
def absoluteVorticity (zeta850 coriolis : ℝ) : ℝ :=
  (11 / 2 : ℝ) + |(zeta850 + coriolis) * 10 ^ 5|

/-- Parameterized reading of the incompletely printed `f` transformation. -/
def coriolisRatio (wrap : ℝ → ℝ) (coriolis coriolisAt10N : ℝ) : ℝ :=
  1 + wrap (coriolis / coriolisAt10N)

/-- The conventional absolute-value reading, kept separate from the source hold. -/
def coriolisAbsoluteValueReading (coriolis coriolisAt10N : ℝ) : ℝ :=
  coriolisRatio abs coriolis coriolisAt10N

/-- `zeta_r = 6.0 + zeta850 × 10^5`. -/
def relativeVorticity (zeta850 : ℝ) : ℝ :=
  6 + zeta850 * 10 ^ 5

/-- `Uy = 5.5 - (du500/dy) × 10^5`. -/
def meridionalWindGradient (du500dy : ℝ) : ℝ :=
  (11 / 2 : ℝ) - du500dy * 10 ^ 5

/-- `Ux = 5.0 - 2 (du850/dx) × 10^5`. -/
def zonalWindGradient (du850dx : ℝ) : ℝ :=
  5 - 2 * du850dx * 10 ^ 5

/-- `R = 2.0 + RH600/7`. -/
def relativeHumidity (rh600 : ℝ) : ℝ :=
  2 + rh600 / 7

/-- `Vpot = 2.0 + MPI/20`. -/
def potentialIntensity (mpi : ℝ) : ℝ :=
  2 + mpi / 20

/-- `SSTa = 9.0 + 0.5 (SST - tropicalMeanSST)`. -/
def seaSurfaceTemperatureAnomaly (sst tropicalMeanSst : ℝ) : ℝ :=
  9 + (1 / 2 : ℝ) * (sst - tropicalMeanSst)

/-- Apply all eleven Table 1 transformations to supplied fields. -/
def transform (wrap : ℝ → ℝ) (input : RawInputs) : Values where
  vs := verticalWindShear input.ws200 input.ws850
  vzs := zonalWindShear input.u200 input.u850
  omega := verticalVelocity input.omega500
  zetaA := absoluteVorticity input.zeta850 input.coriolis
  f := coriolisRatio wrap input.coriolis input.coriolisAt10N
  zetaR := relativeVorticity input.zeta850
  uy := meridionalWindGradient input.du500dy
  ux := zonalWindGradient input.du850dx
  r := relativeHumidity input.rh600
  vpot := potentialIntensity input.mpi
  sstA := seaSurfaceTemperatureAnomaly input.sst input.tropicalMeanSst

/-- All eleven logged candidates are strictly positive. -/
def Values.Positive (value : Values) : Prop :=
  0 < value.vs ∧ 0 < value.vzs ∧ 0 < value.omega ∧ 0 < value.zetaA ∧
    0 < value.f ∧ 0 < value.zetaR ∧ 0 < value.uy ∧ 0 < value.ux ∧
    0 < value.r ∧ 0 < value.vpot ∧ 0 < value.sstA

theorem verticalWindShear_pos (ws200 ws850 : ℝ) :
    0 < verticalWindShear ws200 ws850 := by
  unfold verticalWindShear
  positivity

theorem absoluteVorticity_pos (zeta850 coriolis : ℝ) :
    0 < absoluteVorticity zeta850 coriolis := by
  unfold absoluteVorticity
  positivity

theorem zonalWindShear_pos {u200 u850 : ℝ} (h : u200 - u850 < 100) :
    0 < zonalWindShear u200 u850 := by
  unfold zonalWindShear
  linarith

theorem verticalVelocity_pos {omega500 : ℝ} (h : omega500 < 1 / 4) :
    0 < verticalVelocity omega500 := by
  unfold verticalVelocity
  linarith

theorem coriolisRatio_pos {wrap : ℝ → ℝ} {coriolis coriolisAt10N : ℝ}
    (h : 0 < 1 + wrap (coriolis / coriolisAt10N)) :
    0 < coriolisRatio wrap coriolis coriolisAt10N := h

theorem relativeVorticity_pos {zeta850 : ℝ} (h : -(6 : ℝ) / 10 ^ 5 < zeta850) :
    0 < relativeVorticity zeta850 := by
  have h' := mul_lt_mul_of_pos_right h (show 0 < (10 : ℝ) ^ 5 by positivity)
  unfold relativeVorticity
  field_simp at h'
  linarith

theorem meridionalWindGradient_pos {du500dy : ℝ}
    (h : du500dy < (11 / 2 : ℝ) / 10 ^ 5) :
    0 < meridionalWindGradient du500dy := by
  have h' := mul_lt_mul_of_pos_right h (show 0 < (10 : ℝ) ^ 5 by positivity)
  unfold meridionalWindGradient
  field_simp at h'
  linarith

theorem zonalWindGradient_pos {du850dx : ℝ}
    (h : du850dx < (5 : ℝ) / (2 * 10 ^ 5)) :
    0 < zonalWindGradient du850dx := by
  have h' := mul_lt_mul_of_pos_right h (show 0 < (2 : ℝ) * 10 ^ 5 by positivity)
  unfold zonalWindGradient
  field_simp at h'
  linarith

theorem relativeHumidity_pos_of_nonneg {rh600 : ℝ} (h : 0 ≤ rh600) :
    0 < relativeHumidity rh600 := by
  have hr : 0 ≤ rh600 / 7 := div_nonneg h (by norm_num)
  unfold relativeHumidity
  linarith

theorem potentialIntensity_pos_of_nonneg {mpi : ℝ} (h : 0 ≤ mpi) :
    0 < potentialIntensity mpi := by
  have hm : 0 ≤ mpi / 20 := div_nonneg h (by norm_num)
  unfold potentialIntensity
  linarith

theorem seaSurfaceTemperatureAnomaly_pos {sst tropicalMeanSst : ℝ}
    (h : -18 < sst - tropicalMeanSst) :
    0 < seaSurfaceTemperatureAnomaly sst tropicalMeanSst := by
  unfold seaSurfaceTemperatureAnomaly
  linarith

/-- Sufficient pointwise bounds make every transformed candidate loggable. -/
theorem transform_positive (wrap : ℝ → ℝ) (input : RawInputs)
    (hu : input.u200 - input.u850 < 100)
    (homega : input.omega500 < 1 / 4)
    (hf : 0 < 1 + wrap (input.coriolis / input.coriolisAt10N))
    (hzeta : -(6 : ℝ) / 10 ^ 5 < input.zeta850)
    (huy : input.du500dy < (11 / 2 : ℝ) / 10 ^ 5)
    (hux : input.du850dx < (5 : ℝ) / (2 * 10 ^ 5))
    (hrh : 0 ≤ input.rh600) (hmpi : 0 ≤ input.mpi)
    (hsst : -18 < input.sst - input.tropicalMeanSst) :
    (transform wrap input).Positive := by
  refine ⟨verticalWindShear_pos _ _, zonalWindShear_pos hu,
    verticalVelocity_pos homega, absoluteVorticity_pos _ _, hf,
    relativeVorticity_pos hzeta, meridionalWindGradient_pos huy,
    zonalWindGradient_pos hux, relativeHumidity_pos_of_nonneg hrh,
    potentialIntensity_pos_of_nonneg hmpi, seaSurfaceTemperatureAnomaly_pos hsst⟩

end

end GeoLean.Climate.DGPI
