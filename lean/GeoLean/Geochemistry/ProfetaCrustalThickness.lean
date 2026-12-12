import GeoLean.Analysis.PositiveDomainInverse

/-!
# Profeta et al. (2015): bounded crustal-thickness proxy algebra

Source: OA-GEO-W2424453843, *Quantifying crustal thickness over time in
magmatic arcs*, publisher version of record, physical PDF page 3, Eqs. (1)–(2).
The original PDF has SHA-256
`51336df789bfb7565a8c652eeb2955260cfc58a5b1daf17f70c0a1548bfe4149`.
The normalized original-page review has SHA-256
`f44dbea88679d833f2de6e27d83959994ed48124e59c4f18da1bfd081859dec0`.

Eq. (1) prints `Sr/Y = 0.9 d_m - 7.25` and the rounded inverse
`d_m = 1.11 Sr/Y + 8.05`.  Eq. (2) prints
`La/Yb_n = 0.98 exp(0.047 d_m)` and the rounded inverse
`d_m = 21.277 log(1.0204 La/Yb_n)`.  Here `d_m` is depth to Moho in km,
`Sr/Y` is dimensionless, and `La/Yb_n` is dimensionless and normalized to the
McDonough–Sun chondritic values.  The logarithm requires a positive ratio.

The exact forward inverses are proved separately from the printed rounded
inverses.  No theorem asserts that a rounded printed inverse is exactly equal
to an exact forward inverse.  The residuals below are algebraic consequences
of treating printed decimals as exact rational review inputs; they are not
statistical uncertainty estimates.

Scientific regime: empirical, averaged low-magnesium intermediate arc rocks
in modern subduction-arc calibration and cautiously transferred ancient-arc
applications.  No raw-data fit, Thompson Tau replay, uncertainty propagation,
ancient validation, or geological uniqueness claim is made.
-/

namespace GeoLean.Geochemistry.ProfetaCrustalThickness

open GeoLean.Analysis.PositiveDomainInverse

noncomputable section

/-- Depth to Moho in kilometres. -/
@[ext]
structure DepthKm where
  value : ℝ

/-- A dimensionless whole-rock ratio. -/
@[ext]
structure DimensionlessRatio where
  value : ℝ

/-- Eq. (1) forward empirical fit: dimensionless `Sr/Y` from depth in km.
The slope has `(Sr/Y)/km` units and the intercept has `Sr/Y` units. -/
def srYForward (d : DepthKm) : DimensionlessRatio :=
  ⟨affineForward (9 / 10) (-29 / 4) d.value⟩

/-- Exact inverse of the Eq. (1) forward fit, distinct from the printed
rounded inverse.  The result is in km. -/
def srYExactInverse (s : DimensionlessRatio) : DepthKm :=
  ⟨affineInverse (9 / 10) (-29 / 4) s.value⟩

/-- Eq. (1)'s separately printed rounded inverse, with coefficients exactly
`1.11` and `8.05` as decimals. -/
def srYPrintedRoundedInverse (s : DimensionlessRatio) : DepthKm :=
  ⟨(111 / 100 : ℝ) * s.value + (161 / 20 : ℝ)⟩

/-- Eq. (2) forward empirical fit: dimensionless chondrite-normalized
`La/Yb_n` from depth in km.  The exponent coefficient is `0.047 km⁻¹`. -/
def laYbForward (d : DepthKm) : DimensionlessRatio :=
  ⟨exponentialForward (49 / 50) (47 / 1000) d.value⟩

/-- Exact positive-domain inverse of the Eq. (2) forward fit, distinct from
the printed rounded inverse. -/
def laYbExactInverse (l : DimensionlessRatio) : DepthKm :=
  ⟨logarithmicInverse (49 / 50) (47 / 1000) l.value⟩

/-- Eq. (2)'s separately printed rounded inverse, with coefficients exactly
`21.277` and `1.0204` as decimals. -/
def laYbPrintedRoundedInverse (l : DimensionlessRatio) : DepthKm :=
  ⟨(21277 / 1000 : ℝ) * Real.log ((2551 / 2500 : ℝ) * l.value)⟩

/-- Exact rational expansion of the Eq. (1) forward inverse. -/
theorem srYExactInverse_value (s : DimensionlessRatio) :
    (srYExactInverse s).value = (10 / 9 : ℝ) * s.value + (145 / 18 : ℝ) := by
  simp only [srYExactInverse, affineInverse]
  field_simp
  ring

/-- Exact rational expansion of the Eq. (2) forward inverse. -/
theorem laYbExactInverse_value (l : DimensionlessRatio) :
    (laYbExactInverse l).value =
      (1000 / 47 : ℝ) * Real.log ((50 / 49 : ℝ) * l.value) := by
  simp only [laYbExactInverse, logarithmicInverse]
  have harg : l.value / (49 / 50 : ℝ) = (50 / 49 : ℝ) * l.value := by
    field_simp
  rw [harg]
  field_simp

/-- Eq. (2) always returns a positive ratio because its prefactor is positive. -/
theorem laYbForward_pos (d : DepthKm) : 0 < (laYbForward d).value := by
  exact exponentialForward_pos (by norm_num)

/-- Exact Eq. (1) forward-then-inverse composition. -/
theorem srYExactInverse_srYForward (d : DepthKm) :
    srYExactInverse (srYForward d) = d := by
  apply DepthKm.ext
  exact affineInverse_forward (by norm_num)

/-- Exact Eq. (1) inverse-then-forward composition. -/
theorem srYForward_srYExactInverse (s : DimensionlessRatio) :
    srYForward (srYExactInverse s) = s := by
  apply DimensionlessRatio.ext
  exact affineForward_inverse (by norm_num)

/-- Exact Eq. (2) forward-then-inverse composition. -/
theorem laYbExactInverse_laYbForward (d : DepthKm) :
    laYbExactInverse (laYbForward d) = d := by
  apply DepthKm.ext
  exact logarithmicInverse_exponentialForward (by norm_num) (by norm_num)

/-- Exact positive-domain Eq. (2) inverse-then-forward composition. -/
theorem laYbForward_laYbExactInverse (l : DimensionlessRatio)
    (ratioPositive : 0 < l.value) :
    laYbForward (laYbExactInverse l) = l := by
  apply DimensionlessRatio.ext
  exact exponentialForward_logarithmicInverse (by norm_num) (by norm_num) ratioPositive

/-- Exact-minus-printed discrepancy for Eq. (1), in km. -/
theorem srY_exact_minus_printed (s : DimensionlessRatio) :
    (srYExactInverse s).value - (srYPrintedRoundedInverse s).value =
      (s.value + 5) / 900 := by
  rw [srYExactInverse_value]
  simp only [srYPrintedRoundedInverse]
  ring

/-- Composition of Eq. (1)'s rounded printed inverse with its forward fit.
The residual `0.999*d + 0.0025 km` is not the identity function. -/
theorem srYPrintedRoundedInverse_srYForward (d : DepthKm) :
    (srYPrintedRoundedInverse (srYForward d)).value =
      (999 / 1000 : ℝ) * d.value + (1 / 400 : ℝ) := by
  simp only [srYPrintedRoundedInverse, srYForward, affineForward]
  ring

/-- Exact-minus-rounded composition discrepancy for Eq. (1), in km. -/
theorem srY_forward_exact_minus_rounded (d : DepthKm) :
    d.value - (srYPrintedRoundedInverse (srYForward d)).value =
      (d.value - (5 / 2 : ℝ)) / 1000 := by
  rw [srYPrintedRoundedInverse_srYForward]
  ring

/-- Positive physical-scale witness: Eq. (1)'s forward ratio is positive at
50 km.  This is a nonvacuity witness, not a validation of the empirical fit. -/
theorem srYForward_fifty_pos : 0 < (srYForward ⟨50⟩).value := by
  norm_num [srYForward, affineForward]

/-- At 50 km the exact-minus-rounded Eq. (1) composition residual is exactly
`0.0475 km`, so the printed rounded composition is not exact there. -/
theorem srY_forward_rounded_discrepancy_at_fifty :
    (50 : ℝ) - (srYPrintedRoundedInverse (srYForward ⟨50⟩)).value =
      (19 / 400 : ℝ) := by
  rw [srY_forward_exact_minus_rounded]
  norm_num

/-- The Eq. (1) rounded printed composition is not the identity at 50 km. -/
theorem srY_rounded_composition_not_identity_at_fifty :
    srYPrintedRoundedInverse (srYForward ⟨50⟩) ≠ ⟨50⟩ := by
  intro h
  have hv := congrArg DepthKm.value h
  have hr := srY_forward_rounded_discrepancy_at_fifty
  rw [hv] at hr
  norm_num at hr

/-- Composition of Eq. (2)'s rounded printed inverse with its forward fit.
The constant uses `1.0204 * 0.98 = 124999/125000`. -/
theorem laYbPrintedRoundedInverse_laYbForward (d : DepthKm) :
    (laYbPrintedRoundedInverse (laYbForward d)).value =
      (1000019 / 1000000 : ℝ) * d.value +
        (21277 / 1000 : ℝ) * Real.log (124999 / 125000) := by
  simp only [laYbPrintedRoundedInverse, laYbForward, exponentialForward]
  have hprod :
      (2551 / 2500 : ℝ) * ((49 / 50 : ℝ) * Real.exp ((47 / 1000 : ℝ) * d.value)) =
        (124999 / 125000 : ℝ) * Real.exp ((47 / 1000 : ℝ) * d.value) := by
    ring
  rw [hprod, Real.log_mul (by norm_num : (124999 / 125000 : ℝ) ≠ 0)
    (Real.exp_ne_zero _), Real.log_exp]
  ring

/-- Exact-minus-printed discrepancy for Eq. (2), in km, for every positive
chondrite-normalized ratio. -/
theorem laYb_exact_minus_printed (l : DimensionlessRatio)
    (ratioPositive : 0 < l.value) :
    (laYbExactInverse l).value - (laYbPrintedRoundedInverse l).value =
      -(19 / 47000 : ℝ) * Real.log ((50 / 49 : ℝ) * l.value) +
        (21277 / 1000 : ℝ) * Real.log (125000 / 124999) := by
  have hlog :
      Real.log ((50 / 49 : ℝ) * l.value) -
          Real.log ((2551 / 2500 : ℝ) * l.value) =
        Real.log (125000 / 124999) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp [ne_of_gt ratioPositive]
    ring
  rw [laYbExactInverse_value]
  simp only [laYbPrintedRoundedInverse]
  linear_combination (21277 / 1000 : ℝ) * hlog

/-- Exact-minus-rounded composition discrepancy for Eq. (2), in km. -/
theorem laYb_forward_exact_minus_rounded (d : DepthKm) :
    d.value - (laYbPrintedRoundedInverse (laYbForward d)).value =
      -(19 / 1000000 : ℝ) * d.value +
        (21277 / 1000 : ℝ) * Real.log (125000 / 124999) := by
  rw [laYbPrintedRoundedInverse_laYbForward]
  have hratio : (125000 / 124999 : ℝ) = (124999 / 125000 : ℝ)⁻¹ := by
    norm_num
  rw [hratio, Real.log_inv]
  ring

/-- At zero formal depth the Eq. (2) rounded-composition residual is strictly
positive.  This is a positive-ratio algebraic nonvacuity witness, not a claim
that zero is a geologically valid Moho depth. -/
theorem laYb_forward_rounded_discrepancy_at_zero_pos :
    0 < (⟨0⟩ : DepthKm).value -
      (laYbPrintedRoundedInverse (laYbForward ⟨0⟩)).value := by
  rw [laYb_forward_exact_minus_rounded]
  have hlog : 0 < Real.log (125000 / 124999 : ℝ) := Real.log_pos (by norm_num)
  norm_num only [DepthKm.value, mul_zero, neg_zero, zero_add]
  exact mul_pos (by norm_num) hlog

/-- The Eq. (2) rounded printed composition is not the identity at zero
formal depth; the exact forward inverse remains proved separately. -/
theorem laYb_rounded_composition_not_identity_at_zero :
    laYbPrintedRoundedInverse (laYbForward ⟨0⟩) ≠ ⟨0⟩ := by
  intro h
  have hv := congrArg DepthKm.value h
  have hr := laYb_forward_rounded_discrepancy_at_zero_pos
  rw [hv] at hr
  norm_num at hr

/-- Main article Methods, physical page 6: retain MgO below 4 wt%. -/
def mainRetainsMgO (wtPercent : ℝ) : Prop := wtPercent < 4

/-- Publisher supplement pages 2 and 4: remove MgO below 1 wt% and above
6 wt%, hence retain the closed 1–6 wt% interval. -/
def supplementRetainsMgO (wtPercent : ℝ) : Prop :=
  1 ≤ wtPercent ∧ wtPercent ≤ 6

/-- Explicit source hold: the two MgO accounts are not interchangeable.
At 0.5 wt% the main rule retains and the supplement rejects; at 5 wt% the
main rule rejects and the supplement retains. -/
theorem mgo_filter_discrepancy_hold :
    mainRetainsMgO (1 / 2 : ℝ) ∧ ¬ supplementRetainsMgO (1 / 2 : ℝ) ∧
      ¬ mainRetainsMgO 5 ∧ supplementRetainsMgO 5 := by
  norm_num [mainRetainsMgO, supplementRetainsMgO]

/-- Main Methods' stated number of modern arcs. -/
def mainArcCount : ℕ := 25

/-- Named arc rows exposed in each publisher supplementary ratio table. -/
def supplementArcRowsPerRatio : ℕ := 23

/-- Explicit source hold: the main arc count and supplement row count differ. -/
theorem arc_count_discrepancy_hold :
    mainArcCount = 25 ∧ supplementArcRowsPerRatio = 23 ∧
      mainArcCount ≠ supplementArcRowsPerRatio := by
  norm_num [mainArcCount, supplementArcRowsPerRatio]

/-- Typical spatial average stated in the ancient-application prose, in km. -/
def applicationTypicalSpatialAverageKm : ℝ := 30

/-- Spatial-footprint diameter stated in ancient-data Methods, in km. -/
def ancientMethodsFootprintDiameterKm : ℝ := 50

/-- Separate regional isostatic horizontal scale stated in modern Methods. -/
def regionalIsostaticHorizontalScaleKm : ℝ := 50

/-- Explicit source hold: the ancient application and Methods footprints are
not silently unified.  The equal numerical values of the ancient footprint
and regional isostatic scale do not make them the same scientific premise. -/
theorem footprint_discrepancy_hold :
    applicationTypicalSpatialAverageKm = 30 ∧
      ancientMethodsFootprintDiameterKm = 50 ∧
      regionalIsostaticHorizontalScaleKm = 50 ∧
      applicationTypicalSpatialAverageKm ≠ ancientMethodsFootprintDiameterKm := by
  norm_num [applicationTypicalSpatialAverageKm, ancientMethodsFootprintDiameterKm,
    regionalIsostaticHorizontalScaleKm]

/-- Obligations deliberately left open by this bounded formalization. -/
inductive ReplayObligation where
  | rawAnalyses
  | thompsonTau
  | fittingProtocol
  | unroundedCoefficients
  | uncertainty
  | ancientValidation
  | independentReplay
  deriving DecidableEq, Repr

/-- All requested open scientific scopes; no constructor is discharged by the
algebraic theorems above. -/
def openReplayObligations : List ReplayObligation :=
  [.rawAnalyses, .thompsonTau, .fittingProtocol, .unroundedCoefficients,
    .uncertainty, .ancientValidation, .independentReplay]

/-- Nonvacuous coverage of all seven open obligations. -/
theorem openReplayObligations_complete :
    ReplayObligation.rawAnalyses ∈ openReplayObligations ∧
      ReplayObligation.thompsonTau ∈ openReplayObligations ∧
      ReplayObligation.fittingProtocol ∈ openReplayObligations ∧
      ReplayObligation.unroundedCoefficients ∈ openReplayObligations ∧
      ReplayObligation.uncertainty ∈ openReplayObligations ∧
      ReplayObligation.ancientValidation ∈ openReplayObligations ∧
      ReplayObligation.independentReplay ∈ openReplayObligations := by
  decide

/-- There are exactly seven explicitly retained replay obligations. -/
theorem openReplayObligations_length : openReplayObligations.length = 7 := rfl

end

end GeoLean.Geochemistry.ProfetaCrustalThickness
