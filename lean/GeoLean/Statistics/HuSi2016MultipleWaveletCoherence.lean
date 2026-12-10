import GeoLean.Statistics.MultipleWaveletCoherence

/-!
# Hu and Si (2016): multiple wavelet coherence

Source: W. Hu and B. C. Si, “Technical note: Multiple wavelet coherence for
untangling scale-specific and localized multivariate relationships in
geosciences”, *Hydrology and Earth System Sciences* 20, 3183–3191 (2016),
DOI `10.5194/hess-20-3183-2016`.

The definitions below transcribe the five numbered equations on physical page
2 of the published version of record.  The bounds are conditional on spectral
positivity and nonzero response power; they are not claims that arbitrary data
or arbitrary matrices satisfy those hypotheses.  No numerical results from the
paper are replayed here.
-/

namespace GeoLean.Statistics.HuSi2016MultipleWaveletCoherence

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

open GeoLean.Statistics.MultipleWaveletCoherence

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Printed Eq. (1): the predictor spectral matrix, including smoothed
auto-spectra on its diagonal and smoothed cross-spectra off its diagonal. -/
def predictorSpectrum (W : ι → ι → ℂ) : Matrix ι ι ℂ := fun i j => W i j

/-- Printed Eq. (2): the response/predictor cross-spectrum row. -/
def responsePredictorRow (W : ι → ℂ) : Matrix (Fin 1) ι ℂ := crossRow W

/-- Printed Eq. (3): squared multiple wavelet coherence. -/
def squaredMultipleCoherence (A : Matrix ι ι ℂ) (c : ι → ℂ) (d : ℝ) : ℂ :=
  multipleCoherence A c d

/-- Printed Eq. (4): squared one-predictor (bivariate) wavelet coherence. -/
def squaredBivariateCoherence (c : ℂ) (a d : ℝ) : ℂ := bivariateCoherence c a d

/-- Printed Eq. (5): scalar arctangent of the imaginary/real ratio of the
unsmoothed response--predictor cross-wavelet spectrum. -/
def printedPhase (z : ℂ) : ℝ := waveletPhase z

/-- Source-anchored Eq. (3) bounds, conditional on positive-definite predictor
spectra, positive response auto-power, and a positive-semidefinite joint
spectrum. -/
theorem squaredMultipleCoherence_mem_Icc
    (A : Matrix ι ι ℂ) (c : ι → ℂ) {d : ℝ} (hd : 0 < d)
    (hA : A.PosDef) (hJoint : (jointSpectrum A c d).PosSemidef) :
    0 ≤ squaredMultipleCoherence A c d ∧ squaredMultipleCoherence A c d ≤ 1 := by
  exact multipleCoherence_mem_Icc A c hd hA hJoint

/-- Source-anchored reduction of printed Eq. (3) to printed Eq. (4). -/
theorem squaredMultipleCoherence_fin_one (c : Fin 1 → ℂ) {a d : ℝ} (ha : a ≠ 0) :
    squaredMultipleCoherence (fun _ _ => (a : ℂ)) c d =
      squaredBivariateCoherence (c 0) a d := by
  exact multipleCoherence_fin_one c ha

/-- Printed Eq. (5) stays in the open principal scalar-arctangent interval. -/
theorem printedPhase_mem_Ioo (z : ℂ) :
    -(Real.pi / 2) < printedPhase z ∧ printedPhase z < Real.pi / 2 := by
  exact waveletPhase_mem_Ioo z

/-- A point in the second quadrant used to exhibit the printed phase quotient. -/
def secondQuadrantExample : ℂ := -1 + Complex.I

/-- A distinct point in the fourth quadrant with the same imaginary/real ratio. -/
def fourthQuadrantExample : ℂ := 1 - Complex.I

theorem phaseExamples_ne : secondQuadrantExample ≠ fourthQuadrantExample := by
  intro h
  have hre := congrArg Complex.re h
  norm_num [secondQuadrantExample, fourthQuadrantExample] at hre

/-- The two distinct examples have exactly the same printed imaginary/real
quotient, namely `-1`. -/
theorem phaseExamples_ratio :
    secondQuadrantExample.im / secondQuadrantExample.re = -1 ∧
      fourthQuadrantExample.im / fourthQuadrantExample.re = -1 := by
  norm_num [secondQuadrantExample, fourthQuadrantExample]

/-- Consequently, printed Eq. (5) assigns both examples `-π/4`.  This records a
limitation of scalar `arctan(Im/Re)` relative to a quadrant-aware argument; it
does not replace or repair the paper's formula. -/
theorem printedPhase_phaseExamples :
    printedPhase secondQuadrantExample = -(Real.pi / 4) ∧
      printedPhase fourthQuadrantExample = -(Real.pi / 4) := by
  norm_num [printedPhase, waveletPhase, secondQuadrantExample, fourthQuadrantExample,
    Real.arctan_neg, Real.arctan_one]

/-- The printed scalar-arctangent convention is not injective on complex
cross-wavelet spectra. -/
theorem printedPhase_not_injective : ¬Function.Injective printedPhase := by
  intro h
  apply phaseExamples_ne
  apply h
  rw [printedPhase_phaseExamples.1, printedPhase_phaseExamples.2]

end

end GeoLean.Statistics.HuSi2016MultipleWaveletCoherence
