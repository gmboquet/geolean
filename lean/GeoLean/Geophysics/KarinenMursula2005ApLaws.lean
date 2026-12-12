import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Karinen–Mursula (2005): printed rounded Ap laws

Source: OA-GEO-W2153985013, physical PDF page 8 (printed page 482), Figure 6
and Section 5.3.  The two laws apply to annual means in their respective
periods.  The horizontal input is annually averaged **absolute reconstructed
Dst** in nT; Ap is in nT.  The real multipliers are dimensionless slopes and
the additive constants are nT intercepts.  No refit or uncertainty claim is
made from the rounded printed coefficients.
-/

namespace GeoLean.Geophysics.KarinenMursula2005ApLaws

open scoped BigOperators

noncomputable section

/-- A magnetic-field/index magnitude in nanotesla.  Keeping this as a
structure prevents a dimensionless slope from being confused with an nT
intercept at the type level. -/
structure NanoTesla where
  value : ℝ

/-- Absolute Dst in nT, before any annual averaging. -/
def absoluteDst (dst : NanoTesla) : NanoTesla := ⟨|dst.value|⟩

/-- Arithmetic annual mean of signed Dst, used only to distinguish it from the
paper's absolute-before-averaging convention. -/
def annualMeanDst {ι : Type*} (J : Finset ι) (dst : ι → NanoTesla) : NanoTesla :=
  ⟨(∑ j ∈ J, (dst j).value) / (J.card : ℝ)⟩

/-- Annual mean absolute reconstructed Dst: absolute values are summed before
division by the number of annual samples. -/
def annualMeanAbsoluteDst {ι : Type*} (J : Finset ι) (dst : ι → NanoTesla) : NanoTesla :=
  ⟨(∑ j ∈ J, |(dst j).value|) / (J.card : ℝ)⟩

/-- Figure 6 left panel, 1932–1956: printed `Ap = 0.62*Dst + 2.32`,
interpreted using annual mean absolute reconstructed Dst in nT. -/
def printedAp1932_1956 (annualAbsDst : NanoTesla) : NanoTesla :=
  ⟨(62 / 100 : ℝ) * annualAbsDst.value + (232 / 100 : ℝ)⟩

/-- Figure 6 right panel, 1957–2002: printed `Ap = 0.59*Dst + 2.86`,
with the same annual absolute-Dst and nT convention. -/
def printedAp1957_2002 (annualAbsDst : NanoTesla) : NanoTesla :=
  ⟨(59 / 100 : ℝ) * annualAbsDst.value + (286 / 100 : ℝ)⟩

/-- Exact rational substitution form of the early rounded printed law. -/
theorem printedAp1932_1956_value (x : NanoTesla) :
    (printedAp1932_1956 x).value = (62 / 100 : ℝ) * x.value + (232 / 100 : ℝ) :=
  rfl

/-- Exact rational substitution form of the later rounded printed law. -/
theorem printedAp1957_2002_value (x : NanoTesla) :
    (printedAp1957_2002 x).value = (59 / 100 : ℝ) * x.value + (286 / 100 : ℝ) :=
  rfl

/-- At zero annual absolute Dst, the early law has exactly its printed 2.32 nT
intercept. -/
theorem printedAp1932_1956_intercept :
    (printedAp1932_1956 ⟨0⟩).value = (232 / 100 : ℝ) := by
  norm_num [printedAp1932_1956]

/-- At zero annual absolute Dst, the later law has exactly its printed 2.86 nT
intercept. -/
theorem printedAp1957_2002_intercept :
    (printedAp1957_2002 ⟨0⟩).value = (286 / 100 : ℝ) := by
  norm_num [printedAp1957_2002]

/-- The early printed law gives positive Ap for every absolute-Dst input. -/
theorem printedAp1932_1956_abs_pos (dst : NanoTesla) :
    0 < (printedAp1932_1956 (absoluteDst dst)).value := by
  simp only [printedAp1932_1956, absoluteDst]
  have h := abs_nonneg dst.value
  norm_num
  linarith

/-- The later printed law gives positive Ap for every absolute-Dst input. -/
theorem printedAp1957_2002_abs_pos (dst : NanoTesla) :
    0 < (printedAp1957_2002 (absoluteDst dst)).value := by
  simp only [printedAp1957_2002, absoluteDst]
  have h := abs_nonneg dst.value
  norm_num
  linarith

/-- Annual mean absolute Dst is nonnegative, including by convention for an
empty finite index set; interpreting it as an available-data annual average
still requires the caller to supply a nonempty set. -/
theorem annualMeanAbsoluteDst_nonneg {ι : Type*} (J : Finset ι) (dst : ι → NanoTesla) :
    0 ≤ (annualMeanAbsoluteDst J dst).value := by
  simp only [annualMeanAbsoluteDst]
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  · exact Nat.cast_nonneg _

/-- Absolute value and annual averaging do not commute.  Samples `-1 nT` and
`+1 nT` have annual mean absolute Dst `1 nT`, but absolute annual mean Dst
`0 nT`.  This pins the Figure 6 input convention without inventing data. -/
theorem annual_absoluteDst_order_matters :
    let dst : Fin 2 → NanoTesla := ![⟨-1⟩, ⟨1⟩]
    (annualMeanAbsoluteDst Finset.univ dst).value = 1 ∧
      (absoluteDst (annualMeanDst Finset.univ dst)).value = 0 := by
  dsimp only
  constructor <;> norm_num [annualMeanAbsoluteDst, annualMeanDst, absoluteDst,
    Fin.sum_univ_two]

end

end GeoLean.Geophysics.KarinenMursula2005ApLaws
