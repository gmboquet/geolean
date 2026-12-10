import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Finite main-phase geomagnetic-storm balances

Zhao, Le, and Lu (2022), *Can We Estimate the Intensities of Great Geomagnetic
Storms (ΔSYM-H ≤ −200 nT) with the Burton Equation or the O’Brien and McPherron
Equation?*, DOI `10.3847/1538-4357/ac50a8`, physical pages 2–3, Eqs. (1)–(7).

`H` denotes the estimated pressure-corrected SYM-H index. `Q` and `D` are its
prescribed injection and decay tendencies, in nT per unit of the same time used
by `t`. `observed` and `dynamicPressure` use nT and nPa respectively. In the
pressure correction, `b` has nT/(nPa)^(1/2) units and `c` has nT units. The
printed values `b = 7.26` and `c = 11` therefore require these unit conventions.

The finite-change theorem assumes the printed empirical tendency Eq. (1), an
explicit derivative throughout the ordered main phase, and interval
integrability of `Q` and `D`. It proves only the integral bookkeeping in
Eqs. (2)–(3). The observation theorem assumes nonnegative endpoint dynamic
pressures and proves only the algebra in Eqs. (4)–(7), including cancellation
of the additive constant and the order of the square-root pressure terms.

No Burton, O'Brien–McPherron, or WCL injection/decay closure is derived. No
exact storm interval, event time series, calibration, quadrature rule, numerical
replay, reported error statistic, or predictive claim is asserted here.
-/

namespace GeoLean.Dynamics.GeomagneticStormBalance

open MeasureTheory Set
open scoped Interval

/- Nonnegative pressures are source-domain premises even though Lean's real
square root is total and the algebraic cancellation does not consume them. -/
set_option linter.unusedVariables false

/-- Signed end-minus-start change over a main phase, used in Eqs. (2) and (5). -/
def mainPhaseChange (index : ℝ → ℝ) (ts te : ℝ) : ℝ :=
  index te - index ts

/-- The source's compact main-phase integral notation `I(f)` in Eq. (3). -/
noncomputable def mainPhaseIntegral (ts te : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in ts..te, f t

/-- Eq. (4), the empirical pressure correction of an observed SYM-H value. -/
noncomputable def pressureCorrected
    (b c observed dynamicPressure : ℝ) : ℝ :=
  observed - b * Real.sqrt dynamicPressure + c

/-- Eq. (6), with the source's numerical coefficients `b = 7.26` and `c = 11`. -/
noncomputable def omPressureCorrected (observed dynamicPressure : ℝ) : ℝ :=
  pressureCorrected 7.26 11 observed dynamicPressure

/-- Eq. (1) and the fundamental theorem of calculus give the first equality in
Eq. (2). The derivative premise is required throughout the finite main phase;
separate integrability of `Q` and `D` also supports the Eq. (3) decomposition. -/
theorem eq1_to_eq2
    (H Q D : ℝ → ℝ) (ts te : ℝ)
    (mainPhaseOrder : ts ≤ te)
    (derivativeBalance : ∀ t ∈ Icc ts te, HasDerivAt H (Q t - D t) t)
    (injectionIntegrable : IntervalIntegrable Q volume ts te)
    (decayIntegrable : IntervalIntegrable D volume ts te) :
    mainPhaseChange H ts te = ∫ t in ts..te, (Q t - D t) := by
  have integrated : (∫ t in ts..te, (Q t - D t)) = H te - H ts :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (by simpa only [uIcc_of_le mainPhaseOrder] using derivativeBalance)
      (injectionIntegrable.sub decayIntegrable)
  exact integrated.symm

/-- Additivity of the interval integral gives the second equality in Eq. (2),
which is exactly the compact Eq. (3) after unfolding `mainPhaseIntegral`. -/
theorem eq2_to_eq3
    (Q D : ℝ → ℝ) (ts te : ℝ)
    (injectionIntegrable : IntervalIntegrable Q volume ts te)
    (decayIntegrable : IntervalIntegrable D volume ts te) :
    (∫ t in ts..te, (Q t - D t)) =
      mainPhaseIntegral ts te Q - mainPhaseIntegral ts te D := by
  exact intervalIntegral.integral_sub injectionIntegrable decayIntegrable

/-- Eqs. (1)–(3): the estimated pressure-corrected SYM-H change is both the
main-phase integral of `Q - D` and the difference `I(Q) - I(D)`. This is a
conditional finite-time balance, not a derivation of either empirical term. -/
theorem eq1_eq2_eq3_main_phase_balance
    (H Q D : ℝ → ℝ) (ts te : ℝ)
    (mainPhaseOrder : ts ≤ te)
    (derivativeBalance : ∀ t ∈ Icc ts te, HasDerivAt H (Q t - D t) t)
    (injectionIntegrable : IntervalIntegrable Q volume ts te)
    (decayIntegrable : IntervalIntegrable D volume ts te) :
    mainPhaseChange H ts te = (∫ t in ts..te, (Q t - D t)) ∧
      mainPhaseChange H ts te =
        mainPhaseIntegral ts te Q - mainPhaseIntegral ts te D := by
  have eq2 := eq1_to_eq2 H Q D ts te mainPhaseOrder derivativeBalance
    injectionIntegrable decayIntegrable
  refine ⟨eq2, ?_⟩
  rw [eq2]
  exact eq2_to_eq3 Q D ts te injectionIntegrable decayIntegrable

/-- Generic algebra behind Eqs. (4)–(7). The additive correction `c` cancels,
while the pressure contribution is `b` times start root minus end root. -/
theorem pressure_corrected_change_generic
    (observed dynamicPressure : ℝ → ℝ) (b c ts te : ℝ)
    (startPressureNonnegative : 0 ≤ dynamicPressure ts)
    (endPressureNonnegative : 0 ≤ dynamicPressure te) :
    mainPhaseChange
        (fun t => pressureCorrected b c (observed t) (dynamicPressure t)) ts te =
      observed te - observed ts +
        b * (Real.sqrt (dynamicPressure ts) - Real.sqrt (dynamicPressure te)) := by
  unfold mainPhaseChange pressureCorrected
  ring

/-- Eqs. (4)–(7) with the printed coefficients: subtracting the two endpoint
corrections from Eq. (6) yields Eq. (7), and the additive constant `11` cancels.
The two nonnegative-pressure premises are the real-square-root domain conditions. -/
theorem eq4_eq5_eq6_to_eq7
    (observed dynamicPressure : ℝ → ℝ) (ts te : ℝ)
    (startPressureNonnegative : 0 ≤ dynamicPressure ts)
    (endPressureNonnegative : 0 ≤ dynamicPressure te) :
    mainPhaseChange
        (fun t => omPressureCorrected (observed t) (dynamicPressure t)) ts te =
      observed te - observed ts +
        7.26 * (Real.sqrt (dynamicPressure ts) - Real.sqrt (dynamicPressure te)) := by
  exact pressure_corrected_change_generic observed dynamicPressure 7.26 11 ts te
    startPressureNonnegative endPressureNonnegative

#print axioms eq1_to_eq2
#print axioms eq2_to_eq3
#print axioms eq1_eq2_eq3_main_phase_balance
#print axioms pressure_corrected_change_generic
#print axioms eq4_eq5_eq6_to_eq7

end GeoLean.Dynamics.GeomagneticStormBalance
