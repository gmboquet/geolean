import GeoLean.Numerics.ElmanForecast

/-!
# Pallocchia et al. (2006): bounded EDDA Elman forecast relations

Source: OA-GEO-W2169869208, DOI 10.5194/angeo-24-989-2006.  The normalized
review has SHA-256
`41e94b8e77045f8ca8bb2997e732fca5d5c24724032e6b3f2546c40a3fb7b994`.
The source anchors are physical pages 4–6 and 10–11 (printed pages 992–994
and 998–999), including Eqs. (1)–(6), Appendix A and the printed constants.

This is a literal, bounded forward-workflow transcription.  Printed weights
are source constants, not a recovered training run.  Hourly averaged input
functions, trained-weight bindings, normalization bindings and evaluation
records remain explicit premises.  No data-gap rule, warm-up duration,
training replay, published-target reproduction or physical sufficiency claim
is made.

Two source holds are intentionally visible.  Eq. (3) takes a separate
`targetForTraining` and a hypothesis choosing physical or normalized targets;
it does not silently insert or remove `Nr4`.  Eq. (4) divides by the signed
bin centre, with no absolute value.  Eq. (6) takes event variance as an
argument, leaving its sample/population convention open.
-/

namespace GeoLean.Geophysics.Pallocchia2006EDDA

open scoped BigOperators
open GeoLean.Numerics.ElmanForecast

noncomputable section

/-- Hourly EDDA observations: `Bz = <bz>`, `B² = <b>²`, and `By² = <by>²`.
The arguments are already hourly averages; the squares are not mean squares. -/
def hourlyObservation (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : Vec 3 :=
  ![hourlyBz t, (hourlyMagnitude t)^2, (hourlyBy t)^2]

/-- Normalize hourly observations by three explicitly supplied divisors. -/
def sourceInput (divisors : Vec 3) (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ)
    (t : ℕ) : Vec 3 :=
  normalize divisors (hourlyObservation hourlyBz hourlyMagnitude hourlyBy t)

/-- EDDA hidden trajectory with explicit weights, normalization and data. -/
def sourceState
    (inputWeight : Fin 4 → Fin 3 → ℝ) (contextWeight : Fin 4 → Fin 4 → ℝ)
    (divisors : Vec 3) (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) : ℕ → Vec 4 :=
  state inputWeight contextWeight (sourceInput divisors hourlyBz hourlyMagnitude hourlyBy)

/-- Normalized EDDA output from input hour `t`, assigned by the source to `t+1`. -/
def sourceNormalizedOutput
    (inputWeight : Fin 4 → Fin 3 → ℝ) (contextWeight : Fin 4 → Fin 4 → ℝ)
    (outputWeight : Fin 4 → ℝ) (divisors : Vec 3)
    (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℝ :=
  normalizedOutput outputWeight
    (sourceState inputWeight contextWeight divisors hourlyBz hourlyMagnitude hourlyBy t)

/-- Physical-unit EDDA Dst output with explicit output scale. -/
def sourceDst
    (inputWeight : Fin 4 → Fin 3 → ℝ) (contextWeight : Fin 4 → Fin 4 → ℝ)
    (outputWeight : Fin 4 → ℝ) (divisors : Vec 3) (outputScale : ℝ)
    (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℝ :=
  outputScale * sourceNormalizedOutput inputWeight contextWeight outputWeight divisors
    hourlyBz hourlyMagnitude hourlyBy t

/-- The source's ordered `(t+1, Dst)` forecast assignment. -/
def sourceTimedDst
    (inputWeight : Fin 4 → Fin 3 → ℝ) (contextWeight : Fin 4 → Fin 4 → ℝ)
    (outputWeight : Fin 4 → ℝ) (divisors : Vec 3) (outputScale : ℝ)
    (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℕ × ℝ :=
  (t + 1, sourceDst inputWeight contextWeight outputWeight divisors outputScale
    hourlyBz hourlyMagnitude hourlyBy t)

/-- Printed Appendix A normalization `Nr1`, in nT. -/
def printedNr1 : ℝ := 44.7

/-- Printed Appendix A normalization `Nr2 = (48.2)^2`, in nT². -/
def printedNr2 : ℝ := (48.2 : ℝ)^2

/-- Printed Appendix A normalization `Nr3 = (34.3)^2`, in nT². -/
def printedNr3 : ℝ := (34.3 : ℝ)^2

/-- Printed Appendix A output denormalization `Nr4`, in nT. -/
def printedNr4 : ℝ := 387.0

/-- Printed input normalization vector `(Nr1, Nr2, Nr3)`. -/
def printedDivisors : Vec 3 := ![printedNr1, printedNr2, printedNr3]

/-- Printed selected-network input weights `w^(1)`, with shape 4 by 3. -/
def printedInputWeight : Fin 4 → Fin 3 → ℝ :=
  ![![-0.00863, 0.25861, -0.03929],
    ![0.00387, -0.04102, -0.01309],
    ![-0.05323, 0.01495, -0.03294],
    ![-0.00418, -0.0392, -0.01922]]

/-- Printed selected-network context weights `w^(c)`, with shape 4 by 4. -/
def printedContextWeight : Fin 4 → Fin 4 → ℝ :=
  ![![0.29238, 0.07855, 0.05065, 0.15604],
    ![0.10092, 0.88728, 0.03804, 0.1178],
    ![0.28768, 0.01891, 0.76351, 0.07686],
    ![0.56835, 0.1599, 0.05034, 0.11086]]

/-- Printed selected-network output weights `w^(2)`. -/
def printedOutputWeight : Fin 4 → ℝ := ![-0.08588, -0.00006, -2.02734, -0.07205]

/-- Appendix A normalized input using all printed divisors. -/
def printedInput (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : Vec 3 :=
  sourceInput printedDivisors hourlyBz hourlyMagnitude hourlyBy t

/-- Appendix A hidden trajectory using all printed selected-network weights. -/
def printedState (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) : ℕ → Vec 4 :=
  sourceState printedInputWeight printedContextWeight printedDivisors
    hourlyBz hourlyMagnitude hourlyBy

/-- Eq. (2) normalized output using the printed selected-network weights. -/
def printedNormalizedOutput (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℝ :=
  sourceNormalizedOutput printedInputWeight printedContextWeight printedOutputWeight
    printedDivisors hourlyBz hourlyMagnitude hourlyBy t

/-- Appendix A physical-unit Dst output, `Nr4` times the normalized output. -/
def printedDst (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℝ :=
  sourceDst printedInputWeight printedContextWeight printedOutputWeight printedDivisors
    printedNr4 hourlyBz hourlyMagnitude hourlyBy t

/-- Appendix A forecast paired with its source-assigned hour `t+1`. -/
def printedTimedDst (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) : ℕ × ℝ :=
  (t + 1, printedDst hourlyBz hourlyMagnitude hourlyBy t)

/-- A normalized candidate for the unresolved Eq. (3) training target. -/
def normalizedTrainingTarget {n : ℕ} (observedDst : Fin n → ℝ) : Fin n → ℝ :=
  fun i => observedDst i / printedNr4

/-- Literal squared-error sum in Eq. (3), including `1/2` and no `1/Ntr`. -/
def trainingCost {n : ℕ} (targetForTraining output : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (targetForTraining i - output i)^2

/-- Unweighted finite mean squared residual used by Eqs. (4)–(6). -/
def meanSquaredResidual {n : ℕ} (target output : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ j, (target j - output j)^2

/-- Literal Eq. (4): binned percent RMSE divided by signed `binCenter`.
No absolute-value bars or reporting-sign correction are inserted. -/
def binnedPercentRMSE {n : ℕ} (target output : Fin n → ℝ) (binCenter : ℝ) : ℝ :=
  100 * Real.sqrt (meanSquaredResidual target output) / binCenter

/-- Literal Eq. (5): total test RMSE. -/
def totalRMSE {n : ℕ} (target output : Fin n → ℝ) : ℝ :=
  Real.sqrt (meanSquaredResidual target output)

/-- Literal Eq. (6): event MSE divided by an explicitly supplied event variance. -/
def eventNMSE {n : ℕ} (target output : Fin n → ℝ) (eventVariance : ℝ) : ℝ :=
  meanSquaredResidual target output / eventVariance

/-- Source-binding bridge: equality hypotheses bind arbitrary trained weights,
normalization constants and output scale to the printed selected network.
The hourly data remain explicit inputs rather than reconstructed records. -/
theorem sourceDst_eq_printed_of_bindings
    (inputWeight : Fin 4 → Fin 3 → ℝ) (contextWeight : Fin 4 → Fin 4 → ℝ)
    (outputWeight : Fin 4 → ℝ) (divisors : Vec 3) (outputScale : ℝ)
    (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ)
    (hInputWeight : inputWeight = printedInputWeight)
    (hContextWeight : contextWeight = printedContextWeight)
    (hOutputWeight : outputWeight = printedOutputWeight)
    (hDivisors : divisors = printedDivisors) (hOutputScale : outputScale = printedNr4) :
    sourceDst inputWeight contextWeight outputWeight divisors outputScale
      hourlyBz hourlyMagnitude hourlyBy t = printedDst hourlyBz hourlyMagnitude hourlyBy t := by
  subst inputWeight
  subst contextWeight
  subst outputWeight
  subst divisors
  subst outputScale
  rfl

/-- Eq. (1) at the initial hour: zero context, no bias, componentwise `tanh`. -/
theorem eq1_initial (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (i : Fin 4) :
    printedState hourlyBz hourlyMagnitude hourlyBy 0 i =
      Real.tanh ((∑ j, printedInputWeight i j * printedInput hourlyBz hourlyMagnitude hourlyBy 0 j) +
        ∑ k, printedContextWeight i k * initialState 4 k) := rfl

/-- Eq. (1) and its context copy at a successor hour: `c(t+1)=x(t)`. -/
theorem eq1_succ (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) (i : Fin 4) :
    printedState hourlyBz hourlyMagnitude hourlyBy (t + 1) i =
      Real.tanh ((∑ j, printedInputWeight i j * printedInput hourlyBz hourlyMagnitude hourlyBy (t + 1) j) +
        ∑ k, printedContextWeight i k * printedState hourlyBz hourlyMagnitude hourlyBy t k) := rfl

/-- Eq. (2): the normalized output assigned to `t+1` is linear in `x(t)`. -/
theorem eq2_normalizedOutput (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) :
    printedNormalizedOutput hourlyBz hourlyMagnitude hourlyBy t =
      ∑ i, printedOutputWeight i * printedState hourlyBz hourlyMagnitude hourlyBy t i := rfl

/-- Eq. (2) time convention: input hour `t` produces forecast hour `t+1`. -/
theorem eq2_forecast_time (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) :
    (printedTimedDst hourlyBz hourlyMagnitude hourlyBy t).1 = t + 1 := rfl

/-- Appendix A output relation: physical Dst is `Nr4` times Eq. (2). -/
theorem appendixA_dst (hourlyBz hourlyMagnitude hourlyBy : ℕ → ℝ) (t : ℕ) :
    printedDst hourlyBz hourlyMagnitude hourlyBy t =
      printedNr4 * printedNormalizedOutput hourlyBz hourlyMagnitude hourlyBy t := rfl

/-- HOLD_EQ3_TARGET_NORMALIZATION.  The cost is literal only after an explicit
training-target choice; this theorem does not assert which disjunct the source used. -/
theorem HOLD_EQ3_TARGET_NORMALIZATION {n : ℕ}
    (observedDst output targetForTraining : Fin n → ℝ)
    (targetHold : targetForTraining = observedDst ∨
      targetForTraining = normalizedTrainingTarget observedDst) :
    trainingCost targetForTraining output =
      (1 / 2 : ℝ) * ∑ i, (targetForTraining i - output i)^2 := by
  rcases targetHold with hTarget | hTarget <;> rw [hTarget] <;> rfl

/-- HOLD_EQ4_SIGNED_DENOMINATOR.  The printed signed denominator is retained. -/
theorem HOLD_EQ4_SIGNED_DENOMINATOR {n : ℕ}
    (target output : Fin n → ℝ) (binCenter : ℝ) :
    binnedPercentRMSE target output binCenter =
      100 * Real.sqrt ((1 / (n : ℝ)) * ∑ j, (target j - output j)^2) / binCenter := rfl

/-- Eq. (5), expanded as the literal finite average under the square root. -/
theorem eq5_totalRMSE {n : ℕ} (target output : Fin n → ℝ) :
    totalRMSE target output =
      Real.sqrt ((1 / (n : ℝ)) * ∑ j, (target j - output j)^2) := rfl

/-- Eq. (6), with the unresolved variance convention represented by an argument. -/
theorem eq6_eventNMSE {n : ℕ} (target output : Fin n → ℝ) (eventVariance : ℝ) :
    eventNMSE target output eventVariance =
      ((1 / (n : ℝ)) * ∑ j, (target j - output j)^2) / eventVariance := rfl

/-- All three printed input normalization divisors are strictly positive. -/
theorem printedDivisors_pos (i : Fin 3) : 0 < printedDivisors i := by
  fin_cases i <;> norm_num [printedDivisors, printedNr1, printedNr2, printedNr3]

/-- Zero hourly averages give a zero normalized input despite nonzero divisors. -/
theorem printedInput_zero (t : ℕ) :
    printedInput (fun _ => 0) (fun _ => 0) (fun _ => 0) t = fun _ => 0 := by
  funext i
  fin_cases i <;> simp [printedInput, sourceInput, hourlyObservation, GeoLean.Numerics.ElmanForecast.normalize]

/-- Eq. (3) nonvacuity: one unit residual contributes exactly `1/2`. -/
theorem trainingCost_singleton_unit :
    trainingCost (fun _ : Fin 1 => 1) (fun _ => 0) = 1 / 2 := by
  norm_num [trainingCost]

/-- Zero residual gives zero total RMSE for every finite index type. -/
theorem totalRMSE_zero_residual {n : ℕ} (target : Fin n → ℝ) :
    totalRMSE target target = 0 := by
  simp [totalRMSE, meanSquaredResidual]

/-- The signed-denominator hold is nonvacuous: a negative centre can produce
a negative literal Eq. (4) value; no absolute value repairs its sign. -/
theorem eq4_negative_binCenter_example :
    binnedPercentRMSE (fun _ : Fin 1 => 1) (fun _ => 0) (-2) = -50 := by
  norm_num [binnedPercentRMSE, meanSquaredResidual]

/-- Zero residual gives zero event NMSE without choosing a variance convention. -/
theorem eventNMSE_zero_residual {n : ℕ} (target : Fin n → ℝ) (eventVariance : ℝ) :
    eventNMSE target target eventVariance = 0 := by
  simp [eventNMSE, meanSquaredResidual]

end

end GeoLean.Geophysics.Pallocchia2006EDDA
