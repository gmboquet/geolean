import Mathlib

/-!
# Finite-dimensional Elman recurrence and ordered forecasts

This module is deliberately independent of any particular data set.  Inputs,
weights, normalization divisors, output scale and output offset are explicit
arguments.  The trajectory at index `t` consumes input `t`; its output is
paired with forecast time `t + 1`.  No training, calibration, data-gap or
statistical-replay convention is inferred.
-/

namespace GeoLean.Numerics.ElmanForecast

open scoped BigOperators

noncomputable section

/-- A finite-dimensional real vector. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- Componentwise division by explicitly supplied normalization divisors. -/
def normalize {n : ℕ} (divisors values : Vec n) : Vec n :=
  fun i => values i / divisors i

/-- Scalar affine output map. -/
def affine (scale offset value : ℝ) : ℝ := scale * value + offset

/-- The pre-activation of one Elman hidden unit, without a bias term. -/
def preActivation {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (input : Vec inputDim) (context : Vec hiddenDim) (i : Fin hiddenDim) : ℝ :=
  (∑ j, inputWeight i j * input j) + ∑ k, contextWeight i k * context k

/-- One componentwise-`tanh` Elman update. -/
def step {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (input : Vec inputDim) (context : Vec hiddenDim) : Vec hiddenDim :=
  fun i => Real.tanh (preActivation inputWeight contextWeight input context i)

/-- The zero initial context state. -/
def initialState (hiddenDim : ℕ) : Vec hiddenDim := fun _ => 0

/-- Ordered hidden-state trajectory from an explicitly supplied context.
At zero the supplied context is used; at a successor the previous hidden
state is the one-step Elman context. -/
def stateFrom {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (context : Vec hiddenDim) (inputs : ℕ → Vec inputDim) : ℕ → Vec hiddenDim
  | 0 => step inputWeight contextWeight (inputs 0) context
  | t + 1 => step inputWeight contextWeight (inputs (t + 1)) (stateFrom inputWeight contextWeight context inputs t)

/-- Ordered hidden-state trajectory from zero initial context. -/
def state {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (inputs : ℕ → Vec inputDim) : ℕ → Vec hiddenDim :=
  stateFrom inputWeight contextWeight (initialState hiddenDim) inputs

/-- Linear hidden-to-output map, with no output bias. -/
def normalizedOutput {hiddenDim : ℕ} (outputWeight : Fin hiddenDim → ℝ)
    (hidden : Vec hiddenDim) : ℝ :=
  ∑ i, outputWeight i * hidden i

/-- Affine output composed with one hidden state. -/
def forecastFromHidden {hiddenDim : ℕ} (scale offset : ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (hidden : Vec hiddenDim) : ℝ :=
  affine scale offset (normalizedOutput outputWeight hidden)

/-- One output in an ordered trajectory from an explicit initial context. -/
def forecastFrom {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (scale offset : ℝ)
    (context : Vec hiddenDim) (inputs : ℕ → Vec inputDim) (t : ℕ) : ℝ :=
  forecastFromHidden scale offset outputWeight
    (stateFrom inputWeight contextWeight context inputs t)

/-- One output in the zero-initialized ordered trajectory. -/
def forecast {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (scale offset : ℝ)
    (inputs : ℕ → Vec inputDim) (t : ℕ) : ℝ :=
  forecastFrom inputWeight contextWeight outputWeight scale offset
    (initialState hiddenDim) inputs t

/-- Pair an output computed from input `t` with forecast time `t + 1`. -/
def timedForecast {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (scale offset : ℝ)
    (inputs : ℕ → Vec inputDim) (t : ℕ) : ℕ × ℝ :=
  (t + 1, forecast inputWeight contextWeight outputWeight scale offset inputs t)

@[simp] theorem normalize_apply {n : ℕ} (divisors values : Vec n) (i : Fin n) :
    normalize divisors values i = values i / divisors i := rfl

@[simp] theorem initialState_apply (hiddenDim : ℕ) (i : Fin hiddenDim) :
    initialState hiddenDim i = 0 := rfl

@[simp] theorem stateFrom_zero {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (context : Vec hiddenDim) (inputs : ℕ → Vec inputDim) :
    stateFrom inputWeight contextWeight context inputs 0 =
      step inputWeight contextWeight (inputs 0) context := rfl

@[simp] theorem stateFrom_succ {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (context : Vec hiddenDim) (inputs : ℕ → Vec inputDim) (t : ℕ) :
    stateFrom inputWeight contextWeight context inputs (t + 1) =
      step inputWeight contextWeight (inputs (t + 1))
        (stateFrom inputWeight contextWeight context inputs t) := rfl

@[simp] theorem state_zero {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (inputs : ℕ → Vec inputDim) :
    state inputWeight contextWeight inputs 0 =
      step inputWeight contextWeight (inputs 0) (initialState hiddenDim) := rfl

@[simp] theorem state_succ {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (inputs : ℕ → Vec inputDim) (t : ℕ) :
    state inputWeight contextWeight inputs (t + 1) =
      step inputWeight contextWeight (inputs (t + 1))
        (state inputWeight contextWeight inputs t) := rfl

theorem step_eq_tanh_sum {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (input : Vec inputDim) (context : Vec hiddenDim) (i : Fin hiddenDim) :
    step inputWeight contextWeight input context i =
      Real.tanh ((∑ j, inputWeight i j * input j) +
        ∑ k, contextWeight i k * context k) := rfl

theorem forecastFromHidden_eq {hiddenDim : ℕ} (scale offset : ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (hidden : Vec hiddenDim) :
    forecastFromHidden scale offset outputWeight hidden =
      scale * (∑ i, outputWeight i * hidden i) + offset := rfl

@[simp] theorem timedForecast_fst {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (scale offset : ℝ)
    (inputs : ℕ → Vec inputDim) (t : ℕ) :
    (timedForecast inputWeight contextWeight outputWeight scale offset inputs t).1 = t + 1 := rfl

@[simp] theorem timedForecast_snd {inputDim hiddenDim : ℕ}
    (inputWeight : Fin hiddenDim → Fin inputDim → ℝ)
    (contextWeight : Fin hiddenDim → Fin hiddenDim → ℝ)
    (outputWeight : Fin hiddenDim → ℝ) (scale offset : ℝ)
    (inputs : ℕ → Vec inputDim) (t : ℕ) :
    (timedForecast inputWeight contextWeight outputWeight scale offset inputs t).2 =
      scale * (∑ i, outputWeight i * state inputWeight contextWeight inputs t i) + offset := rfl

/-- Nonvacuity: zero weights give the zero hidden state for arbitrary data. -/
theorem step_zero_weights {inputDim hiddenDim : ℕ}
    (input : Vec inputDim) (context : Vec hiddenDim) :
    step (fun _ _ => 0) (fun _ _ => 0) input context = initialState hiddenDim := by
  funext i
  simp [step, preActivation, initialState]

/-- Nonvacuity: zero weights and zero offset give zero forecasts for arbitrary data. -/
theorem forecast_zero_weights {inputDim hiddenDim : ℕ}
    (scale : ℝ) (inputs : ℕ → Vec inputDim) (t : ℕ) :
    forecast (hiddenDim := hiddenDim) (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0)
      scale 0 inputs t = 0 := by
  simp [forecast, forecastFrom, forecastFromHidden, affine, normalizedOutput]

end

end GeoLean.Numerics.ElmanForecast
