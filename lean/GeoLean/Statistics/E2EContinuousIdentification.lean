import GeoLean.Statistics.E2EAffineLikelihood
import GeoLean.Wire.Fields
import Mathlib.Data.Nat.Factorial.Basic

/-! Read the continuous fitted likelihood published alongside the shared-age
identification. The affine integral and fossil count bounds remain separate
from the integer acquisition-age law. -/
namespace GeoLean.Statistics.E2EContinuousIdentification

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Statistics.E2EAffineLikelihood (Mode)

structure Projection where
  modes : List Mode
  fittedCounts : List (String × (ℚ × ℚ))
  normalizer : ℚ × ℚ
  historyProbabilities : List (String × (ℚ × ℚ))
  componentProbabilities : List ((String × String) × (ℚ × ℚ))
  referenceRemainders : ℚ × ℚ
  deriving DecidableEq

private def interval? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower", "upper"] value
  let lower ← rational? bits (← field? fields "lower")
  let upper ← rational? bits (← field? fields "upper")
  guard (lower ≤ upper)
  return (lower,upper)

private def bands? (bits : Nat) (names : List String) (value : Value) :
    Option (List (String × (ℚ × ℚ))) := do
  let entries ← object? names value
  names.mapM fun name => do
    return (name, ← interval? bits (← field? entries name))

/-- Match the original protocol and candidate roster before decoding the
published fitted quantities. The fit excludes confirmation records. -/
def project (bits : Nat) (protocol : Value) (histories : List String)
    (value : Value) : Option Projection := do
  let .object original := protocol | none
  let .object identity ← field? original "identity" | none
  let .string digest ← field? identity "digest" | none
  let .object root := value | none
  literal? "scicert-e2e-shared-age-identification/9" (← field? root "format")
  literal? digest (← field? root "protocol_digest")
  let .array names ← field? root "assessed_history_ids" | none
  let names ← names.mapM fun
    | .string name => some name
    | _ => none
  guard (names = histories)
  let fields ← object? ["format", "scope", "prior_density", "quadrature_error", "age_modes",
    "fitted_count_likelihoods", "normalizer", "history_probabilities", "component_probabilities",
    "confirmation_used_in_fit", "reference_remainders"] (← field? root "continuous_fitted_history")
  literal? "scicert-e2e-continuous-identification-fit/1" (← field? fields "format")
  literal? "affine-continuous-age-density-with-original-fitted-counts/v1" (← field? fields "scope")
  let .bool false ← field? fields "confirmation_used_in_fit" | none
  let prior ← rational? bits (← field? fields "prior_density")
  let quadratureError ← rational? bits (← field? fields "quadrature_error")
  guard (prior = 1 ∧ quadratureError = 0)
  let modeNames := ["early", "late"]
  let intervals ← bands? bits modeNames (← field? fields "age_modes")
  let modes : List Mode := intervals.map fun (name,lo,hi) => ⟨name,lo,hi⟩
  let counts ← bands? bits histories (← field? fields "fitted_count_likelihoods")
  let normalizer ← interval? bits (← field? fields "normalizer")
  let probabilities ← bands? bits histories (← field? fields "history_probabilities")
  let keys := histories.flatMap fun history => modeNames.map fun mode => (history,mode)
  let textKey := fun (key : String × String) => key.1 ++ "-" ++ key.2
  let entries ← object? (keys.map textKey) (← field? fields "component_probabilities")
  let components ← keys.mapM fun key => do
    return (key, ← interval? bits (← field? entries (textKey key)))
  let errors ← object? ["state_series", "first_readout"] (← field? fields "reference_remainders")
  let state ← rational? bits (← field? errors "state_series")
  let readout ← rational? bits (← field? errors "first_readout")
  guard (0 ≤ state ∧ 0 ≤ readout)
  return ⟨modes,counts,normalizer,probabilities,components,(state,readout)⟩

private def rowNorm (bits : Nat) (value : Value) : Option ℚ := do
  let fields ← object? ["self_rate", "other_rate", "offset"] value
  let a ← rational? bits (← field? fields "self_rate")
  let b ← rational? bits (← field? fields "other_rate")
  let c ← rational? bits (← field? fields "offset")
  return abs a + abs b + abs c

/-- Replay the geometric Taylor remainder formula at the final time and
project it through the original first affine readout. -/
def referenceRemainders (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let .object fields := value | none
  let start ← rational? bits (← field? fields "initial_time")
  let finish ← rational? bits (← field? fields "final_time")
  let degree ← natural? 256 (← field? fields "reference_series_degree")
  let model ← object? ["slow", "fast"] (← field? fields "model")
  let slow ← rowNorm bits (← field? model "slow")
  let fast ← rowNorm bits (← field? model "fast")
  let initial ← object? ["slow", "fast"] (← field? fields "initial_state")
  let x ← rational? bits (← field? initial "slow")
  let y ← rational? bits (← field? initial "fast")
  let observation ← object? ["linear", "offset"] (← field? fields "observation")
  let [[a,b], [_,_]] ← array? (array? (rational? bits)) (← field? observation "linear") | none
  let z := (finish-start) * max slow fast
  let ratio := z / ((degree + 2 : ℕ) : ℚ)
  guard (start < finish ∧ ratio < 1)
  let tail := max (max (abs x) (abs y)) 1 * z ^ (degree + 1) /
    ((degree + 1).factorial : ℚ) / (1-ratio)
  return (tail,(abs a + abs b)*tail)


def agrees (bits : Nat) (protocol : Value) (histories : List String)
    (expected : Projection) (value : Value) : Option Bool :=
  (project bits protocol histories value).map fun actual => decide (actual = expected)

private def replace (fields : List (String × Value)) (key : String) (replacement : Value) :
    List (String × Value) :=
  fields.map fun (name,old) => (name, if name == key then replacement else old)

/-- Change exactly one field of the fit while keeping the identification and its
registered history roster fixed. -/
def replaceFitField (value : Value) (key : String) (replacement : Value) : Option Value := do
  let .object root := value | none
  let .object fit ← field? root "continuous_fitted_history" | none
  let _ ← field? fit key
  return .object (replace root "continuous_fitted_history" (.object (replace fit key replacement)))

end GeoLean.Statistics.E2EContinuousIdentification
