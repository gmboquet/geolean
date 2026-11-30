import GeoLean.OneStrata.R01.OriginalFusionTrace
import GeoLean.OneStrata.R01.FusionProbabilities

/-! Replay the original captured nonlinear tensor stages within the exact
registration allowances. The nonlinear checker accepts the represented values
only when rigorous real bounds establish each comparison. -/
namespace GeoLean.OneStrata.R01.OriginalFusionNonlinear

open GeoLean.Wire
open GeoLean.OneStrata.R01.OriginalFusionWords
open GeoLean.OneStrata.R01.OriginalFusionTrace
open GeoLean.OneStrata.R01.FusionProbabilities

private def allowance (fields : List (String × Value)) (key : String) : Option ℚ := do
  let .string text ← Fields.field? fields key | none
  let amount ← GeoLean.Proof.OneStrataDecimal.decimalText? text
  guard (0 ≤ amount)
  return amount

private def finite (dtype : DType) (word : Nat) : Option ℚ := do
  let decoded ← IEEE.decode dtype.format word
  return decoded.rational

private def logWord (dtype : DType) (word : Nat) : Option (Option ℚ) :=
  if word = dtype.format.signBit + dtype.format.infinityBits then some none
  else (finite dtype word).map some

private def rowPivot (row : List Cell) : Option ℚ := do
  let first :: rest := row.filterMap Cell.logit | none
  return rest.foldl max first

private def checkRows (bins : Nat) (logAllowance probabilityAllowance : ℚ) :
    Nat → List Cell → Option Unit
  | 0, cells => guard cells.isEmpty
  | positions + 1, cells => do
    let row := cells.take bins
    guard (row.length = bins)
    let pivot ← rowPivot row
    checkRow pivot logAllowance probabilityAllowance row
    checkRows bins logAllowance probabilityAllowance positions (cells.drop bins)

def replay (selected : Selection) (registration trace : Value) (materials : OriginalWords) : Option Unit := do
  let layout ← checkedLayout selected registration trace materials
  let allowances ← Fields.object? ["global_log", "fused_log_probability", "learned_probabilities"] layout.allowances
  let globalAllowance ← allowance allowances "global_log"
  let fusedAllowance ← allowance allowances "fused_log_probability"
  let probabilityAllowance ← allowance allowances "learned_probabilities"
  let count := layout.positions * layout.bins
  let floors ← words layout.globalType count materials.globalFloor.bytes
  let globalLogs ← words layout.globalType count materials.globalLog.bytes
  (floors.zip globalLogs).forM fun (floor, log) => do
    let floorValue ← finite layout.globalType floor
    let logValue ← logWord layout.globalType log
    checkGlobalLog floorValue logValue globalAllowance
  let logits ← words layout.outputType count materials.fusedLogits.bytes
  let normalized ← words layout.outputType count materials.fusedLogProbability.bytes
  let probabilities ← words layout.outputType count materials.learnedProbabilities.bytes
  let cells ← (logits.zip (normalized.zip probabilities)).mapM fun (logit, log, probability) => do
    let logitValue ← logWord layout.outputType logit
    let logValue ← logWord layout.outputType log
    let probabilityValue ← finite layout.outputType probability
    return (⟨logitValue, logValue, probabilityValue⟩ : Cell)
  checkRows layout.bins fusedAllowance probabilityAllowance layout.positions cells

/-- A nonlinear replay also establishes the represented fusion checks on its exact originals. -/
theorem replayTrace_of_replay (selected : Selection) (registration trace : Value) (materials : OriginalWords)
    (accepted : replay selected registration trace materials = some ()) :
    replayTrace selected registration trace materials = some () := by
  cases checked : checkedLayout selected registration trace materials with
  | none => simp [replay, checked] at accepted
  | some _ => simp [replayTrace, checked]

end GeoLean.OneStrata.R01.OriginalFusionNonlinear
