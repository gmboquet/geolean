import GeoLean.Dynamics.AffineTerminalEnclosure

/-! Conditional arithmetic for the selected coupled forward law. The exact
constants are from the selected affine source (`1459bb96…`), execution protocol
(`e8875594…`), forcing registration (`bfbcf864…`), history (`b85f07e3…`) and
coupled model (`418f4966…`). A separate proof must establish the proposed
mixed-square interval for the original continuum functional. -/
namespace GeoLeanExamples.CoupledTransportThreshold

open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Dynamics.FEMForcingTransfer
open GeoLean.Dynamics.AffineTerminalEnclosure.Parameter

def model (slowOffset fastOffset : ℚ) : Model :=
  ⟨⟨-1, 1/2, slowOffset⟩, ⟨-2, -1/4, fastOffset⟩, (⟨-4, -4⟩, ⟨4, 4⟩)⟩

def gradual := model 1 (1/2)
def pulsed := model (3/4) (1/4)

def registration (m : Model) : Registration :=
  ⟨"sha256:1459bb96a6546de45a54bdc374c48e93da12658eb1a35205f2bddf9783a5a1f3",
    [1,2], true, 1 + (m.nominalOffset true - gradual.nominalOffset true), 1/2500, 1/10, 1/10⟩

def terminal (m : Model) (lower upper : ℚ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let duration := 3/4
  let initial : Point := ⟨0,0⟩
  let r := commonRadius m (registration m) initial 32 32 duration 0 lower upper
  bounds (terminalCenters m (registration m) initial 32 duration lower upper) r

def meets (b : (ℚ × ℚ) × (ℚ × ℚ)) : Prop :=
  b.1.2 - b.1.1 ≤ 1/10000 ∧ b.2.2 - b.2.1 ≤ 1/10000

instance (b : (ℚ × ℚ) × (ℚ × ℚ)) : Decidable (meets b) := by
  unfold meets
  infer_instance

def bilinearLower : ℚ := 332092578190351/15000000000000000
def bilinearUpper : ℚ := 6542907421809649/15000000000000000

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem gradual_meets_original_threshold : meets (terminal gradual bilinearLower bilinearUpper) := by
  decide +kernel

theorem pulsed_meets_original_threshold : meets (terminal pulsed bilinearLower bilinearUpper) := by
  decide +kernel

theorem original_coarse_interval_fails : ¬ meets (terminal gradual (-47/24) (49/24)) := by
  decide +kernel

#print axioms gradual_meets_original_threshold
#print axioms pulsed_meets_original_threshold
#print axioms original_coarse_interval_fails

end GeoLeanExamples.CoupledTransportThreshold
