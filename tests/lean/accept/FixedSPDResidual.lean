import GeoLean.General.LinearSystem

open GeoLean.General.LinearSystem
open scoped BigOperators

private def operator (values : List ℚ) : CSR :=
  ⟨2, [0, 2, 4], [0, 1, 0, 1], values⟩

private def approximation (matrix : CSR) : Approximation :=
  ⟨matrix, [1, 1], [1/2, 3/8], none⟩

private def sourceMatrix := operator [3, -1, -1, 3]
private def asymmetricMatrix := operator [3, -1, -2, 4]
private def nonDominantMatrix := operator [1, -1, -1, 1]
private def packet (matrix : CSR) (residualUpper : ℚ) : Packet :=
  ⟨approximation matrix, .dominance 2, residualUpper⟩

private theorem residualSquared :
    (∑ i, residual (approximation sourceMatrix) i ^ 2) = 5/32 := by
  decide +kernel

private theorem checkedResidual : Valid (packet sourceMatrix (1/2)) 0 (1/4) := by
  decide +kernel

example : (Claim.mk (approximation sourceMatrix) (1/4)).denotation :=
  claim_sound (packet sourceMatrix (1/2)) 0 (1/4) checkedResidual

example : ¬ Valid (packet asymmetricMatrix (1/2)) 0 (1/4) := by
  intro accepted
  have symmetric := accepted.2.2.2.2.2.1
  have unequal : (approximation asymmetricMatrix).A (0 : Fin 2) (1 : Fin 2) ≠
      (approximation asymmetricMatrix).A (1 : Fin 2) (0 : Fin 2) := by decide +kernel
  exact unequal (symmetric (0 : Fin 2) (1 : Fin 2))

example : ¬ Valid (packet nonDominantMatrix (1/2)) 0 (1/4) := by
  intro accepted
  have dominance := accepted.2.2.2.2.2.2.1
  have insufficient : ¬ (2 : ℚ) +
      (∑ j, |offQ (approximation nonDominantMatrix).A (0 : Fin 2) j|) ≤
      (approximation nonDominantMatrix).A (0 : Fin 2) (0 : Fin 2) := by decide +kernel
  exact insufficient (dominance (0 : Fin 2))

example : ¬ Valid (packet sourceMatrix (3/8)) 0 (3/16) := by
  intro accepted
  have upper := accepted.2.2.2.1
  change (∑ i, residual (approximation sourceMatrix) i ^ 2) ≤ (3/8 : ℚ)^2 at upper
  rw [residualSquared] at upper
  have understated : ¬ (5/32 : ℚ) ≤ (3/8 : ℚ)^2 := by decide +kernel
  exact understated upper
