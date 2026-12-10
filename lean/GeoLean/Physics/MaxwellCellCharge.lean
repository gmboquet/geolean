import GeoLean.Physics.MaxwellChargeContinuity
import GeoLean.Proof.PhysicalConsequence
import Mathlib.Tactic.NormNum

/-!
# Free-charge continuity on a Maxwell cell

A raw cell history supplies independent displacement fluxes and charges at
both endpoints. The outward face divergence and four-corner circulation have
the orientations of MaxwellChargeContinuity. For a nonzero step, the
current fluxes and magnetic circulations are step averages. Duration is a
signed elapsed time. Fields, duration and endpoint charges range freely
over the exact rational representation.
-/

namespace GeoLean.Physics.MaxwellCellCharge

open GeoLean.Physics.MaxwellChargeContinuity

structure World where
  duration : ℚ
  displacementBefore : Faces
  displacementAfter : Faces
  current : Faces
  magnetic : Corners
  chargeBefore : ℚ
  chargeAfter : ℚ

structure Laws (w : World) : Prop where
  ampere : w.displacementAfter =
    ampereStep w.duration w.displacementBefore w.current w.magnetic
  gaussBefore : divergence w.displacementBefore = w.chargeBefore
  gaussAfter : divergence w.displacementAfter = w.chargeAfter

/-- The free charge lost by the cell equals the time-integrated outward
free current. The displacement fields and corner circulations have been
eliminated. -/
def ChargeBalance (w : World) : Prop :=
  w.chargeAfter - w.chargeBefore + w.duration * divergence w.current = 0

theorem charge_balance (w : World) (physical : Laws w) : ChargeBalance w :=
  charge_continuity_of_gauss w.duration w.chargeBefore w.chargeAfter w.displacementBefore
    w.current w.magnetic physical.gaussBefore (physical.ampere ▸ physical.gaussAfter)

/-- Duration one, outward net current three, and a nonzero magnetic curl.
Gauss's endpoint charges are five and two. -/
private def dischargingCell : World where
  duration := 1
  displacementBefore := ⟨5, 0, 0, 0⟩
  displacementAfter := ⟨3, 0, -1, 0⟩
  current := ⟨3, 0, 0, 0⟩
  magnetic := ⟨1, 0, 0, 0⟩
  chargeBefore := 5
  chargeAfter := 2

private theorem dischargingCell_laws : Laws dischargingCell := by
  constructor <;> norm_num [dischargingCell, ampereStep, magneticCurl, divergence]

/-- Holding each endpoint charge consistent with its own displacement still
permits an imbalance if the displacement update violates Ampère–Maxwell. -/
theorem gauss_alone_insufficient : ∃ w : World,
    divergence w.displacementBefore = w.chargeBefore ∧
    divergence w.displacementAfter = w.chargeAfter ∧ ¬ ChargeBalance w := by
  refine ⟨{ dischargingCell with
    displacementAfter := dischargingCell.displacementBefore
    chargeAfter := dischargingCell.chargeBefore }, ?_, ?_, ?_⟩
  all_goals norm_num [dischargingCell, ChargeBalance, divergence, ampereStep, magneticCurl]

/-- The magnetic curl and the current determine the displacement step,
but a freely assigned final charge need not satisfy continuity. -/
theorem ampere_alone_insufficient : ∃ w : World,
    w.displacementAfter = ampereStep w.duration w.displacementBefore w.current w.magnetic ∧
    divergence w.displacementBefore = w.chargeBefore ∧ ¬ ChargeBalance w := by
  refine ⟨{ dischargingCell with chargeAfter := 5 }, ?_, ?_, ?_⟩
  all_goals norm_num [dischargingCell, ChargeBalance, divergence, ampereStep, magneticCurl]

theorem charge_balance_basis : GeoLean.Proof.PhysicalConsequence Laws ChargeBalance := by
  obtain ⟨bad, _, _, failure⟩ := gauss_alone_insufficient
  exact ⟨charge_balance, ⟨dischargingCell, dischargingCell_laws⟩, ⟨bad, failure⟩⟩

#print axioms charge_balance
#print axioms gauss_alone_insufficient
#print axioms ampere_alone_insufficient
#print axioms charge_balance_basis

end GeoLean.Physics.MaxwellCellCharge
