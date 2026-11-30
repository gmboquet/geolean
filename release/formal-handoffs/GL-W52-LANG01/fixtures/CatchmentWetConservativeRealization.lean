import GeoLean.Language.V1.CatchmentTransitOriginals

namespace CatchmentWetConservativeRealization

open GeoLean.Language.V1.CatchmentTransitOriginals
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)

def issued : Band := (1 / 2, 3 / 4)
def oldTracer : Band := (0, 1 / 50000)
def youngTracer : Band := (1 / 25000, 3 / 50000)
def heldTracer : Band := (9 / 200000, 1 / 20000)
def heldAgeFraction : Band := (2 / 3, 7 / 10)

theorem retainedWet : heldSupport issued oldTracer youngTracer (some heldTracer) (some heldAgeFraction) =
    some heldAgeFraction := by decide +kernel

theorem conservativeOutlet : ∃ older ∈ realBand oldTracer, ∃ younger ∈ realBand youngTracer,
    0 ≤ (20 : ℝ) * (1 - 2 / 3) ∧ 0 ≤ (20 : ℝ) * (2 / 3) ∧
    20 * (1 - 2 / 3) + 20 * (2 / 3) = (20 : ℝ) ∧
    (older * (20 * (1 - 2 / 3)) + younger * (20 * (2 / 3))) / 20 ∈ realBand heldTracer ∧
    (2 / 3 : ℝ) ∈ realBand heldAgeFraction := by
  have realized := heldSupport_conservativeRealization issued oldTracer youngTracer heldTracer (some heldAgeFraction)
    (2 / 3) 20 (by norm_num [oldTracer]) (by norm_num [youngTracer]) (by norm_num [heldTracer])
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [retainedWet]
      norm_num [heldAgeFraction, realBand])
  simpa only using realized

theorem meanAgeWindow (older younger share : ℝ) (oldAge : older ∈ realBand (12, 20))
    (youngAge : younger ∈ realBand (2, 4)) (retained : share ∈ realBand heldAgeFraction) :
    blend older younger share ∈ realBand (9 / 2, 12) := by
  have membership : (2 / 3 : ℝ) ≤ share ∧ share ≤ (7 / 10 : ℝ) := by
    simpa [heldAgeFraction, realBand] using retained
  have issuedShare : share ∈ realBand issued := by
    have low : (1 / 2 : ℝ) ≤ share := (by norm_num : (1 / 2 : ℝ) ≤ 2 / 3).trans membership.1
    have high : share ≤ (3 / 4 : ℝ) := membership.2.trans (by norm_num)
    simpa [issued, realBand] using And.intro low high
  have within := meanAgeSupport_encloses (12, 20) (2, 4) issued older younger share oldAge youngAge
    issuedShare ((by norm_num : (0 : ℝ) ≤ 2 / 3).trans membership.1) (membership.2.trans (by norm_num)) (by decide)
  have exactWindow : meanAgeSupport (12, 20) (2, 4) issued = (9 / 2, 12) := by decide +kernel
  rwa [exactWindow] at within

#print axioms retainedWet
#print axioms conservativeOutlet
#print axioms meanAgeWindow

end CatchmentWetConservativeRealization
