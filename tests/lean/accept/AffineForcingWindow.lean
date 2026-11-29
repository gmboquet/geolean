import GeoLean.Dynamics.AffineForcingWindow

open GeoLean.Wire (Limits)
open GeoLean.Dynamics.AffineForcingWindow
open GeoLean.Nonlinear (affineMultirateTrajectoryError affineMultirateTwoStepTrajectoryError)

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

private def limits : Limits := ⟨20000, 64, 20000, 1024⟩
private def one := include_str "../../fixtures/w48_scientific_chain/physics.json"
private def two := include_str "../../fixtures/w48_scientific_chain/physics-two-stage.json"

private def oneOriginal := checkOriginal? one.toUTF8.data.toList limits
private def twoOriginal := checkOriginal? two.toUTF8.data.toList limits

private def oneRadius := 16 * affineMultirateTrajectoryError
private def twoRadius := 16 * affineMultirateTwoStepTrajectoryError

#guard (oneOriginal.map (fun checked => (checkedStages checked).length)) == some 1
#guard (twoOriginal.map (fun checked => (checkedStages checked).length)) == some 2

-- Inverse and held-out point selectors use the indexed original knot.
#guard (oneOriginal.bind (fun checked => point? checked 0 2 16 0)) ==
  some ⟨1/2, 3, affineMultirateTrajectoryError, oneRadius, ⟨3-oneRadius, 3+oneRadius⟩⟩
#guard (oneOriginal.bind (fun checked => point? checked 0 1 16 0)) ==
  some ⟨1/4, 2, affineMultirateTrajectoryError, oneRadius, ⟨2-oneRadius, 2+oneRadius⟩⟩
#guard (twoOriginal.bind (fun checked => point? checked 1 1 16 0)) ==
  some ⟨3/4, 189/64, affineMultirateTwoStepTrajectoryError, twoRadius, ⟨189/64-twoRadius, 189/64+twoRadius⟩⟩
#guard !(oneOriginal.bind (fun checked => point? checked 1 0 16 0)).isSome
#guard !(twoOriginal.bind (fun checked => point? checked 1 2 16 0)).isSome

-- Interpolated endpoints are distinct from the nominal held-out knot.
private def clipped := oneOriginal.bind (fun checked => window? checked (1/8) (3/8) 2 16 0)
#guard (clipped.map Window.nominalForcing) == some ⟨1, 5/2⟩
#guard (clipped.map Window.forcingTimeVariationUpper) == some 1
#guard (clipped.map Window.numericalForcingErrorUpper) == some oneRadius
#guard (clipped.map Window.forcingErrorUpper) == some (1 + oneRadius)

-- The two clips share their knot, with their own cumulative stage errors.
private def across := twoOriginal.bind (fun checked => window? checked (3/8) (5/8) 3 16 0)
private def firstClip : StageEnclosure :=
  ⟨0, ⟨3/8, 1/2⟩, ⟨5/2, 3⟩, affineMultirateTrajectoryError, oneRadius, ⟨5/2-oneRadius, 3+oneRadius⟩⟩
private def secondClip : StageEnclosure :=
  ⟨1, ⟨1/2, 5/8⟩, ⟨381/128, 3⟩, affineMultirateTwoStepTrajectoryError, twoRadius, ⟨381/128-twoRadius, 3+twoRadius⟩⟩
#guard (across.map Window.stageEnclosures) == some [firstClip, secondClip]
#guard (across.map Window.nominalForcing) == some ⟨5/2, 3⟩
#guard (across.map Window.forcingEnclosure) == some (firstClip.forcingEnclosure.hull secondClip.forcingEnclosure)
#guard (across.map Window.forcingTimeVariationUpper) == some (1/2)
#guard (across.map Window.numericalForcingErrorUpper) == some twoRadius

private def selectedStages (lower upper : ℚ) :=
  (twoOriginal.bind (fun checked => window? checked lower upper 3 16 0)).map fun window =>
    window.stageEnclosures.map StageEnclosure.stageIndex

-- A degenerate macro-boundary window uses the stage ending at that knot.
#guard selectedStages (1/2) (1/2) == some [0]
#guard selectedStages (3/8) (1/2) == some [0]
#guard selectedStages (1/2) (5/8) == some [1]
#guard selectedStages 0 0 == some [0]
#guard selectedStages (3/4) (3/4) == some [1]
#guard selectedStages (3/4) (1/2) == none
#guard selectedStages (-1/8) (1/4) == none
#guard selectedStages (1/2) 1 == none

-- A clipped nonmonotone piece retains its interior turning knot even when
-- the forcing scale reverses endpoint order.
private def nonmonotone := windowFromStages? [⟨⟨0, 2⟩, [0, 3, 1], 2⟩] (1/2) (3/2) (-3) (-2) 1
#guard (nonmonotone.map Window.nominalForcing) == some ⟨-5, -2⟩
#guard (nonmonotone.map Window.forcingEnclosure) == some ⟨-9, 2⟩
#guard (nonmonotone.map Window.forcingTimeVariationUpper) == some 2
#guard (nonmonotone.map Window.numericalForcingErrorUpper) == some 4
#guard (nonmonotone.map Window.forcingErrorUpper) == some 6

-- Rebound bytes cannot substitute a different terminal microstate.
private def altered := two.replace "189/1024" "187/1024"
#guard !(checkOriginal? altered.toUTF8.data.toList limits).isSome
