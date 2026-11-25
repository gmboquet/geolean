import GeoLean.Scientific.ChronologyTargetReplay

namespace GeoLean.OriginalChronologyTargetsFixture
open GeoLean.Statistics.E2EChronologyObservations EpochFrame
open GeoLean.General.TemporalTargetSource (Target)
open GeoLean.Wire
open GeoLean.Wire.Fields (decodeBytes)

set_option maxRecDepth 100000
set_option maxHeartbeats 360000000

private def protocol := include_str "../../fixtures/e2e_observations/protocol.json"
private def chronology := include_str "../../fixtures/e2e_observations/chronology.csv"
private def context := include_str "../../fixtures/e2e_observations/context.json"
private def limits : Limits := { bytes := 32768, depth := 32, nodes := 4096 }

private def fit : DateGroup := ⟨"chronology-fit", "fit", 1000, 1100⟩
private def calibration : DateGroup := ⟨"chronology-calibration", "calibration", 900, 1000⟩
private def confirmation : DateGroup := ⟨"chronology-confirmation", "confirmation", 800, 900⟩

private def expectedRoster : Roster :=
  ⟨[⟨"fit-age", fit⟩, ⟨"calibration-age", calibration⟩, ⟨"confirmation-age", confirmation⟩],
    [fit, calibration, confirmation]⟩

theorem original_roster_exact :
    decodeBytes (fun value => reconstruct value chronology.toUTF8.data.toList)
      protocol.toUTF8.data.toList limits = some expectedRoster := by decide +kernel

private def targetProjection (date : AcceptedDate) : (String × String) × List (ℚ × ℚ) :=
  let support (target : Target) := (target.support.lower, target.support.upper)
  let coordinates := date.coordinates
  (date.identityProjection,
    [support coordinates.bp, support coordinates.ce, support coordinates.kiloyear,
      support coordinates.roundtrip])

private def expectedTargets : List ((String × String) × List (ℚ × ℚ)) :=
  [(("fit-age", "sha256:37886a78c532f4cd5dcba3b5e4e52ac047aecd014bb98a54ddedf29c1eeae846"),
      [(1000, 1100), (850, 950), (1, 11/10), (1000, 1100)]),
   (("calibration-age", "sha256:4b6aa668dbda4087ba7354069132541040b4f6579983df1eec5d1432b053e495"),
      [(900, 1000), (950, 1050), (9/10, 1), (900, 1000)]),
   (("confirmation-age", "sha256:4e738a22e58b0b001662ec706b0666afbc22fda59ab2a601de04672edb6d8bed"),
      [(800, 900), (1050, 1150), (4/5, 9/10), (800, 900)])]

private def decoded := replayOriginalCoordinates expectedRoster context.toUTF8.data.toList limits

theorem original_targets_exact : decoded.map (List.map targetProjection) = some expectedTargets :=
  by decide +kernel

attribute [local irreducible] decoded

theorem original_target_supports :
    ∃ dates, decoded = some dates ∧ dates.map AcceptedDate.original = expectedRoster.rows ∧
      ∀ date ∈ dates, date.coordinates.ce.realSupport = date.coordinates.bp.realSupport ∧
        date.coordinates.kiloyear.realSupport = date.coordinates.bp.realSupport ∧
        date.coordinates.roundtrip.realSupport = date.coordinates.bp.realSupport := by
  have projection := original_targets_exact
  cases accepted : decoded with
  | none => simp [accepted] at projection
  | some dates =>
    have replayed := accepted
    unfold decoded at replayed
    obtain ⟨_, _, _, _, _, ordered, supports⟩ :=
      GeoLean.Scientific.ChronologyTargetReplay.replayOriginalCoordinates_projection_and_support replayed
    exact ⟨dates, rfl, ordered, fun date present => (supports date present).2⟩

#print axioms original_roster_exact
#print axioms original_targets_exact
#print axioms original_target_supports

end GeoLean.OriginalChronologyTargetsFixture
