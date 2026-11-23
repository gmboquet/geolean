import GeoLean.UQ.CoupledModeApproximationSource

namespace GeoLean.W45ModeFixture

open GeoLean.Scientific
open GeoLean.UQ
open GeoLean.Wire
open CoupledHistoryOriginals (World State Channel)
open CoupledHistoryFlow (Law Probe)
open CoupledChronologyOriginals (Registration)
open AffinePolygonMoments (Band)
open CalibratedPosteriorBounds (Direction)

private def datum := "sha256:092cb2e8e554809b958d616b91e72719ec5ea360042528cd2b83e9b38c39e144"
private def modelFormat := "scicert-coupled-affine-ode/1"
private def stockType := Measures.Ty.difference {}
private def supportName := "registered-section"
private def stock (initial : ℚ) : State :=
  ⟨"stock", supportName, stockType, ⟨initial, [0]⟩, ⟨0, [0]⟩, [0], 1, by decide, ⟨0, [0]⟩⟩
private def box : Fin 1 → Band := fun _ => (0, 1)

private def calibration (name : String) : ProxyCalibrationOriginals.Result where
  knots := [(-1, -1), (1, 1)]
  readingBand := (-1, 1)
  discrepancy := 0
  ageBand := (0, 1)
  inputType := stockType
  reduction := "identity"
  channel := name
  state := "stock"
  support := supportName
  timeDatum := datum
  probeAgeRange := (0, 1)
  validSegments := by decide +kernel
  orderedReading := by decide
  nonnegative := by decide

private def channel {law : Law 1 1} (name : String) (p : Probe law box 0 1 1) :
    Option (Channel law box 0 1 1) :=
  let original := calibration name
  if valid : 0 ≤ p.structural ∧ 0 ≤ p.response.radius ∧
      original.ageBand.1 ≤ (p.age.range 1 box).1 ∧ (p.age.range 1 box).2 ≤ original.ageBand.2 then
    some ⟨p, original, valid.1, valid.2.1, valid.2.2.1, valid.2.2.2⟩
  else none

private def actualWorld (initial : ℚ) : Option (World 1) := do
  let states := [stock initial]
  let law : Law 1 states.length := ⟨fun i => (states.get i).initial, fun i => (states.get i).forcing,
    fun _ _ => 0, fun _ => 1, fun _ => (by decide : (0 : ℚ) < 1), false⟩
  let atStock : Fin states.length := ⟨0, Nat.zero_lt_succ 0⟩
  let target ← law.reduceProbe? box 0 1 1 atStock ⟨1 / 2, [0]⟩ ⟨0, [0]⟩ 0
  let proxy ← law.reduceProbe? box 0 1 1 atStock ⟨0, [1]⟩ ⟨0, [0]⟩ 0
  let fossil ← law.reduceProbe? box 0 1 1 atStock ⟨1, [-1]⟩ ⟨0, [0]⟩ 0
  let left ← channel "proxy-age" proxy
  let right ← channel "fossil-age" fossil
  if good : 0 ≤ target.structural ∧ 0 ≤ target.response.radius then
    return ⟨states, law, box, [], 0, 1, datum, 1, 1, by decide,
      target, good.1, good.2, [left, right], states, modelFormat,
      fun impossible => False.elim ((by decide : modelFormat ≠ CoupledHistoryOriginals.trendFormat) impossible),
      fun impossible => False.elim ((by decide : modelFormat ≠ CoupledHistoryOriginals.bilinearFormat) impossible)⟩
  else none

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def initial? (value : Value) : Option ℚ := do
  let fields ← Fields.object? ["format", "initial_stock"] value
  Fields.literal? "geolean-constant-stock-chronology-fixture/1" (← Fields.field? fields "format")
  Fields.rational? 256 (← Fields.field? fields "initial_stock")

private def worldLookup (name pin : String) : Option (World 1) :=
  if name = "world-flat" ∧ pin = "sha256:704bab2b1d8cc3f297a2bdac9e29e1809d36fc2c9a7b581f68bbdd20d42ed59d" then
    (Fields.decodeBytes initial? (raw (include_str "../../fixtures/coupled_mode_approximation/original/world-flat.json")) limits).bind actualWorld
  else if name = "world-raised" ∧ pin = "sha256:539bb1e4f03bd32b3fa3198f5c100d1348897cfbcdd5833b392c24a483c1eb9f" then
    (Fields.decodeBytes initial? (raw (include_str "../../fixtures/coupled_mode_approximation/original/world-raised.json")) limits).bind actualWorld
  else none

private def readRows (registration : Registration) :
    Option (CoupledChronologyMixture.Rows × CoupledChronologyPosteriorLaw.OrderTables) := do
  let rows ← registration.roster.mapM fun (name, pin) => do
    let world ← worldLookup name pin
    let components ← registration.windows.mapM fun (mode, band) => do
      let datum ← CoupledChronologyPrior.component world registration.withheld registration.event
        registration.first registration.second band
      return (mode, datum)
    let early : CoupledChronologyMixture.Entry := (name, ⟨components, (0, 0), (0, 0), (0, 0)⟩)
    let masses ← CoupledChronologyPrior.worldBands (CoupledChronologyMixture.components registration early)
    return (name, ⟨components, masses.evidence, masses.event, masses.complement⟩)
  let tables ← registration.roster.mapM fun (name, pin) => do
    let world ← worldLookup name pin
    let entries ← registration.windows.mapM fun (_, band) => do
      let bands ← CoupledLagWindowMeasure.readOrderBands world registration.withheld registration.event
        registration.first registration.second band
      return (band, bands)
    return (name, entries)
  return (rows, tables)

private def originals : CoupledModeApproximationSource.Originals :=
  ⟨raw (include_str "../../fixtures/coupled_mode_approximation/request.json"),
    raw (include_str "../../fixtures/coupled_mode_approximation/chronology.json"),
    raw (include_str "../../fixtures/coupled_mode_approximation/model.json"),
    raw (include_str "../../fixtures/coupled_mode_approximation/estimates.json"),
    raw (include_str "../../fixtures/coupled_mode_approximation/report.json")⟩

private def pins : CoupledModeApproximationSource.Pins :=
  ⟨⟨"sha256:27ae64e4d1037ed666e5da65bf265c8ebb3bf5c08a8a8dc28b50280b459bf03b", 198⟩,
    ⟨"sha256:2565f2face8252169a2e77f0db64efb93527f992a241ffdff86176b3e12b4920", 517⟩,
    ⟨"sha256:5e0e3c40a31cd9174259809a10740850fc6459b55c5d7337ba412f995056c84a", 681⟩,
    ⟨"sha256:77949efe5017d2f9f7d410ac56d52c5d8aa4d05d74d24fe0a80f4429890342a8", 387⟩,
    ⟨"sha256:911c6e2400da4dfa2c8e65cbfd2a25a9bb45fa9a1e93ae19ca18aeec4eace20c", 3025⟩,
    ⟨"sha256:2ad766f896589f19034085d99c7cc6a1063a2f6571297ba986f4f092ee267fa5", 3043⟩,
    "stock",
    [(⟨"equal-prior", "early", .before⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
     (⟨"equal-prior", "early", .after⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
     (⟨"equal-prior", "early", .tie⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
     (⟨"equal-prior", "late", .before⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
     (⟨"equal-prior", "late", .after⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
     (⟨"equal-prior", "late", .tie⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
     (⟨"raised-prior", "early", .before⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
     (⟨"raised-prior", "early", .after⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
     (⟨"raised-prior", "early", .tie⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
     (⟨"raised-prior", "late", .before⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩),
     (⟨"raised-prior", "late", .after⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩),
     (⟨"raised-prior", "late", .tie⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩)]⟩

private def buildFixture :
    Option (CoupledChronologyMixture.Rows × CoupledChronologyPosteriorLaw.OrderTables) := do
  let request ← Fields.decodeBytes some originals.chronology limits
  let model ← Fields.decodeBytes some originals.model limits
  let registered ← CoupledChronologyOriginals.registration request model pins.model.digest pins.target
  readRows registered

private def acceptsOriginals : Bool :=
  match buildFixture with
  | none => false
  | some (rows, tables) =>
    match CoupledModeApproximationSource.replay originals pins limits 256 worldLookup rows tables with
    | .error _ => false
    | .ok checked =>
      let decisions := checked.entries.map (fun row => (row.key.prior, row.key.mode, row.projection.status))
      decide (decisions = [
        ("equal-prior", "early", .conditional (1, 1)), ("equal-prior", "early", .conditional (0, 0)),
        ("equal-prior", "early", .conditional (0, 0)),
        ("equal-prior", "late", .conditional (0, 0)), ("equal-prior", "late", .conditional (1, 1)),
        ("equal-prior", "late", .conditional (0, 0)),
        ("raised-prior", "early", .conditional (1, 1)), ("raised-prior", "early", .conditional (0, 0)),
        ("raised-prior", "early", .conditional (0, 0)),
        ("raised-prior", "late", .conditional (0, 0)), ("raised-prior", "late", .conditional (1, 1)),
        ("raised-prior", "late", .conditional (0, 0))] ∧
        (checked.entries.map (fun row => row.projection.tightened.total.1)) =
          [57/128, 57/128, 57/128, 43/128, 43/128, 43/128, 75/256, 75/256, 75/256, 97/256, 97/256, 97/256])

#guard acceptsOriginals

open MeasureTheory
open CoupledChronologyComponentMeasure (law jointOrder selectedSet)

theorem checked_certain_order_is_on_the_retained_mode
    {rows : CoupledChronologyMixture.Rows} {tables : CoupledChronologyPosteriorLaw.OrderTables}
    (checked : CoupledModeApproximationSource.Certificate originals pins limits 256 worldLookup rows tables)
    (family : CoupledChronologyPosteriorLaw.Family checked.registration worldLookup rows)
    (entry : CoupledModeApproximationBatch.Entry) (member : entry ∈ checked.entries)
    (unit : entry.projection.status = .conditional (1, 1))
    (error : ∀ prior, checked.registration.priors.lookup entry.key.prior = some prior → entry.Warranted family prior) :
    ∃ prior, checked.registration.priors.lookup entry.key.prior = some prior ∧
      (law family prior).real (jointOrder family entry.key.mode entry.key.direction) =
        (law family prior).real (selectedSet 1 rows entry.key.mode) := by
  obtain ⟨prior, picked, certified⟩ := checked.conditional_order family entry member error
  obtain ⟨_, positive, bounds⟩ := certified.conditional_order (1, 1) unit
  have exactRatio : (law family prior).real (jointOrder family entry.key.mode entry.key.direction) /
      (law family prior).real (selectedSet 1 rows entry.key.mode) = 1 := by
    apply le_antisymm
    · simpa using bounds.2
    · simpa using bounds.1
  exact ⟨prior, picked, by have h := (div_eq_iff (ne_of_gt positive)).mp exactRatio; simpa using h⟩

#print axioms checked_certain_order_is_on_the_retained_mode

end GeoLean.W45ModeFixture
