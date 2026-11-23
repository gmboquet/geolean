import GeoLean.UQ.PilotUtilityEvidence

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

private def refuses (input : CoupledModeApproximationSource.Originals)
    (approved : CoupledModeApproximationSource.Pins) (expected : CoupledModeApproximationSource.Failure)
    (dropTable : Bool := false) : Bool :=
  match buildFixture with
  | none => false
  | some (rows, tables) =>
    let selected := if dropTable then tables.drop 1 else tables
    match CoupledModeApproximationSource.replay input approved limits 256 worldLookup rows selected with
    | .error actual => decide (actual = expected)
    | .ok _ => false

-- missing-profile
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/missing-profile/request.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/missing-profile/report.json") }
  { pins with
    request := ⟨"sha256:4c2bcfbe5aeb3b64901c15688623e3adcfda6fc462adcda14d0cb2130d8ee770", 453⟩
    report := ⟨"sha256:7b8ca63f65820e6243195a0f0197e9ae21e80513a985c7bc927932221e626f7f", 2979⟩ } .requestRejected

-- malformed-chronology
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-chronology/request.json")
    chronology := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-chronology/chronology.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-chronology/report.json") }
  { pins with
    request := ⟨"sha256:a821a3161a190b829a15107e3693d9de7ff80324726e6493a2710fd633d87574", 515⟩
    chronology := ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩
    report := ⟨"sha256:adbf48b5075e97257f48e1aeb0824cdadc2c6e6316eb8c18ed4a6ed19d9e9d92", 3041⟩ } .chronologyRejected

-- malformed-physical-model
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-physical-model/request.json")
    model := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-physical-model/model.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/malformed-physical-model/report.json") }
  { pins with
    request := ⟨"sha256:d7daa52a1b148d03d34c45d3d69487373c23096b6026141e3b447c01907a4568", 515⟩
    model := ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩
    report := ⟨"sha256:3fdb3af9f3f64a6922efc08818e8ce09be34693fe899eb5d61d82e8e2c8403e4", 3041⟩ } .modelRejected

-- unknown-order-label
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/unknown-order-label/request.json")
    estimates := raw (include_str "../../fixtures/coupled_mode_approximation/controls/unknown-order-label/estimates.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/unknown-order-label/report.json") }
  { pins with
    request := ⟨"sha256:633268b3d5747a8f861528af1bb8cf542f10b808a75bf9ec71dc0a11fbda445a", 517⟩
    estimates := ⟨"sha256:864b392a9d65a22d520a79aa3106a2b18447821b3cf410ebca4c9c4890ff7747", 3027⟩
    report := ⟨"sha256:1eefdea8392c9991bca44d3daa2cccf41222a16ef11ab30e1f8f148cb014cf8d", 3043⟩ } .estimatesRejected

-- unresolved-with-probability
#guard refuses
  { originals with
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/unresolved-with-probability/report.json") }
  { pins with
    report := ⟨"sha256:84ab669d942999d8f1ca212ffb08106ae61c99453afc535463762ac178e4f41c", 3053⟩ } .reportRejected

-- foreign-selected-candidate
#guard refuses
  originals
  { pins with
    candidate := ⟨"sha256:8888888888888888888888888888888888888888888888888888888888888888", 198⟩ } .originalMismatch

-- changed-report-selection
#guard refuses
  { originals with
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/changed-report-selection/report.json") }
  { pins with
    report := ⟨"sha256:1c37e2d84affc8798b63b76ab2b2a0da50e262a3502f9103ce251a1013365283", 3051⟩ } .selectionMismatch

-- retargeted-physical-model
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/retargeted-physical-model/request.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/retargeted-physical-model/report.json") }
  { pins with
    request := ⟨"sha256:03946f427b1d85a7ed47773ecfa284c368c1bf6010036b7d99d8362b663ae5df", 525⟩
    report := ⟨"sha256:1c37e2d84affc8798b63b76ab2b2a0da50e262a3502f9103ce251a1013365283", 3051⟩
    target := "changed-stock" } .registrationMismatch

-- swapped-mode-result
#guard refuses
  { originals with
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/swapped-mode-result/report.json") }
  { pins with
    report := ⟨"sha256:9df318a1a115fd06580a2b6ee401ba25879b4dcc25584aac5b1912b06a9b2313", 3042⟩ } .rowCorrespondenceMismatch

-- foreign-numerical-warrant
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/foreign-numerical-warrant/request.json")
    estimates := raw (include_str "../../fixtures/coupled_mode_approximation/controls/foreign-numerical-warrant/estimates.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/foreign-numerical-warrant/report.json") }
  { pins with
    request := ⟨"sha256:f34cf5d4145ddb87535230580dd3539f6c457b0c6eb1ad27188e9cfd43242ac4", 517⟩
    estimates := ⟨"sha256:d78d4f6994f6d148040289fabe1e437beb9670eb7106ceb2a6e2be846cc47026", 3025⟩
    report := ⟨"sha256:b0043e51f77dffc61873810e6cbc71616f81b9c6df24e8e11e2d72869a58e55f", 3043⟩ } .warrantMismatch

-- incomplete-predecessor-tables
#guard refuses
  originals
  pins .predecessorRejected true

-- collapsed-late-mode
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/collapsed-late-mode/request.json")
    estimates := raw (include_str "../../fixtures/coupled_mode_approximation/controls/collapsed-late-mode/estimates.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/collapsed-late-mode/report.json") }
  { pins with
    request := ⟨"sha256:bcb5dd15bdf8fbba63032bb8001a85ded92dc059a8af2af94446ab6c67eb835e", 517⟩
    estimates := ⟨"sha256:a39b7b93f60df89cb742d09becf15d543c5d8f2547322ab3c4b446b980442c22", 1551⟩
    report := ⟨"sha256:7df8b42a14f28cf6cf3399cbbe24dbb559cca9a4d3d8ce4a187a1147ce875fa3", 1824⟩
    warrants := [
      (⟨"equal-prior", "early", .before⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
      (⟨"equal-prior", "early", .after⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
      (⟨"equal-prior", "early", .tie⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
      (⟨"raised-prior", "early", .before⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
      (⟨"raised-prior", "early", .after⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
      (⟨"raised-prior", "early", .tie⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩)] } .rowProjectionMismatch

-- reordered-complete-roster
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/reordered-complete-roster/request.json")
    estimates := raw (include_str "../../fixtures/coupled_mode_approximation/controls/reordered-complete-roster/estimates.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/reordered-complete-roster/report.json") }
  { pins with
    request := ⟨"sha256:ceb8e262912bdf0ed49ab175e833abbb642a85aee74ddc09ee1c33254da933d5", 517⟩
    estimates := ⟨"sha256:28e58c7406d86b36014a2019fb6c34577497683ef56664a57f9e84ae9a0a40ca", 3025⟩
    report := ⟨"sha256:54b3169305c229d2af16ed570b3bffa8d75960385a99ee8acb8f1f042c975941", 3043⟩
    warrants := [
      (⟨"raised-prior", "late", .tie⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩),
      (⟨"raised-prior", "late", .after⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩),
      (⟨"raised-prior", "late", .before⟩, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩),
      (⟨"raised-prior", "early", .tie⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
      (⟨"raised-prior", "early", .after⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
      (⟨"raised-prior", "early", .before⟩, ⟨"sha256:e1930dd62149ad0a6b51856f779f2487f2d604afaf1121557ea0981b597d0abf", 276⟩),
      (⟨"equal-prior", "late", .tie⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
      (⟨"equal-prior", "late", .after⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
      (⟨"equal-prior", "late", .before⟩, ⟨"sha256:0dd4d499afc3f8bb38653670fe047f0cac38d39838fd7e66182022ee573c0ca6", 274⟩),
      (⟨"equal-prior", "early", .tie⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
      (⟨"equal-prior", "early", .after⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩),
      (⟨"equal-prior", "early", .before⟩, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩)] } .rowProjectionMismatch

-- invented-certain-tie
#guard refuses
  { originals with
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/invented-certain-tie/report.json") }
  { pins with
    report := ⟨"sha256:9e062faefae3d053cd3186510dfd5f5aa7ac6acc1c2c0168c4d1dcf978b4de67", 3043⟩ } .rowProjectionMismatch

-- negative-error-radius
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/negative-error-radius/request.json")
    estimates := raw (include_str "../../fixtures/coupled_mode_approximation/controls/negative-error-radius/estimates.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/negative-error-radius/report.json") }
  { pins with
    request := ⟨"sha256:549eec5d8117a285c78274e835410f1f9adeb086c4b28541af7d5a983732593d", 517⟩
    estimates := ⟨"sha256:92f0d60ac5bb199f3dcc785949dfa1a1e6daf0e48db8ea5c54c351bc4a374f12", 3026⟩
    report := ⟨"sha256:6930079c8ebc7532ca9174623402f8f2e4497fd40d2998e5653b946c7bdee1e5", 3043⟩ } .rowProjectionMismatch

-- changed-named-prior
#guard refuses
  { originals with
    request := raw (include_str "../../fixtures/coupled_mode_approximation/controls/changed-named-prior/request.json")
    chronology := raw (include_str "../../fixtures/coupled_mode_approximation/controls/changed-named-prior/chronology.json")
    report := raw (include_str "../../fixtures/coupled_mode_approximation/controls/changed-named-prior/report.json") }
  { pins with
    request := ⟨"sha256:7fd32ce3328a2df12e382005173fd6e5a342363a73c06574ef95b282083cad81", 517⟩
    chronology := ⟨"sha256:444f4eee3cf3b727773884dbf5ad77628a54af955b5acaaa2835438380028ae3", 681⟩
    report := ⟨"sha256:9e367b4917606e622cdfd9bb1d2e40187de7dd0f8de4c2e3f961bcf7a25e24ad", 3043⟩ } .rowProjectionMismatch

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

namespace PilotUtility

open GeoLean.General (SourceIndex)
open PilotUncertaintyUtility (Assessment Scope evaluate)
open CoupledModeApproximation (Status)
open PilotUtilitySource (RowSelection PublishedRow)
open PilotUtilityEvidence (BranchEvidence)

private def approvedForward : PilotForwardEvidence.Identities :=
  ⟨⟨"sha256:dc2f9c48dbdbd8a949ef2a6b9cee027df0cd15f79146363a8146ceecfcb5cbfb", 125⟩,
   ⟨"sha256:bde123a2bf5edfd33d8c9c90540c2a18dad7c36463612f6cfda98b130d5f7bb4", 1261⟩,
   ⟨"sha256:9e6b1ed7ac6449019cfe75df9962cd7f335340de9e91fb00c768869e54ea08e7", 287⟩,
   ⟨"sha256:9d8048f70b2083873bffbb445bd1ddf6473c4942adff17c371e12425a855c53f", 252⟩,
   ⟨"sha256:3fab3ae475d0bf1d7803a58734d4c99cde71e1d85aa3f3966532058208e79d35", 438⟩⟩

private def sharedRoles : ForwardJointExecution.Roles :=
  ⟨⟨"sha256:c128357e201bbc3f37e770e2543a9eb2f23c5af0f047b503b599a4afe96ecb96", 205⟩,
   ⟨"sha256:2dc52e124a4dd1c8aee853411d8d56c33240c36bbb8afdaa0813e90848b48ead", 204⟩,
   ⟨"sha256:2dc52e124a4dd1c8aee853411d8d56c33240c36bbb8afdaa0813e90848b48ead", 204⟩,
   ⟨"sha256:fd8ea52ba70f6abac7fe8489d192f51e10faa0957bc8f16909810408dfde5600", 207⟩,
   ⟨"sha256:fd8ea52ba70f6abac7fe8489d192f51e10faa0957bc8f16909810408dfde5600", 207⟩,
   ⟨"sha256:2dc52e124a4dd1c8aee853411d8d56c33240c36bbb8afdaa0813e90848b48ead", 204⟩,
   ⟨"sha256:fd8ea52ba70f6abac7fe8489d192f51e10faa0957bc8f16909810408dfde5600", 207⟩⟩

private def forwardDocuments : PilotForwardEvidence.Originals :=
  ⟨raw (include_str "../../fixtures/forward_joint_execution/forward-source.json"),
    raw (include_str "../../fixtures/forward_joint_execution/forward-request.json"),
    raw (include_str "../../fixtures/forward_joint_execution/input-law.json"),
    raw (include_str "../../fixtures/forward_joint_execution/pushforward.json"), approvedForward⟩

private def graph : SourceIndex := ⟨"sha256:781b3531fc77a6f975bf52689f560d9c10d087b7e801718f39652cbfdfa74949", 100⟩

private def earlyBranch : PilotBranchEvidence.Selection :=
  ⟨⟨graph, "baseline-execution", "equal-prior", "early"⟩,
   ⟨⟨"sha256:e8aa48fc6278db9f02cafe13fa27f692bea5e83a4887f5bc5f70d5c3d11423b3", 277⟩,
    ⟨"sha256:edbdac03c4257b821ca00d110a0103726b2534b4fd44b8b0ac13f3c334ab4983", 2250⟩,
    ⟨"sha256:0a546f6b359cb4b6cd2130f03737f957d08be984fb5546f3bbfd234102076d02", 2306⟩⟩⟩

private def earlyRisk : PilotBranchEvidence.Originals :=
  ⟨raw (include_str "../../fixtures/pilot_uncertainty_utility/original/baseline-execution-law.json"),
    raw (include_str "../../fixtures/pilot_uncertainty_utility/baseline-execution-risk-request.json"),
    raw (include_str "../../fixtures/pilot_uncertainty_utility/baseline-execution-risk-result.json"), earlyBranch.originals⟩

private def lateBranch : PilotBranchEvidence.Selection :=
  ⟨⟨graph, "alternative-execution", "raised-prior", "late"⟩,
   ⟨⟨"sha256:0fdc79dd36cb88dc304f189aae5c2f448f3a9b109adaaa1f0957fb9609b6a8d2", 280⟩,
    ⟨"sha256:6b00d8f32205005f2cb3fbc31e0510f0342332eb020a7a80de670852b7283f06", 1571⟩,
    ⟨"sha256:177dcf87cac95eae392a04273281b6ff594b82fe783a37501eb89c2607446f79", 1627⟩⟩⟩

private def lateRisk : PilotBranchEvidence.Originals :=
  ⟨raw (include_str "../../fixtures/pilot_uncertainty_utility/original/alternative-execution-law.json"),
    raw (include_str "../../fixtures/pilot_uncertainty_utility/alternative-execution-risk-request.json"),
    raw (include_str "../../fixtures/pilot_uncertainty_utility/alternative-execution-risk-result.json"), lateBranch.originals⟩

private def nearEarlyScope : Scope :=
  ⟨graph, ⟨"sha256:00f1c8b4559f26d58d87d6bf09f8c01560f3d4ca9860dbc71ca6bdf95987a4c0", 299⟩,
    ⟨"sha256:cf0692f8d06d3e4af081e9419ade9dabbb3d2b0018fd0ae4e65ba91446b463a2", 98⟩,
    ⟨"sha256:06ce0874def67d5a70248c7b361a38156c8f92efd2f9e3d66f053a8572f2f3b5", 94⟩,
    "baseline-execution", "equal-prior", "early", "stock", .before⟩

private def nearEarly : RowSelection :=
  ⟨⟨nearEarlyScope, (7 / 10), (6 / 5),
      (0 / 1)⟩,
    approvedForward, sharedRoles,
    ⟨pins.candidate, pins.request, pins.report, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩⟩⟩

private def wholeEarlyScope : Scope :=
  ⟨graph, ⟨"sha256:adb123fda10067f4751abfeab7035353f9ef2021a8555bb5461bf20b60fa2563", 300⟩,
    ⟨"sha256:221e58ccf2c7d152225e619fac25ac2e77a2ec3a12bb94b3bfa6050ca656c2a6", 98⟩,
    ⟨"sha256:5822ad0382e0467cb17a7c2bca65b27f45e6d9e2001a376120bf5c9746a4fe1a", 103⟩,
    "baseline-execution", "equal-prior", "early", "stock", .before⟩

private def wholeEarly : RowSelection :=
  ⟨⟨wholeEarlyScope, (7 / 10), (1 / 1),
      (0 / 1)⟩,
    approvedForward, sharedRoles,
    ⟨pins.candidate, pins.request, pins.report, ⟨"sha256:a74f5a98d92311e45265c681da59f812b33e13c076a942e63750758de6112b30", 275⟩⟩⟩

private def wholeLateScope : Scope :=
  ⟨graph, ⟨"sha256:adb123fda10067f4751abfeab7035353f9ef2021a8555bb5461bf20b60fa2563", 300⟩,
    ⟨"sha256:221e58ccf2c7d152225e619fac25ac2e77a2ec3a12bb94b3bfa6050ca656c2a6", 98⟩,
    ⟨"sha256:5822ad0382e0467cb17a7c2bca65b27f45e6d9e2001a376120bf5c9746a4fe1a", 103⟩,
    "alternative-execution", "raised-prior", "late", "stock", .before⟩

private def wholeLate : RowSelection :=
  ⟨⟨wholeLateScope, (7 / 10), (6 / 5),
      (0 / 1)⟩,
    approvedForward, sharedRoles,
    ⟨pins.candidate, pins.request, pins.report, ⟨"sha256:59226091e6dbaeb79b6b2bc78215fec0fdc9cc158fea7c03038cf2ba929fc5d0", 275⟩⟩⟩

private def approval : PilotUtilitySource.Registration :=
  ⟨[earlyBranch, lateBranch], [nearEarly, wholeEarly, wholeLate]⟩

private def pilotPins : PilotUtilitySource.Pins :=
  ⟨⟨"sha256:acf1a3b9e579a4e8c3a0ce0317a6b514c4af5f66d58257834dbd8606fc5c9858", 8327⟩,
   ⟨"sha256:74ef465082ea79b57796d135564ccbaaa9c71ebf477ee0535e73df92e844267d", 2389⟩⟩

private def pilotOriginals : PilotUtilitySource.Originals :=
  ⟨raw (include_str "../../fixtures/pilot_uncertainty_utility/request.json"),
    raw (include_str "../../fixtures/pilot_uncertainty_utility/report.json"), pilotPins⟩

private def selectedInverse : Option PilotUtilityEvidence.InverseOriginals := do
  let (rows, tables) ← buildFixture
  return ⟨1, originals, pins, limits, 256, worldLookup, rows, tables⟩

private def replayPublishedBranch (selected : PilotBranchEvidence.Selection) (riskDocuments : PilotBranchEvidence.Originals)
    (asked : List RowSelection) (issued : List PublishedRow) : Option BranchEvidence := do
  let chronology ← selectedInverse
  let originalProof ← (CoupledModeApproximationSource.replay chronology.source chronology.pins chronology.limits chronology.bits
    chronology.lookup chronology.rows chronology.tables).toOption
  let risk ← (PilotBranchEvidence.replayRisk selected riskDocuments limits).toOption
  let pairs := asked.zip issued
  let checked ← pairs.mapM fun (registered, published) => do
    let exact := PilotInversePrecision.expectedKey registered.criterion.scope
    let entry ← originalProof.entries.find? fun result => decide (result.key = exact)
    (PilotUtilityEvidence.replayRow risk.risk registered published forwardDocuments 256 chronology entry).toOption
  (PilotUtilityEvidence.checkBranch risk checked).toOption

private def replayPilot : Bool :=
  (do
    let parsed ← (PilotUtilitySource.replay pilotOriginals pilotPins approval limits 256).toOption
    let early ← replayPublishedBranch earlyBranch earlyRisk (approval.rows.take 2) (parsed.report.val.rows.take 2)
    let late ← replayPublishedBranch lateBranch lateRisk (approval.rows.drop 2) (parsed.report.val.rows.drop 2)
    let _ ← (PilotUtilityEvidence.check parsed [early, late]).toOption
    let earlyStatuses := early.rows.map fun (row : PilotUtilityEvidence.RowEvidence early.risk.risk) => row.inverse.entry.projection.status
    let lateStatuses := late.rows.map fun (row : PilotUtilityEvidence.RowEvidence late.risk.risk) => row.inverse.entry.projection.status
    let forwardDecisions := parsed.report.val.rows.map fun (row : PublishedRow) => row.decisions.forwardPrecision
    return decide (early.risk.risk.selected.uses.length = 14 ∧ early.risk.risk.selected.events.length = 3 ∧
      early.risk.risk.selected.total = 3 / 10 ∧ late.risk.risk.selected.uses.length = 7 ∧
      earlyStatuses = [Status.conditional (1, 1), Status.conditional (1, 1)] ∧
      lateStatuses = [Status.conditional (0, 0)] ∧
      forwardDecisions = [Assessment.met, Assessment.adverse, Assessment.met] ∧
      parsed.report.val.summary = Assessment.adverse)).getD false

#guard replayPilot

theorem frozen_width_is_adverse_even_with_sufficient_coverage :
    let observed : PilotUncertaintyUtility.Observation := ⟨⟨-3/5, 3/5⟩, 7/10, some ⟨1, 1⟩⟩
    (evaluate wholeEarly.criterion observed).coverage = .met ∧
      (evaluate wholeEarly.criterion observed).forwardPrecision = .adverse := by decide +kernel

private def refusesPacket (request report : List UInt8) (measured : PilotUtilitySource.Pins)
    (selected : PilotUtilitySource.Registration) (expected : PilotUtilitySource.Failure) : Bool :=
  match PilotUtilitySource.replay ⟨request, report, measured⟩ measured selected limits 256 with
  | .ok _ => false
  | .error actual => decide (actual = expected)

private def refusesBoundRow (report : List UInt8) (index : SourceIndex) (key : CoupledModeApproximationBatch.Key)
    (expected : PilotUtilityEvidence.Failure) : Bool :=
  (do
    let measured := { pilotPins with report := index }
    let parsed ← (PilotUtilitySource.replay { pilotOriginals with report, measured } measured approval limits 256).toOption
    let published ← parsed.report.val.rows.head?
    let chronology ← selectedInverse
    let inverse ← (CoupledModeApproximationSource.replay chronology.source chronology.pins chronology.limits chronology.bits
      chronology.lookup chronology.rows chronology.tables).toOption
    let entry ← inverse.entries.find? fun (row : CoupledModeApproximationBatch.Entry) => decide (row.key = key)
    let risk ← (PilotBranchEvidence.replayRisk earlyBranch earlyRisk limits).toOption
    match PilotUtilityEvidence.replayRow risk.risk nearEarly published forwardDocuments 256 chronology entry with
    | .ok _ => some false
    | .error actual => some (decide (actual = expected))).getD false

private def rejectsOmission (branchLayer : Bool) : Bool :=
  (do
    let parsed ← (PilotUtilitySource.replay pilotOriginals pilotPins approval limits 256).toOption
    let early ← replayPublishedBranch earlyBranch earlyRisk (approval.rows.take 2) (parsed.report.val.rows.take 2)
    if branchLayer then
      match PilotUtilityEvidence.checkBranch early.risk (early.rows.drop 1) with
      | .error (.branchRejected .roleRosterMismatch) => some true
      | _ => some false
    else
      match PilotUtilityEvidence.check parsed [early] with
      | .error .branchRosterMismatch => some true
      | _ => some false).getD false

-- malformed-request
#guard refusesPacket
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/malformed-request/request.json"))
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/malformed-request/report.json"))
  ⟨⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩, ⟨"sha256:5f22cb01ceb2e136423edec2b58079c64a4be0f9508abe7ea8083532013cbfca", 2386⟩⟩
  approval
  .requestRejected

-- relaxed-after-publication
#guard refusesPacket
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/relaxed-after-publication/request.json"))
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/relaxed-after-publication/report.json"))
  ⟨⟨"sha256:2b1db5d09fe289efe2bbafd2743e73abdc6095f9b41d753ecb2f92fa13c01ead", 8327⟩, ⟨"sha256:a6f029ce680cd3ea22dc2f8aaa2530db0d557b834126851d774107ab692c475e", 2389⟩⟩
  approval
  .selectionMismatch

-- duplicated-branch
#guard refusesPacket
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/duplicated-branch/request.json"))
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/duplicated-branch/report.json"))
  ⟨⟨"sha256:3ba510a3856bfa0740d2c33f92fa9d157f7d28efc042c97da644d7a7157b60a6", 8826⟩, ⟨"sha256:33f7a2ddfd17d878a5366fdbb87f81fa2075f2c263ef54e4533ae0f0136bfc86", 2389⟩⟩
  { approval with branches := [earlyBranch, earlyBranch, lateBranch] }
  .branchRosterMismatch

-- missing-alternative
#guard refusesPacket
  pilotOriginals.request
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/missing-alternative/report.json"))
  { pilotPins with report := ⟨"sha256:68d86be7a4170bef3941e7bd2a2ee9b1c3e921bad9f57c1a12ebd54091594909", 1656⟩ }
  approval
  .countMismatch

-- swapped-scale-rows
#guard refusesPacket
  pilotOriginals.request
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/swapped-scale-rows/report.json"))
  { pilotPins with report := ⟨"sha256:13ebe019509e76fd9451fc644f44bc171cff09eac88fe50754a45f1cb1353dc7", 2389⟩ }
  approval
  (.rowRejected .invalidRow)

-- forged-width-pass
#guard refusesPacket
  pilotOriginals.request
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/forged-width-pass/report.json"))
  { pilotPins with report := ⟨"sha256:4c88c61181a795967e15fd7170daee33c41a26d0a4a301ffec3c86cb1ba53eda", 2385⟩ }
  approval
  .decisionMismatch

-- forged-family-pass
#guard refusesPacket
  pilotOriginals.request
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/forged-family-pass/report.json"))
  { pilotPins with report := ⟨"sha256:194478d22c33c7c226b2929d473a16089a58282eac20a3179f5f762255d73f3a", 2385⟩ }
  approval
  .summaryMismatch

-- foreign-request
#guard refusesPacket
  pilotOriginals.request
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/foreign-request/report.json"))
  { pilotPins with report := ⟨"sha256:d068465c70fb4fd48f510ad017fcfc1dcb2a182b193f96393ec9ab63c431153f", 2389⟩ }
  approval
  .reportRequestMismatch

-- invented-forward-interval
#guard refusesBoundRow
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/invented-forward-interval/report.json"))
  ⟨"sha256:91a8b83cd82b12a681fdeac53428c8e479fcfa9b4e32f20571977e17b11d3585", 2393⟩
  (PilotInversePrecision.expectedKey nearEarly.criterion.scope)
  (.forwardRejected .intervalMismatch)

-- invented-shared-coverage
#guard refusesBoundRow
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/invented-shared-coverage/report.json"))
  ⟨"sha256:8cd169dcea0eb5e118fb9a8faee11ed99c811d055585354264379fe5a8d7bca9", 2388⟩
  (PilotInversePrecision.expectedKey nearEarly.criterion.scope)
  (.forwardRejected .coverageMismatch)

-- invented-mode-probability
#guard refusesBoundRow
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/invented-mode-probability/report.json"))
  ⟨"sha256:08384914d85273085ac9cafc8f34a3d1b866265c6db8b000d3edfe5b64b3067a", 2389⟩
  (PilotInversePrecision.expectedKey nearEarly.criterion.scope)
  (.inverseRejected .precisionBandMismatch)

-- hidden-inverse-alternative
#guard refusesBoundRow
  (raw (include_str "../../fixtures/pilot_uncertainty_utility/controls/hidden-inverse-alternative/report.json"))
  ⟨"sha256:97b8b1f54f07ecea48592ed47eeeabf55ed97739b75a040c4c06ba81ede8bffc", 2390⟩
  (PilotInversePrecision.expectedKey nearEarly.criterion.scope)
  (.inverseRejected .precisionBandMismatch)

-- foreign-signed-clock-direction
#guard refusesBoundRow pilotOriginals.report pilotPins.report
  ⟨"equal-prior", "early", .after⟩ (.inverseRejected .orderScopeMismatch)

-- omitted-selected-branch-proof
#guard rejectsOmission false

-- omitted-shared-forward-member
#guard rejectsOmission true

end PilotUtility

#print axioms PilotUtility.frozen_width_is_adverse_even_with_sufficient_coverage

end GeoLean.W45ModeFixture
