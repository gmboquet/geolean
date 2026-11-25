import GeoLean.Language.ProofProgram

namespace GeoLean.OriginalMeanReportSelectedRoot

open GeoLean.Proof.Program GeoLean.Proof.Replay GeoLean.Wire
open GeoLean.Scientific.Shared GeoLean.Statistics

private def bytes (text : String) := text.toUTF8.data.toList
private def packet := bytes (include_str "../../fixtures/original_mean_report/program.json")
private def request := bytes (include_str "../../fixtures/original_mean_report/request.json")
private def report := bytes (include_str "../../fixtures/original_mean_report/report.json")
private def limits : Limits := {bytes := 16384}

private def sourceId := "sha256:076166d439d9f2751f43cd2eef47746876a5b9f9f1d209e3ba67229d27a5a9b2"
private def assumptionId := "sha256:f3100f9f18a81f457ec4248bbdaaac140ed1b045292e9a270ae5b38d8bbb8c4f"
private def coverageId := "sha256:8f7ad864229eb7244ab8459345f1d35a5a8bb3557247394d1dfd1064f68dc7dd"
private def rootId := "sha256:da147e57f339a93068afb3d1833ac78917db4043e8ae2405c24e9bfa9d61bbe6"

-- SHA-256 was computed independently for the original program and each full
-- canonical object preimage. This fixture exercises the supplied digest interface.
private def preimages : List (List UInt8 × String) :=
  [(packet, sourceId),
    (Canonical.hashPreimage (bytes (include_str
      "../../fixtures/original_mean_report/procedure-assumption.json")), assumptionId),
    (Canonical.hashPreimage (bytes (include_str
      "../../fixtures/original_mean_report/coverage-certificate.json")), coverageId),
    (Canonical.hashPreimage (bytes (include_str
      "../../fixtures/original_mean_report/report-certificate.json")), rootId)]

private def fixtureHash (preimage : List UInt8) : String :=
  ((preimages.find? fun pair => pair.1 == preimage).map Prod.snd).getD ""

private def observation := MeanReportSource.replayObservedArithmetic 96 report limits
private def result := replay fixtureHash packet request limits 96 32 256 [] []

#guard match observation, result with
  | some observed, some checked =>
    let expected : Request := ⟨sourceId, 0, rootId, .atom (.meanReport observed.val), [assumptionId]⟩
    decide (observed.val.values = [1/4, 3/4] ∧ observed.val.center = 1/2 ∧ observed.val.radius = 2 ∧
      checked.request = expected ∧ checked.view.raw.roots[0]? = some rootId ∧
      checked.root.node.claim = expected.claim)
  | _, _ => false

private def changedCenter := bytes (include_str "../../fixtures/original_mean_report/changed-center.json")

#guard match observation, Fields.decodeBytes (MeanReportSource.claim? 96) changedCenter limits with
  | some original, some changed =>
    decide (changed = {original.val with center := 3/4}) &&
      (MeanReportSource.replayObservedArithmetic 96 changedCenter limits).isNone
  | _, _ => false

theorem selected_mean_report_sound
    (checked : Checked fixtureHash packet request limits 96 32 256 [])
    {observed : MeanReport.Claim}
    (exactClaim : checked.root.node.claim = .atom (.meanReport observed)) :
    Logic.holds GeoLean.Proof.Program.atomMeaning
      (GeoLean.Proof.Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () → observed.denotation := by
  intro assumptions
  obtain ⟨_, _, _, _, _, _, _, _, selected⟩ :=
    GeoLean.Language.ProofProgram.selected_root_denotation checked
  have meaning := selected assumptions
  rw [exactClaim] at meaning
  exact meaning

#print axioms selected_mean_report_sound

end GeoLean.OriginalMeanReportSelectedRoot
