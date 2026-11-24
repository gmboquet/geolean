import GeoLean.RecordedRun.ConfirmationWords

namespace GeoLean.ForeignAcquisitionProcedureFixture

open GeoLean.RecordedRun GeoLean.Wire

set_option maxRecDepth 10000

private def pins : ConfirmationWords.Pins :=
  ⟨"sha256:87c86d323312a59930a629ff1d521c3cf38f3c291ba616d1d601d474daa79303", "sha256:267c4213bd2ebacc582b90660ec1bd48822d02673d77ea0a337169bc0273854f",
   "sha256:ff7dc35bef66ef5f03d8fde4286796f04832715033e66131e3aff16fcaed1bc8",
   ⟨"fixture:independent-words", "sha256:073171f7f5e1438ae632cb252bda87d19e1bfab1a0ba309e91bdd645886f24ea", "sha256:fd66a185bfff4f3a15de919c1ba737542fc140201351b464673a4c047370f074"⟩⟩

private def foreignProcedure : String := "sha256:367c4213bd2ebacc582b90660ec1bd48822d02673d77ea0a337169bc0273854f"

private def alteredRequest : List UInt8 :=
  (include_str "../../fixtures/witnessed_acquisition_law/foreign_procedure_request.json").toUTF8.data.toList

private def limits : Limits := { bytes := 4 * 1024 * 1024, nodes := 250000, depth := 48 }

private def requestProcedure (document : Value) : Option String := do
  let fields ← Fields.object? ["format", "campaign_sha256", "procedure_sha256", "generation_sha256",
    "word_origin_plan", "registration_head", "confirmation_sample_sha256", "word_count"] document
  let .string digest ← Fields.field? fields "procedure_sha256" | none
  return digest

private theorem admitted_request_retains_procedure {pins : ConfirmationWords.Pins}
    {campaign : FixedCampaign.Campaign} {document : Value}
    (admitted : ConfirmationWords.decodeRequest pins campaign document = some ()) :
    requestProcedure document = some pins.procedure := by
  unfold ConfirmationWords.decodeRequest at admitted
  obtain ⟨fields, originalFields, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨_, _, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨_, _, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨_, _, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨_, _, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨token, originalToken, admitted⟩ := Option.bind_eq_some_iff.mp admitted
  obtain ⟨_, matched, _⟩ := Option.bind_eq_some_iff.mp admitted
  cases token <;> try simp [Fields.literal?] at matched
  rename_i actual
  by_cases same : actual = pins.procedure
  · simp [requestProcedure, originalFields, originalToken, same]
  · simp [same] at matched

theorem altered_request_decodes_foreign_procedure :
    Fields.decodeBytes requestProcedure alteredRequest limits = some foreignProcedure := by
  decide +kernel

theorem foreign_procedure_refused_at_request (campaign : FixedCampaign.Campaign) :
    Fields.decodeBytes (ConfirmationWords.decodeRequest pins campaign) alteredRequest limits = none := by
  cases parsed : parseBytes alteredRequest limits with
  | error _ => simp [Fields.decodeBytes, parsed]
  | ok document =>
    simp only [Fields.decodeBytes, parsed]
    cases accepted : ConfirmationWords.decodeRequest pins campaign document with
    | none => rfl
    | some value =>
      cases value
      have observed : requestProcedure document = some foreignProcedure := by
        simpa [Fields.decodeBytes, parsed] using altered_request_decodes_foreign_procedure
      have same := Option.some.inj ((admitted_request_retains_procedure accepted).symm.trans observed)
      exact False.elim ((by decide +kernel : pins.procedure ≠ foreignProcedure) same)

#print axioms altered_request_decodes_foreign_procedure
#print axioms foreign_procedure_refused_at_request

end GeoLean.ForeignAcquisitionProcedureFixture
