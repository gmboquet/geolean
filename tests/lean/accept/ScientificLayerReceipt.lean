import GeoLean.Validation.ScientificLayerReceipt

namespace GeoLean.ScientificLayerReceiptFixture

open GeoLean.Validation.ScientificLayerReceipt

private def selected : Selection :=
  ⟨⟨"sha256:2c744de34d847f77ee5067e080880832c3a1f38d8af24c46c1edd589c2cdd473",
    "sha256:41b9e0b361290310fe4007f1d60f6c6a0ba3307bfd7cfd8ac6340b5456e10bc6",
    "sha256:55eeceb07d321ae27302a308a6834c4c14f77e8e0b8f870ebd1deece11ad394d",
    "local_censored_assessment", "sha256:7f7856a2aa099b3b61dc35a91f744c16e3914c39af28c9b4b706b3ba2f67d6f8",
    ["sha256:345d392fbce2e0bf63e182ae903f57e0357821a8aee76909739d95aa63fac1f2",
     "sha256:651a65cce81a0384d81ceaf00cfb05c61f5e50d3704a64565e7996528bd05a3c"]⟩, .localDecisionVerified, .setValued⟩

private def original : List UInt8 :=
  (include_str "../../../release/formal-handoffs/GL-W46-LANG01/fixtures/adopted-censored.json").toUTF8.data.toList

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem retains_censored_conditional_decision :
    replay selected original {bytes := 16384, depth := 24, nodes := 4096} = some ⟨.openOutcome, .localDecisionVerified, .setValued, true⟩ := by
  decide +kernel

#print axioms retains_censored_conditional_decision

end GeoLean.ScientificLayerReceiptFixture
