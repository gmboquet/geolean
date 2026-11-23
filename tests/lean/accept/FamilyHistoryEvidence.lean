import GeoLean.UQ.FamilyHistoryEvidence

namespace GeoLean.FamilyHistoryEvidenceFixture

open GeoLean.General (SourceIndex)
open GeoLean.UQ FamilyHistorySource
open GeoLean.Wire (Limits)
open scoped BigOperators

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def baselineDualPins : DualPins :=
  ⟨⟨"sha256:9f8e61744af727ae2901a709c1f846cf3d50778a0a6b9a2628199235d8730d0f", 187⟩,
    ⟨"sha256:e059750ccd352d61bf217fb44ec97c7d199505c152cd1430cc1fe663266ea84d", 553⟩,
    ⟨"sha256:b2e49f05a0d97d7ec979c6e02db19fcc160c37681b0dad8c2cc73b230d86e207", 422⟩,
    ⟨"sha256:b9a2d11df13f6b662e95a279034694639c2bde50bf49eff39feda4ecec2076ec", 315⟩,
    ⟨"sha256:2fa087cfad3185c00bc596513931adf7482a19303a33df31c0e3963fa1dd4cda", 553⟩,
    ⟨"sha256:420be89bf09444750b69a86cf74a36dbb57d4e4140bdba83e7507a00512c17eb", 748⟩⟩

private def baselineWarrantPins : Warrants :=
  ⟨⟨"sha256:3cf97582dac210237d6d95cae23a724e763aa7341d9105bd176eac4229641691", 607⟩,
    ⟨"sha256:e4b984e9812792df7ad4ebe42585107a8ab58aa83a3df7e22516e73d57bde8b5", 608⟩,
    ⟨"sha256:d1f7a56d54207aedd5fe9a1d9c9e07ef20b7f8a9a62c727676aa9316e4f88439", 611⟩,
    ⟨"sha256:2ed835af1d140e719fb542b4dec2cbec051fc3bfc8aa75d12d36442eb3fc634d", 608⟩,
    ⟨"sha256:b5ad97f0dfcdaa3a309255c300892e7220efbb666745a0b160e73f4be546f90c", 606⟩,
    ⟨"sha256:daa82171b140bdab6815ebb0facde0f60a5b0b3a3659b9f629bc999df8ba47d1", 613⟩⟩

private def baselineScope : Selection :=
  ⟨⟨"baseline-history", "center-prior"⟩, ⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩,
    baselineDualPins, baselineWarrantPins⟩

private def baselineMember : MemberOriginals :=
  ⟨⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/request.json"),
      raw (include_str "../../fixtures/family_history_transport/members/baseline-history/model.json"),
      raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/law.json"),
      raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/witness.json"),
      raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/report.json")⟩,
    ⟨baselineDualPins.candidate, baselineDualPins.request, baselineDualPins.model, baselineDualPins.law, baselineDualPins.witness, baselineDualPins.report⟩⟩

private def baselineEvidence : FamilyHistoryEvidence.Evidence :=
  ⟨⟨"sha256:b6b8859cc9d824ee1053c026e3d6e7e07e3b6292f53f0ad3b04ac3f1f34ef8fc", 426⟩,
    ![⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/forcing-warrant.json"), baselineWarrantPins.forcing⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/boundary-warrant.json"), baselineWarrantPins.boundary⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/discrepancy-warrant.json"), baselineWarrantPins.discrepancy⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/coupling-warrant.json"), baselineWarrantPins.coupling⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/solver-warrant.json"), baselineWarrantPins.solver⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/baseline-history/center-prior/approximation-warrant.json"), baselineWarrantPins.approximation⟩]⟩

private def earlyDualPins : DualPins :=
  ⟨⟨"sha256:54a60e6e4cf3f91ae2946346a0141de3d2a081a5d88477092d84833cfca67e3f", 190⟩,
    ⟨"sha256:c5a4989d316729443fc5399568a6c542dc1675c4355bb9214f1d22ac539f0cd2", 553⟩,
    ⟨"sha256:801aa55a29f0f95a8cbdff65bcd97f63c9eff5c7b8277d89fea1f697ea4668fb", 422⟩,
    ⟨"sha256:76efd4b19bdb8b1a35a22b6e267249b6caaa9015072da97bd37227efbd3819a6", 315⟩,
    ⟨"sha256:072fc13d50149b414e50d3c07fb1f31c3be458e42094cf1d3af38c5a433181ee", 555⟩,
    ⟨"sha256:84d7f9e48fee317d8aa7762785097c987db3289bf09e05f56c5c3fb3e571f313", 750⟩⟩

private def earlyWarrantPins : Warrants :=
  ⟨⟨"sha256:092a11628eb281e2272486468f71d497a3976f68ec2fcb28cfe3e15a87dd24b4", 608⟩,
    ⟨"sha256:e0470359f588050f5837a03cd582d5f1bff1ff8c858eff1ab10d898f38e1d0ff", 610⟩,
    ⟨"sha256:01b64927ebad684e0fb6b8db358fe38acea07a1a5f433e571f9afec382a4b600", 613⟩,
    ⟨"sha256:4e8956a2d11c69c910ea8f943759ee6b75ff7e21809b5289fbfd1657ce1e247a", 610⟩,
    ⟨"sha256:18e49f50d9e4ac14d2752d7a531e3301123c939f8b337c282d9257375b071d1a", 608⟩,
    ⟨"sha256:e99c0366e02dce53815a80ac131c35ef1a9ae30466e3dfd797a8e88c2802291d", 615⟩⟩

private def earlyScope : Selection :=
  ⟨⟨"accelerated-history", "early-prior"⟩, ⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩,
    earlyDualPins, earlyWarrantPins⟩

private def earlyMember : MemberOriginals :=
  ⟨⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/request.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/model.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/law.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/witness.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/report.json")⟩,
    ⟨earlyDualPins.candidate, earlyDualPins.request, earlyDualPins.model, earlyDualPins.law, earlyDualPins.witness, earlyDualPins.report⟩⟩

private def earlyEvidence : FamilyHistoryEvidence.Evidence :=
  ⟨⟨"sha256:3112e5ac85ac8bc507a6c366bb8a66db97607f5185c81a6483379ddae34f5605", 428⟩,
    ![⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/forcing-warrant.json"), earlyWarrantPins.forcing⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/boundary-warrant.json"), earlyWarrantPins.boundary⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/discrepancy-warrant.json"), earlyWarrantPins.discrepancy⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/coupling-warrant.json"), earlyWarrantPins.coupling⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/solver-warrant.json"), earlyWarrantPins.solver⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/early-prior/approximation-warrant.json"), earlyWarrantPins.approximation⟩]⟩

private def lateDualPins : DualPins :=
  ⟨⟨"sha256:54a60e6e4cf3f91ae2946346a0141de3d2a081a5d88477092d84833cfca67e3f", 190⟩,
    ⟨"sha256:f46efdf8ecab343f379b20d0f1d95be472a31a9bede1ed9fa0ab5289376a9c10", 553⟩,
    ⟨"sha256:801aa55a29f0f95a8cbdff65bcd97f63c9eff5c7b8277d89fea1f697ea4668fb", 422⟩,
    ⟨"sha256:bb9ad909638288e1a14272e0cc8c8357fa00471c22d49e0acfe5721c2b99051e", 315⟩,
    ⟨"sha256:a3d02af310b3cf3ae0fd69802150f7f412dca5865b29b655aab4b79e259125c7", 553⟩,
    ⟨"sha256:4a3d6b5885be3514fe022b62fa83b37eec2f9fbe5eca7b3e2d650ec523d57d41", 748⟩⟩

private def lateWarrantPins : Warrants :=
  ⟨⟨"sha256:7d13025ed56e283833f037a62fa50ae8eeed0ffcd5ee05babaf08cd55a80f81b", 607⟩,
    ⟨"sha256:e650a5824909018f2be374c147e70eede4521d33d9841c7c0d315d5a3c046ff5", 609⟩,
    ⟨"sha256:d0eddd4c367e9748f8c273ccb7d08cfb44b8ff843ae1f0c58f281ec3c46bbd38", 612⟩,
    ⟨"sha256:7dd4042e837aaf8ce67840216cb86f2e02f71b51d13e92d4e98e56df2f76ff97", 609⟩,
    ⟨"sha256:849213be32e80c506ba7ac46620184621f77bf467d40f0dc9090cb65aaf1bc35", 607⟩,
    ⟨"sha256:5982e5e96efc245553d86f1e3cd5f419ec8589b4ef4a83bae606fbb319063334", 614⟩⟩

private def lateScope : Selection :=
  ⟨⟨"accelerated-history", "late-prior"⟩, ⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩,
    lateDualPins, lateWarrantPins⟩

private def lateMember : MemberOriginals :=
  ⟨⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/request.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/model.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/law.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/witness.json"),
      raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/report.json")⟩,
    ⟨lateDualPins.candidate, lateDualPins.request, lateDualPins.model, lateDualPins.law, lateDualPins.witness, lateDualPins.report⟩⟩

private def lateEvidence : FamilyHistoryEvidence.Evidence :=
  ⟨⟨"sha256:a96f537573cffcc7355b20db86c3df8f520eb0bde356a1fe22e2cc2067661e35", 427⟩,
    ![⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/forcing-warrant.json"), lateWarrantPins.forcing⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/boundary-warrant.json"), lateWarrantPins.boundary⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/discrepancy-warrant.json"), lateWarrantPins.discrepancy⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/coupling-warrant.json"), lateWarrantPins.coupling⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/solver-warrant.json"), lateWarrantPins.solver⟩,
      ⟨raw (include_str "../../fixtures/family_history_transport/members/accelerated-history/late-prior/approximation-warrant.json"), lateWarrantPins.approximation⟩]⟩

private def originals : Originals :=
  ⟨raw (include_str "../../fixtures/family_history_transport/request.json"),
    raw (include_str "../../fixtures/family_history_transport/target.json"),
    raw (include_str "../../fixtures/family_history_transport/report.json")⟩

private def pins : Pins :=
  ⟨⟨"sha256:d894dcdb46b505df01592c1133ed31fb1370ec77cbde7e20c599215c88eec0f9", 4620⟩,
    ⟨"sha256:78d2954d15e6eb59d1522c93fc2c4a6a1694eab5fa1bb9b788af6d2a67534faa", 5394⟩,
    ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [baselineScope, earlyScope, lateScope], -27 / 40⟩⟩

private def memberInputs : List MemberOriginals := [baselineMember, earlyMember, lateMember]
private def rawEvidence : List FamilyHistoryEvidence.Evidence := [baselineEvidence, earlyEvidence, lateEvidence]

private def acceptsFamily : Bool :=
  match FamilyHistorySource.replay originals pins limits 256 memberInputs with
  | .error _ => false
  | .ok base =>
    match FamilyHistoryEvidence.replay base rawEvidence with
    | .error _ => false
    | .ok checked =>
      decide (base.report.val.familyUpper = -27 / 40 ∧ base.target.val.unit = "kg" ∧
        base.opened.map (fun row => row.output.physicalUpper) = [-7/5, -37/40, -27/40] ∧
        base.opened.map (fun row => row.original_dual.docs.profile.target) = [1/2, 1/4, 3/4] ∧
        checked.members.map (fun row => row.warrants.map (fun warrant => warrant.stage.val)) =
          List.replicate 3 [0, 1, 2, 3, 4, 5])

#guard acceptsFamily

theorem admitted_mixture_has_negative_ceiling
    {base : FamilyHistorySource.Certificate originals pins limits 256 memberInputs}
    (checked : FamilyHistoryEvidence.Certificate base rawEvidence)
    (observations : FamilyHistoryEvidence.Observations base rawEvidence)
    (weight : Fin (base.opened.map Opened.member).length → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1)
    (ceiling : base.request.val.maximumUpper = -27 / 40) :
    (∑ i, weight i * (observations.selected i).toApplication.expectation) ≤ -(27 / 40 : ℝ) := by
  have bounded := checked.requested_upper observations weight nonnegative normalized
  rw [ceiling] at bounded
  have exactValue : ((-27 / 40 : ℚ) : ℝ) = -(27 / 40 : ℝ) := by norm_num
  rwa [exactValue] at bounded

private def refusesMember (record : Originals) (current : Pins) (sources : List MemberOriginals)
    (expected : FamilyHistorySource.Failure) : Bool :=
  match FamilyHistorySource.replay record current limits 256 sources with
  | .error actual => decide (actual = expected)
  | .ok _ => false

private def refusesWarrant (record : Originals) (current : Pins) (evidence : List FamilyHistoryEvidence.Evidence)
    (expected : FamilyHistoryEvidence.Failure) : Bool :=
  match FamilyHistorySource.replay record current limits 256 memberInputs with
  | .error _ => false
  | .ok certified =>
    match FamilyHistoryEvidence.replay certified evidence with
    | .error actual => decide (actual = expected)
    | .ok _ => false

-- malformed-family-request
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/malformed-family-request/request.json") }
  { pins with
    request := ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩ }
  memberInputs
  .requestRejected

-- malformed-common-target
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/malformed-common-target/request.json")
    target := raw (include_str "../../fixtures/family_history_transport/controls/malformed-common-target/target.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/malformed-common-target/report.json") }
  { pins with
    request := ⟨"sha256:53fd16ab870134ca95be579d463e9181b76393f66f6870470b967d0a4783803b", 4618⟩
    report := ⟨"sha256:b5cebe1b6bac1198ff44d00d09d626e5939d5dfbf7cb394897690d76b459ed99", 5392⟩
    approved := ⟨⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩, [baselineScope, earlyScope, lateScope], -27 / 40⟩ }
  memberInputs
  .targetRejected

-- malformed-family-report
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/malformed-family-report/report.json") }
  { pins with
    report := ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩ }
  memberInputs
  .reportRejected

-- lowered-family-unapproved-request
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/lowered-family-unapproved-request/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/lowered-family-unapproved-request/report.json") }
  { pins with
    request := ⟨"sha256:d4a0ec29e8e0175c656f8c79337b166fea37a4a505767ca98d4adda4a196f2de", 4618⟩
    report := ⟨"sha256:0fd58a2dfd42d6923a2e91506d7fc22e37c8785081d6d672ea5d769f05865c55", 5392⟩ }
  memberInputs
  .originalMismatch

-- retargeted-result-request
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/retargeted-result-request/report.json") }
  { pins with
    report := ⟨"sha256:0fd58a2dfd42d6923a2e91506d7fc22e37c8785081d6d672ea5d769f05865c55", 5392⟩ }
  memberInputs
  .selectionMismatch

-- missing-last-member-originals
#guard refusesMember
  originals
  pins
  [baselineMember, earlyMember]
  .rosterMismatch

-- wrong-history-target
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/wrong-history-target/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/wrong-history-target/report.json") }
  { pins with
    request := ⟨"sha256:08ccf8b95f2b6e05496339709ebe1275168b7e4b94ff801a96525c499af8f4f5", 4620⟩
    report := ⟨"sha256:7f8f63ff4399c1216a36ec2bfd0ecd0f980cf88fb682818112c97753c96f9eb3", 5394⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [{ baselineScope with target := baselineDualPins.candidate }, earlyScope, lateScope], -27 / 40⟩ }
  memberInputs
  .memberIdentityMismatch

-- foreign-reported-prior
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/foreign-reported-prior/report.json") }
  { pins with
    report := ⟨"sha256:d3c7078c3aee37f9ee414d5473dda69308328919141c56dfedebe51433e3f79e", 5393⟩ }
  memberInputs
  .memberIdentityMismatch

-- wrong-original-prior-files
#guard refusesMember
  originals
  pins
  [baselineMember, lateMember, earlyMember]
  .memberIdentityMismatch

-- negative-forcing-budget
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/negative-forcing-budget/report.json") }
  { pins with
    report := ⟨"sha256:5c294e04587b26d2528a5653f428735c3fe3d1197f581bf3295b90d516f1da2d", 5395⟩ }
  memberInputs
  .memberBudgetRejected

-- wrong-approximation-budget
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/wrong-approximation-budget/report.json") }
  { pins with
    report := ⟨"sha256:80ce56f59a7c1319acbef713fc1d70d488bce91392aaded98be40b1bcf571c6c", 5394⟩ }
  memberInputs
  .memberBudgetRejected

-- charged-approximation-twice
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/charged-approximation-twice/report.json") }
  { pins with
    report := ⟨"sha256:6159210ef4d22a9ab3684cdf2b917e54d0622d7bdc30d967f8d1faf31fac7c80", 5396⟩ }
  memberInputs
  .memberProjectionMismatch

-- preferred-family-instead-of-max
#guard refusesMember
  { originals with
    report := raw (include_str "../../fixtures/family_history_transport/controls/preferred-family-instead-of-max/report.json") }
  { pins with
    report := ⟨"sha256:d1fbe0cd8696f76cbd5c3f929a23e3d47fc3fad5f247f36ab6aa993956e4af5a", 5394⟩ }
  memberInputs
  .familyProjectionMismatch

-- reported-prior-duplicated
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/reported-prior-duplicated/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/reported-prior-duplicated/report.json") }
  { pins with
    request := ⟨"sha256:7972ec6e7c4f63ea00b9cab161c6bd342aaa5f0391c17ffd795f86a5d70f8958", 4621⟩
    report := ⟨"sha256:262b4e66f0702a3310d1253bb28752d92e42d9f82cccf42b84352a0b2f22c37c", 5397⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [baselineScope, earlyScope, earlyScope], -27 / 40⟩ }
  [baselineMember, earlyMember, earlyMember]
  .familyProjectionMismatch

-- tighter-negative-ceiling
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/tighter-negative-ceiling/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/tighter-negative-ceiling/report.json") }
  { pins with
    request := ⟨"sha256:4934a50d0700266a680d0da0f593fd02e9a30dc3694a41b1079adb3981bc3929", 4618⟩
    report := ⟨"sha256:b00e4c16b0a41752019f03e2fc0d289fd85378821ec07d1cc0f5e5786f64a193", 5392⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [baselineScope, earlyScope, lateScope], -3 / 4⟩ }
  memberInputs
  .ceilingExceeded

-- invented-dual-feasible-value
#guard refusesMember
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/invented-dual-feasible-value/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/invented-dual-feasible-value/report.json") }
  { pins with
    request := ⟨"sha256:7d6dcb4b88a672e0eb19de79b0e202adda8cb4c6cbd58901fc5633f8e83bcf8c", 4620⟩
    report := ⟨"sha256:faa313db66c89e0fbe9246e9b48246d1e4d1283ce3770a432caa99e56d456b32", 5394⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [{ baselineScope with dual := { baselineDualPins with report := ⟨"sha256:95b5c991dc1e7014b8b7cfbf23d163861fd6ea6a9e68cce3c46e1e35ea3bd43b", 748⟩ } }, earlyScope, lateScope], -27 / 40⟩ }
  [{ baselineMember with bytes := { baselineMember.bytes with report := raw (include_str "../../fixtures/family_history_transport/controls/invented-dual-feasible-value/member-dual-report.json") }, pins := { baselineMember.pins with report := ⟨"sha256:95b5c991dc1e7014b8b7cfbf23d163861fd6ea6a9e68cce3c46e1e35ea3bd43b", 748⟩ } }, earlyMember, lateMember]
  (.memberDualRejected .projectionMismatch)

-- missing-independent-execution
#guard refusesWarrant
  originals
  pins
  [baselineEvidence, earlyEvidence]
  .rosterMismatch

-- stale-observed-execution
#guard refusesWarrant
  originals
  pins
  [{ baselineEvidence with execution := earlyEvidence.execution }, earlyEvidence, lateEvidence]
  (.scopeMismatch 0)

-- swapped-physical-source
#guard refusesWarrant
  originals
  pins
  [{ baselineEvidence with originals := fun i => if i = 0 then baselineEvidence.originals 1 else baselineEvidence.originals i }, earlyEvidence, lateEvidence]
  (.identityMismatch 0)

-- invalid-original-warrant
#guard refusesWarrant
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/invalid-original-warrant/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/invalid-original-warrant/report.json") }
  { pins with
    request := ⟨"sha256:b771c2a5733fec1031a603b77c39a3fe80fbd399060671c91e7ec3770ffc7ca8", 4618⟩
    report := ⟨"sha256:9d32785c757a061ae6a45ac4fb7b929dfb703b49e9e313a9f781baee8a2aec48", 5392⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [{ baselineScope with warrants := { baselineWarrantPins with forcing := ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩ } }, earlyScope, lateScope], -27 / 40⟩ }
  [{ baselineEvidence with originals := fun i => if i = 0 then ⟨raw (include_str "../../fixtures/family_history_transport/controls/invalid-original-warrant/forcing-warrant.json"), ⟨"sha256:a6fb08fda1acb957b6116bd37811a1fe41a01611c0631edbf786d6889a27a55c", 2⟩⟩ else baselineEvidence.originals i }, earlyEvidence, lateEvidence]
  (.documentRejected 0)

-- wrong-closing-trace-stage
#guard refusesWarrant
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/wrong-closing-trace-stage/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/wrong-closing-trace-stage/report.json") }
  { pins with
    request := ⟨"sha256:d1a5286db1f603d69571cdd982e0dc0e90eeab62b756d04e5ec493f091909c00", 4620⟩
    report := ⟨"sha256:e62cd72c8c787dfb0fac913e69c294f880736933dc6f8d5f0611c9e61d2474cc", 5394⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [{ baselineScope with warrants := { baselineWarrantPins with forcing := ⟨"sha256:fdfb79ae5fd4f2ebfea6149da4c53b532d5db44cb484a5035ff40753a0690637", 607⟩ } }, earlyScope, lateScope], -27 / 40⟩ }
  [{ baselineEvidence with originals := fun i => if i = 0 then ⟨raw (include_str "../../fixtures/family_history_transport/controls/wrong-closing-trace-stage/forcing-warrant.json"), ⟨"sha256:fdfb79ae5fd4f2ebfea6149da4c53b532d5db44cb484a5035ff40753a0690637", 607⟩⟩ else baselineEvidence.originals i }, earlyEvidence, lateEvidence]
  (.scopeMismatch 0)

-- wrong-original-increment-radius
#guard refusesWarrant
  { originals with
    request := raw (include_str "../../fixtures/family_history_transport/controls/wrong-original-increment-radius/request.json")
    report := raw (include_str "../../fixtures/family_history_transport/controls/wrong-original-increment-radius/report.json") }
  { pins with
    request := ⟨"sha256:c2138e4634ff3f38e8c244bad952d1de4a13b9a74f00cef2aa9668df04cbf3db", 4620⟩
    report := ⟨"sha256:c83341d207937c3fd63b2348d2ef1ff416aba55b17e9f6b0d5ac50223fcb2275", 5394⟩
    approved := ⟨⟨"sha256:2f7152af4cba70f08748aeef8ae222500659176a498df20001bc2335396aaca8", 157⟩, [{ baselineScope with warrants := { baselineWarrantPins with forcing := ⟨"sha256:7130329daf6d62702b96d390c0fef631cca67262f1d3b188bfcf56e614bb81b2", 606⟩ } }, earlyScope, lateScope], -27 / 40⟩ }
  [{ baselineEvidence with originals := fun i => if i = 0 then ⟨raw (include_str "../../fixtures/family_history_transport/controls/wrong-original-increment-radius/forcing-warrant.json"), ⟨"sha256:7130329daf6d62702b96d390c0fef631cca67262f1d3b188bfcf56e614bb81b2", 606⟩⟩ else baselineEvidence.originals i }, earlyEvidence, lateEvidence]
  (.radiusMismatch 0)

open MeasureTheory
open PartitionedDualDomain (Parameters)
open PartitionedDualBound (Profile objective rationalCell objective_at_rational)
open FamilyHistoryTransport (Budget Path physical_global_upper)

private def baselineCell : PartitionedDualDomain.Cell :=
  ⟨⟨"sha256:41b150c3c74a3bbdb9cc69a150c70b4d7a28487512b8c09a5a44090a1a41f90d", 74⟩, ⟨0, 1⟩, ⟨-2, 1 / 2, 0⟩⟩

private def baselineProfile : Profile :=
  ⟨⟨⟨0, 1⟩, [baselineCell]⟩, ⟨1, 0⟩, 1 / 2, ⟨1 / 2, -2⟩, 1 / 20⟩

private def baselineBudget : Budget := ⟨1 / 10, 1 / 20, 1 / 20, 1 / 20, 1 / 20, 1 / 20⟩

private def baselineMatchesOriginals : Bool :=
  match FamilyHistorySource.replay originals pins limits 256 memberInputs with
  | .error _ => false
  | .ok family => match family.opened with
    | [] => false
    | first :: _ => decide (first.original_dual.docs.profile = baselineProfile ∧ first.output.budget = baselineBudget)

#guard baselineMatchesOriginals

private theorem center_mem : ((1 / 2 : ℚ) : ℝ) ∈ Parameters baselineProfile.partition := by
  norm_num [baselineProfile, Set.mem_Icc]

private noncomputable def centerPoint : Parameters baselineProfile.partition :=
  ⟨((1 / 2 : ℚ) : ℝ), center_mem⟩

private def cumulative (stage : Fin 7) : ℚ :=
  ![0, 1 / 10, 3 / 20, 1 / 5, 1 / 4, 3 / 10, 7 / 20] stage

private noncomputable def physicalTrace (stage : Fin 7) (point : Parameters baselineProfile.partition) : ℝ :=
  objective baselineProfile.partition point + (cumulative stage : ℝ)

private theorem witnessed_baseline :
    Path baselineProfile baselineBudget (Measure.dirac centerPoint) physicalTrace := by
  refine ⟨?_, ?_, ?_⟩
  · funext point
    simp [physicalTrace, cumulative]
  · have objectiveIntegral := PartitionedDualIntegrable.objective_integrable baselineProfile.partition
      (Measure.dirac centerPoint)
    exact objectiveIntegral.add (integrable_const (cumulative 6 : ℝ))
  · refine Filter.Eventually.of_forall fun point stage => ?_
    have radius : cumulative stage.succ - cumulative stage.castSucc = baselineBudget.radii stage := by
      fin_cases stage <;> decide +kernel
    have difference :
        physicalTrace stage.succ point - physicalTrace stage.castSucc point = (baselineBudget.radii stage : ℝ) := by
      simp only [physicalTrace]
      linarith only [show (cumulative stage.succ : ℝ) - (cumulative stage.castSucc : ℝ) =
        (baselineBudget.radii stage : ℝ) by exact_mod_cast radius]
    have nonnegative : (0 : ℝ) ≤ (baselineBudget.radii stage : ℝ) := by
      exact_mod_cast (show 0 ≤ baselineBudget.radii stage by fin_cases stage <;> decide +kernel)
    simp only [difference, abs_of_nonneg nonnegative, le_refl]

theorem exact_baseline_physical_path :
    (∫ point, physicalTrace 6 point ∂Measure.dirac centerPoint) = -(7 / 5 : ℝ) ∧
      (∫ point, physicalTrace 6 point ∂Measure.dirac centerPoint) ≤ -(7 / 5 : ℝ) := by
  have cell : rationalCell baselineProfile.partition (1 / 2) = some baselineCell := by decide +kernel
  have reference : objective baselineProfile.partition centerPoint = (baselineCell.objective.eval (1 / 2) : ℝ) :=
    objective_at_rational center_mem cell
  have moment : (∫ point, RobustSource.affineReal baselineProfile.moment point.val ∂Measure.dirac centerPoint) =
      (baselineProfile.target : ℝ) := by
    rw [integral_dirac]
    norm_num [RobustSource.affineReal, baselineProfile, centerPoint]
  have result := physical_global_upper (profile := baselineProfile) (budget := baselineBudget)
    (by decide +kernel) witnessed_baseline moment
  have upper : baselineBudget.upper baselineProfile = -7 / 5 := by decide +kernel
  rw [upper] at result
  have exactValue : ((-7 / 5 : ℚ) : ℝ) = -(7 / 5 : ℝ) := by norm_num
  refine ⟨?_, ?_⟩
  · have complete : cumulative 6 = 7 / 20 := by decide +kernel
    rw [integral_dirac, physicalTrace, reference, complete]
    norm_num [baselineCell, RobustSource.Quadratic.eval]
  · rwa [exactValue] at result

#print axioms admitted_mixture_has_negative_ceiling
#print axioms exact_baseline_physical_path

end GeoLean.FamilyHistoryEvidenceFixture
