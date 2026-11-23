import GeoLean.UQ.PartitionedDualSource

namespace GeoLean.PartitionedDualControlFixture

open GeoLean.UQ.PartitionedDualSource
open GeoLean.Wire (Limits)

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 65536}

private def baseline : Originals :=
  ⟨(raw (include_str "../../fixtures/partitioned_dual/attained/request.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/model.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/law.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/witness.json")),
    (raw (include_str "../../fixtures/partitioned_dual/attained/report.json"))⟩

private def baselinePins : Pins :=
  ⟨⟨"sha256:94530665aaa9bdf619fae07e52e8c8cf1e815a704097e52c86b601655db0c59e", 97⟩,
    ⟨"sha256:bd9fb121ec35d50009e90012342c97e4e533e8df19ed14f4bc045a79ed919305", 551⟩,
    ⟨"sha256:102058e8421153af6f85a0f866032bf62366a1f3e429b95720699f75adb0b79d", 602⟩,
    ⟨"sha256:505e69e71c5bd9bebd076d1d1c9d89783085c275af1a3ffbcabda2b9c0ef9114", 315⟩,
    ⟨"sha256:271f60d13e0edd9a4ea70d9752d71a7218f214f38c1369b9a330828019113fc8", 807⟩,
    ⟨"sha256:2f8ffeaf43cedfd901cfbe544b3a1c73ca71c5984b1da68e233aeea80d122241", 742⟩⟩

private def refuses (originals : Originals) (pins : Pins) (expected : Failure) : Bool :=
  match replay originals pins limits 256 with
  | .ok _ => false
  | .error actual => decide (actual = expected)

-- missing-profile
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/missing-profile/request.json") }
  { baselinePins with
    request := ⟨"sha256:050a869c7949c74c69ec60b010b640efee886fcf96791f8245b94c9a0499ec44", 515⟩ } .requestRejected

-- unrecognized-model-field
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-model-field/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-model-field/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-model-field/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-model-field/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-model-field/report.json") }
  { baselinePins with
    request := ⟨"sha256:4003067030b3c58ff65c4bd0f0028a1e1e1d05bc907c1dbb9ec9c95b92cb6362", 551⟩
    model := ⟨"sha256:0f922c43f2681425af297a0e74eba28add68014c3ee9be31e80f06c5f09a4294", 622⟩
    law := ⟨"sha256:9c2ac28deadc2928a5366fe2ed9cdf6f63342d73f8416f94b5b2cf59bae517be", 315⟩
    witness := ⟨"sha256:a1fa0cf8572bfb9d0b3ddb15e10fd11dd82801ce748934f8fc1dab926f149c9d", 807⟩
    report := ⟨"sha256:60d5b26fa15653b66b8a7dace9e026b103d9057fa393589bda6f703719dc87ab", 742⟩ } .modelRejected

-- finite-table-in-place-of-law
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/finite-table-in-place-of-law/request.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/finite-table-in-place-of-law/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/finite-table-in-place-of-law/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/finite-table-in-place-of-law/report.json") }
  { baselinePins with
    request := ⟨"sha256:47590ef777e8223a20c32a77caaa9fcea4b76630232d66160a8fa0a15e8749ec", 551⟩
    law := ⟨"sha256:99032309f4e7c59bf811c6620fa604243362c1e28708394aafe230d8064f4e69", 294⟩
    witness := ⟨"sha256:7d63d2a715a6a09c7fd567a9a0ad3a4be5630c68dc4be66a2d67db17c06a68c4", 807⟩
    report := ⟨"sha256:694bac1bf205e808e42e48a9d81bc482a403b25a98a03de19140fbc5bd089485", 742⟩ } .lawRejected

-- invalid-atom-type
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/invalid-atom-type/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/invalid-atom-type/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/invalid-atom-type/report.json") }
  { baselinePins with
    request := ⟨"sha256:8c7094ea58ac6731aff54e63daf4d3c727b5bc043ba782a24c351648dac1f3b0", 551⟩
    witness := ⟨"sha256:5fb136d83c09ff6a0c44efdd86f49e8308c34edc04244ea6c18616f09777be48", 803⟩
    report := ⟨"sha256:05e4ce168e98a22b46829cd348d339355b4f7b9f79cd39a2798e64d36b5b251a", 742⟩ } .witnessRejected

-- unrecognized-report-field
#guard refuses
  { baseline with
    report := raw (include_str "../../fixtures/partitioned_dual/controls/unrecognized-report-field/report.json") }
  { baselinePins with
    report := ⟨"sha256:c1ae457785551234bd5c4260a7103b28c46400b687d249ac16b535f5a1c2178b", 760⟩ } .reportRejected

-- foreign-measured-model
#guard refuses
  baseline
  { baselinePins with
    model := ⟨"sha256:8888888888888888888888888888888888888888888888888888888888888888", 602⟩ } .originalMismatch

-- wrong-report-byte-count
#guard refuses
  baseline
  { baselinePins with
    report := ⟨"sha256:2f8ffeaf43cedfd901cfbe544b3a1c73ca71c5984b1da68e233aeea80d122241", 743⟩ } .originalMismatch

-- aliased-request-report-digest
#guard refuses
  baseline
  { baselinePins with
    report := ⟨"sha256:bd9fb121ec35d50009e90012342c97e4e533e8df19ed14f4bc045a79ed919305", 742⟩ } .originalMismatch

-- stale-model-candidate
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/stale-model-candidate/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/stale-model-candidate/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/stale-model-candidate/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/stale-model-candidate/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/stale-model-candidate/report.json") }
  { baselinePins with
    request := ⟨"sha256:9f4a718efc357764aeac80b2aa40cef5574adc800270a171a3898a4fbbacae18", 551⟩
    model := ⟨"sha256:1488fc945a58a925fa1554c5b2af7031208e6c618de673d31a467e4cf53708aa", 602⟩
    law := ⟨"sha256:dce71b04ea9e0549f79cc175378784eda7cbaef12abdf4061c8e18d3e904c01f", 315⟩
    witness := ⟨"sha256:bea97ce15e009d0b5959cc8ce817c1c0c0897cf336842c1414ba1a53850f046f", 807⟩
    report := ⟨"sha256:8e9e867bb73089376d47295a8422d7cc2954f7794cba74d813fe3d0020998109", 742⟩ } .scopeMismatch

-- changed-law-domain
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/changed-law-domain/request.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/changed-law-domain/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/changed-law-domain/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/changed-law-domain/report.json") }
  { baselinePins with
    request := ⟨"sha256:1499ccf552773b74122916a87e4e0ed15ae8f7d2873da3ce27b413ec74285e0f", 551⟩
    law := ⟨"sha256:dd47bbad9bcd53b22535d76f6c35195fc604db1fb7859656e5c193e84f8e7498", 315⟩
    witness := ⟨"sha256:a02f57d68b9e54e57288332dd79b0ab5d91a03bb21138ca503acba2ee69cb405", 807⟩
    report := ⟨"sha256:0a4be6eeceb886a452597751ea838c815681bdb76c47c63b05203cb01e59d8ad", 742⟩ } .scopeMismatch

-- foreign-witness-law
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/foreign-witness-law/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/foreign-witness-law/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/foreign-witness-law/report.json") }
  { baselinePins with
    request := ⟨"sha256:a18a1ad9b5565298fab79020fd80c0b52eafb9c7e1803fdc464a9e91d69ad05e", 551⟩
    witness := ⟨"sha256:65e845a8425be32a2615466685a462596420bb6b71fd76587e0b8ee83a0a25bb", 806⟩
    report := ⟨"sha256:dc8fbd946fde7910b965e112e18149739fdeb954824193ac531e60d0593d2758", 742⟩ } .scopeMismatch

-- retargeted-report
#guard refuses
  { baseline with
    report := raw (include_str "../../fixtures/partitioned_dual/controls/retargeted-report/report.json") }
  { baselinePins with
    report := ⟨"sha256:ce80ba04e86265dbc850435f6c41e9de9a89ef6ef6c7843577940c001689996b", 740⟩ } .scopeMismatch

-- removed-second-cell
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/removed-second-cell/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/removed-second-cell/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/removed-second-cell/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/removed-second-cell/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/removed-second-cell/report.json") }
  { baselinePins with
    request := ⟨"sha256:102e6c099d94b775c0dd336af100835c08450214e0f583fd3a39a6a1857b68b0", 551⟩
    model := ⟨"sha256:2bdeb2b6ba7330eb479ed94220767b42beace2eeba32b56aef785f74e41688ce", 421⟩
    law := ⟨"sha256:7e9bb90bda8eb1ec166beedd77bc40900f797b78346defbd53469ee395c40a72", 315⟩
    witness := ⟨"sha256:359eab1f670de3b4ba88a4f40151b43bf0dbed4fc28c9251c3c5e4e4e890f7ad", 807⟩
    report := ⟨"sha256:260d67ef60e3fb251e5f31b4d19fa8a191b2962b783f29e5a2dcdc9bf9f86a56", 742⟩ } .invalidPartition

-- overlap-in-cover
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/overlap-in-cover/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/overlap-in-cover/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/overlap-in-cover/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/overlap-in-cover/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/overlap-in-cover/report.json") }
  { baselinePins with
    request := ⟨"sha256:2f0510893b54520cfff568ac9652c88da76139d2e7665f255aeb98a7716c1daa", 551⟩
    model := ⟨"sha256:c95865bdfb507bab11e3ef1ba23e1e6b781203d40e4f1649dba959716d627186", 602⟩
    law := ⟨"sha256:de6edddd8b32888d893171b95cd08df8ee4746e63a10108e09cd7ce008aef0a8", 315⟩
    witness := ⟨"sha256:a7066f10715061acf9cc9560c5846ab2e306035b9978fd4da57f042b36914fd6", 807⟩
    report := ⟨"sha256:f929c8c910fbb047449d110e9d952cae9a4d50b79bca663fbe8c1f604013b0ea", 742⟩ } .invalidPartition

-- gap-in-cover
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/gap-in-cover/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/gap-in-cover/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/gap-in-cover/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/gap-in-cover/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/gap-in-cover/report.json") }
  { baselinePins with
    request := ⟨"sha256:6ee0206d76c4a2be6cad322da916e0c398545e5d62a59554e1d995eed28718d7", 551⟩
    model := ⟨"sha256:426e70523e75474f08cb9f551e0ba64ecb93e27f4efce51d76e54b673b184528", 602⟩
    law := ⟨"sha256:15c57a68116fac111b9c4103b0c0545cafd0efd1a0793bf2bc8b40a0a0a55c6b", 315⟩
    witness := ⟨"sha256:0d293040405488229b717e17f85f28b689cbb6ae4147a2222d7b305ef35eb6a3", 807⟩
    report := ⟨"sha256:39d3393222a7035fa48944b4846acdc5a5658035c7a7cc6422a44bfb7cd416e6", 742⟩ } .invalidPartition

-- swapped-cells
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/swapped-cells/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/swapped-cells/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/swapped-cells/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/swapped-cells/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/swapped-cells/report.json") }
  { baselinePins with
    request := ⟨"sha256:bb532d55df7f9e1f95b55450c954afa3bcbd297d8d1e0ac757a434865b70dd40", 551⟩
    model := ⟨"sha256:0b626d76183a7c02e92a555d87c3e5969bb306b50594d1a0197d4aebf0f5afd5", 602⟩
    law := ⟨"sha256:c0ac2f251ca1ec8e6b5c8f0cc7bca14af9c58a0b60fad71c78baedb39dec21f1", 315⟩
    witness := ⟨"sha256:aa25a73ec87798a6fece265d5b2aada62c32eb2c9c84397553826595f87172bb", 807⟩
    report := ⟨"sha256:91964feea32431269b23a93406053e6281c1edc798c16e54938497aa1c16d42d", 742⟩ } .invalidPartition

-- disagreeing-seam
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/disagreeing-seam/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/disagreeing-seam/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/disagreeing-seam/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/disagreeing-seam/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/disagreeing-seam/report.json") }
  { baselinePins with
    request := ⟨"sha256:88f82547572a6c73f6fd4b47ff7cd44313195ca17a3fbcd7c6463753b02376ec", 551⟩
    model := ⟨"sha256:92fba72f2bdcb06b5530e1d5ad3e64338c51b747ac9156d600d09c239faaf7dd", 602⟩
    law := ⟨"sha256:f957e82ca461c7676c318b7bd3d556185252f20538501ebd307a7230a97a0c76", 315⟩
    witness := ⟨"sha256:2330cf32e9781e34c751151bbd2a4d32f3e79e2aaa397fc416ba24759b3117c4", 807⟩
    report := ⟨"sha256:cc2b6902af68bc44b11fe07296906f4ad2c0e6ce32bffba5d04e16f64a153a0f", 742⟩ } .invalidPartition

-- reused-cell-source
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/reused-cell-source/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/reused-cell-source/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/reused-cell-source/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/reused-cell-source/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/reused-cell-source/report.json") }
  { baselinePins with
    request := ⟨"sha256:03ab50c18e57bd4a71e596de797617d7509f4e65bef1c064f1ca2e6631b8d649", 551⟩
    model := ⟨"sha256:87bc0be41dd928cc35afc58bfc6379c55b1268a141f51cba5f40bd08b9a7d424", 602⟩
    law := ⟨"sha256:0412c778040fcff45c1f2e97e2a05b6fb1cd73fe2f8f36e2d9df4a557122bfb3", 315⟩
    witness := ⟨"sha256:eacc678c732be4a4783092c8091a0ea1037a59aaad3477e44499dabb6daac67c", 807⟩
    report := ⟨"sha256:39e052f408958fb8adb86c86e7d723ca91bf2e67b5be84b837a108821a1627de", 742⟩ } .invalidPartition

-- interior-dual-violation
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/interior-dual-violation/request.json")
    model := raw (include_str "../../fixtures/partitioned_dual/controls/interior-dual-violation/model.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/interior-dual-violation/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/interior-dual-violation/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/interior-dual-violation/report.json") }
  { baselinePins with
    request := ⟨"sha256:dba60b5f4522e09b9b8c76545636f7163d9f521a9ab566e391be7e69e14acc36", 551⟩
    model := ⟨"sha256:36cac6cb5c3bd72e962a453f3f549a383b1ef38231c63260015012692b33caf6", 421⟩
    law := ⟨"sha256:5e37bf5113750047efe8184ba43db2b9e99609bef8478795c60540af66096154", 315⟩
    witness := ⟨"sha256:e2facac3bfbe4617d36474a20a0f9b078acbe06cd0be3fe6a88f5dbeff4fba08", 807⟩
    report := ⟨"sha256:1fab583657abe937e41246f9d8bcb02273fc075d67ec711e0503e5b1687423a1", 739⟩ } .invalidDual

-- negative-numerical-radius
#guard refuses
  { baseline with
    report := raw (include_str "../../fixtures/partitioned_dual/controls/negative-numerical-radius/report.json") }
  { baselinePins with
    report := ⟨"sha256:4dee195407fca0543de3ba8fe5cd45bf1473a6eeb4ca4152fcadc6534c33a6fe", 743⟩ } .invalidDual

-- wrong-seam-cell
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-seam-cell/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-seam-cell/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-seam-cell/report.json") }
  { baselinePins with
    request := ⟨"sha256:209a8add78524ffdb1b1205202355984c1b742224375ddd93c99f81a34da92a1", 551⟩
    witness := ⟨"sha256:c577e49c1fee3a20f4cde7aa3d98ab26a433bfc8aa704767aead5da76595b4bf", 551⟩
    report := ⟨"sha256:84d59da49ade2a793266bacb7e8e2aeaf1fa06b39d4e948e9e18508168722707", 742⟩ } .invalidWitness

-- duplicate-atom-source
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/duplicate-atom-source/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/duplicate-atom-source/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/duplicate-atom-source/report.json") }
  { baselinePins with
    request := ⟨"sha256:4903b59e2b51d1bf62066338bec49383c90bea1cca975942a279cec258c0b56c", 551⟩
    witness := ⟨"sha256:c60fbca1042656be626f80dd35f810b0e949680fb97750598503cc9f46b5fae7", 807⟩
    report := ⟨"sha256:d293aab5d636fbd4552dd179741a3b20450d441c6ee8f9380da1898b6129f05b", 742⟩ } .invalidWitness

-- wrong-atom-value
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-atom-value/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-atom-value/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-atom-value/report.json") }
  { baselinePins with
    request := ⟨"sha256:f8900e6c920da59243a6a4a9bb91f90c31bf8ec0b4295cff2787c8a8f52f9cb5", 551⟩
    witness := ⟨"sha256:5d2beb575a929dd935eb9a3a7ae32a1458096d503c408e73c2edd127476aab2b", 807⟩
    report := ⟨"sha256:f658c5f942b8e03295ab69fae2022a81f09b83dd3c5a27e1ac23792d752230af", 742⟩ } .invalidWitness

-- support-outside-domain
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/support-outside-domain/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/support-outside-domain/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/support-outside-domain/report.json") }
  { baselinePins with
    request := ⟨"sha256:511b7be06e55cf9389560b72cf07cdc1d49adf50dcadd8962e93fd68e0ce0925", 551⟩
    witness := ⟨"sha256:6f4d8c97f88d92ec81464c7ec1a89d0d0d8fa2e0d6dd6d45a552f8445045fa1c", 807⟩
    report := ⟨"sha256:652c094f216c6ac96a5771db457ed0f8cba2b9c53dd220cf0fbdd40cc6d3f104", 742⟩ } .invalidWitness

-- negative-weight
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/negative-weight/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/negative-weight/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/negative-weight/report.json") }
  { baselinePins with
    request := ⟨"sha256:bb6ac61d4c7691c9d0378c98928b12855e49ce3c520d2030ec129775880043df", 551⟩
    witness := ⟨"sha256:6f4e321defcd42839e547a3ef2aea7f249b94b0a7c8c8d40fb2a2d6fd544f71e", 808⟩
    report := ⟨"sha256:cf2dd457d9f98d4f70f8e9be123ed1f4c767600a4e545b6fa8723b5beef023d6", 742⟩ } .invalidWitness

-- wrong-weight-total
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-weight-total/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-weight-total/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-weight-total/report.json") }
  { baselinePins with
    request := ⟨"sha256:e6c2c53e89675c1503c33430c54debc4b2b87d11e2c4e7d50a2ee3430dcf3100", 551⟩
    witness := ⟨"sha256:75e3588fde72df5869ef565fae6b8d8f3e7ec32a7a8257fdfb44d8a3553c62ac", 807⟩
    report := ⟨"sha256:5cb1a77089142f4821b05d5aadabe747d4928c622a51855378e021ede38d1300", 742⟩ } .invalidWitness

-- wrong-fixed-moment
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-fixed-moment/request.json")
    law := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-fixed-moment/law.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-fixed-moment/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/wrong-fixed-moment/report.json") }
  { baselinePins with
    request := ⟨"sha256:a4491fe00fbdc609e07cf4bcb4f0050055095355965de487207da431f18420fc", 551⟩
    law := ⟨"sha256:a506a3ab5f991dd121c26034f97631833bac0dfad3ad8ae2fd35b06fc3265e63", 315⟩
    witness := ⟨"sha256:d57c4f01a2da663f7c423c70710a210522d994daab1da4292ff52d795524e464", 807⟩
    report := ⟨"sha256:df24f150ec087979878fd5a51b21ffb5f03ee4d27ec4843c660b8ef0221a414f", 742⟩ } .invalidWitness

-- fabricated-gap
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/fabricated-gap/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/fabricated-gap/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/fabricated-gap/report.json") }
  { baselinePins with
    request := ⟨"sha256:2164bea54b2d20b1630e07c0ad06ba201bd2a09c4317ca07eb147c293467d2ea", 551⟩
    witness := ⟨"sha256:58a01076440baa9ba8fb53e2f80804d8c137720242a3836d98254b5eb0c92394", 551⟩
    report := ⟨"sha256:4fac8c393596a349d34ffbd542e1f15bf80633dad645635e0d989e5627d87ffa", 742⟩ } .invalidWitness

-- omitted-numeric-expansion
#guard refuses
  { baseline with
    report := raw (include_str "../../fixtures/partitioned_dual/controls/omitted-numeric-expansion/report.json") }
  { baselinePins with
    report := ⟨"sha256:7140fb0fa22810e75c1175044f5824e9fe7ba08db822dabac54d765d28c572b6", 740⟩ } .projectionMismatch

-- reported-zero-gap-for-seam
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/reported-zero-gap-for-seam/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/reported-zero-gap-for-seam/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/reported-zero-gap-for-seam/report.json") }
  { baselinePins with
    request := ⟨"sha256:a3fca091c208f0e04f96df0a09825b92ad3dd8c41025e3cbf520ff4a3ff0f17e", 551⟩
    witness := ⟨"sha256:34bc6c4434ab3541984f12190ba3e9a123ba96da07285c0b04425f02888c8ae5", 551⟩
    report := ⟨"sha256:72105320ff2881c5db8cad0cacf55530ed313fd8aa9bfe743e8f05dc754797ba", 742⟩ } .projectionMismatch

-- excess-expanded-bound
#guard refuses
  { baseline with
    report := raw (include_str "../../fixtures/partitioned_dual/controls/excess-expanded-bound/report.json") }
  { baselinePins with
    report := ⟨"sha256:d21cf9d5ca57560cb1fafb4686540b97729f67246af44fd73fbf77d9071e4b8c", 740⟩ } .ceilingExceeded

-- excess-attainment-gap
#guard refuses
  { baseline with
    request := raw (include_str "../../fixtures/partitioned_dual/controls/excess-attainment-gap/request.json")
    witness := raw (include_str "../../fixtures/partitioned_dual/controls/excess-attainment-gap/witness.json")
    report := raw (include_str "../../fixtures/partitioned_dual/controls/excess-attainment-gap/report.json") }
  { baselinePins with
    request := ⟨"sha256:401e098ad272029ece77a668bc91b2d0582d7d2713faa386c86b025926d1a36a", 551⟩
    witness := ⟨"sha256:34bc6c4434ab3541984f12190ba3e9a123ba96da07285c0b04425f02888c8ae5", 551⟩
    report := ⟨"sha256:6f1f0af7b6400408ce5b344774010b76195d730d1a5eca1a3f0c2ec22e6fa5bc", 742⟩ } .ceilingExceeded

theorem interior_dual_failure_has_nonnegative_endpoints :
    (0 : ℚ) ≤ 0 ^ 2 - 0 ∧ (0 : ℚ) ≤ 1 ^ 2 - 1 ∧
    (1 / 2 : ℚ) ^ 2 - 1 / 2 < 0 := by norm_num

#print axioms interior_dual_failure_has_nonnegative_endpoints

end GeoLean.PartitionedDualControlFixture
