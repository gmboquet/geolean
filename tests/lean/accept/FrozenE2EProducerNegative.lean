import GeoLean.Foundation.FrozenE2EProducer

namespace GeoLean.FrozenE2EProducerNegativeFixture

open GeoLean.Foundation.FrozenE2EProducer

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def selected : Selection where
  request := "sha256:f22ccaa77ef7491d39baade27635d6b92b33eaa785045db04c28e32aac41153c"
  raw := ⟨"sha256:55fbb62d6e6984104f059f630c638113c395c65f46d7c358e851bfc26d3e2f94",
    "sha256:61f5255766782ad70fea775cd0c8b407b20abd11485affa55423d90eef659ea1",
    "sha256:529a43271ea0dc39b54d1ebd013a0d2ed9c5d0d123e2207681bc27d6bba8f732",
    "sha256:9ae773cddbb9eaccc25cbd8c980ea7bc4642d0c05627ebfd3254f7e21fdd8bf6",
    "sha256:5ea337c872656a9f4ac55af71b7f074599e3fe519695ca661ec5c20a7dc5fa4c"⟩
  semantic := ⟨"sha256:a47381f41b28bef56a348b06b0ca2858ddc4f775b9aaad309b8c4ef979f8a506",
    "sha256:7628e6bd981d2a7c845d638d704079462277c8f069cb14fd6af0ebcf153ebde3",
    "sha256:d4282b6d7e979c19410371ffa375ab080a1009ef6f640a73fcb0c5b9f9c957e8",
    "sha256:94bebbc469962626f114dd8814d211e908bd46bf7fab192af0be2fa3b71904ac",
    "sha256:e591a91e546b1cc3ad26fe1d2d93514e0aedc4741e93f89e1c27243b75909bef"⟩
  caseIdentity := "W51-E2E01-CONTROLLED-BERNOULLI"
  seed := "w51-e2e01-bernoulli-seed-a"
  producer := ⟨⟨"scicert.evidence.pilot_statistical_producers.execute_statistical_producer", "ordered-raw-sample-likelihood-product/v1", "w51-e2e01-sequential-exact-product/v1", ["raw-observation-sequence", "left-to-right-exact-product"], "scicert-w51-statistical-producer-output/0.1"⟩,
    ⟨"scicert.evidence.pilot_statistical_producers", "sha256:860dd44078604d54bfaff0315a625f405bd078a7938bcc174ab244ccf341eb11", "statistical-producer-ordered-product-independent-line/v1", "deterministic-python-exact-rational-in-process/v1", ⟨"CPython", "3.13.0", 3, 13, 0, "cpython-313"⟩⟩,
    "sha256:9a47c052085b9b50e3badced2f0d322024f13edcdc115f3348dbdc12925053e1"⟩
  reference := ⟨⟨"scicert.evidence.pilot_statistical_producers.execute_statistical_reference", "analytical-sufficient-statistic-likelihood/v1", "w51-e2e01-independent-binomial-power/v1", ["raw-observation-sufficient-statistic", "independent-binomial-exponentiation"], "scicert-w51-statistical-reference-output/0.1"⟩,
    ⟨"scicert.evidence.pilot_statistical_producers", "sha256:860dd44078604d54bfaff0315a625f405bd078a7938bcc174ab244ccf341eb11", "statistical-reference-sufficient-statistic-independent-line/v1", "deterministic-python-exact-rational-in-process/v1", ⟨"CPython", "3.13.0", 3, 13, 0, "cpython-313"⟩⟩,
    "sha256:39d875ff89428176d370bcf48673b02b2c7156533a3bdc0b85903e6fe52fc589"⟩
  protectedConfirmation := "sha256:6e5c296bce8cbcdd3153562c8feb46d923fe57c509d903f4525acd083452b15a"

private def originals : Documents where
  request := ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/request-changed-argv.json"),
    "sha256:f22ccaa77ef7491d39baade27635d6b92b33eaa785045db04c28e32aac41153c"⟩
  base := ⟨⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/base-source.json"),
    "sha256:55fbb62d6e6984104f059f630c638113c395c65f46d7c358e851bfc26d3e2f94"⟩,
    ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/base-seed_stream.json"),
    "sha256:61f5255766782ad70fea775cd0c8b407b20abd11485affa55423d90eef659ea1"⟩,
    ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/base-samples.json"),
    "sha256:529a43271ea0dc39b54d1ebd013a0d2ed9c5d0d123e2207681bc27d6bba8f732"⟩,
    ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/base-producer_output-changed-argv.json"),
    "sha256:9ae773cddbb9eaccc25cbd8c980ea7bc4642d0c05627ebfd3254f7e21fdd8bf6"⟩,
    ⟨raw (include_str "../../../release/formal-handoffs/GL-W51-E2E01/fixtures/base-reference_output.json"),
    "sha256:5ea337c872656a9f4ac55af71b7f074599e3fe519695ca661ec5c20a7dc5fa4c"⟩⟩

private inductive Outcome where
  | applicable (successes failures : Nat) (producer reference : ℚ)
  | refused (reason : Failure)
  deriving DecidableEq

private def received : Outcome :=
  match check selected originals {bytes := 16384, depth := 24, nodes := 4096, stringChars := 4096} with
  | .ok result => .applicable result.claim.successCount result.claim.failureCount
      result.claim.sequentialLikelihood result.claim.sufficientLikelihood
  | .error reason => .refused reason

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem rejects_substituted_stream_argument :
    received = .refused .producerCommandMismatch := by
  decide +kernel

#print axioms rejects_substituted_stream_argument

end GeoLean.FrozenE2EProducerNegativeFixture
