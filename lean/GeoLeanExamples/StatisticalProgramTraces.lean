import GeoLean.Statistics.StatisticalProgramReplay

/-! Typed projections shared by the exact statistical program reference cases. -/
namespace GeoLeanExamples.StatisticalProgramTraces

open GeoLean.General (SourceIndex)
open GeoLean.Statistics GeoLean.Statistics.StatisticalProgram
open GeoLean.Statistics.StatisticalProgramReplay
open GeoLean.Statistics.JointProxyInference (Band)

def candidateOriginal : SourceIndex :=
  ⟨"sha256:4301ff1c4338f0b5299ab4ed53094c546fca8b6e4d14f8203dfcc019cb65c421", 87⟩
def estimandOriginal : SourceIndex :=
  ⟨"sha256:f0b1ed349efcbcbf450b5480fb5deac612dcae008d90cc42b3d91d6996a0bece", 82⟩
def methodOriginal : SourceIndex :=
  ⟨"sha256:8a0fd52020798d7e5084afe07dea0ec64594aec6c243bf2ccc5490ef449c43ff", 71⟩
def jointOriginal : SourceIndex :=
  ⟨"sha256:1f4f4f52407a9298ea12442c5f205b186241427d886dcc88acf25c24f0fa5859", 202⟩
def fitting : SourceIndex :=
  ⟨"sha256:48a27a6719e35bac36a06f2fe30505d944efd2f7c359e23f6a9ada1e588d1467", 58⟩
def calibration : SourceIndex :=
  ⟨"sha256:b4eae5dd224687774fad081d3e91e5ff892e50239769acb31c171399c01b899e", 62⟩
def heldOut : SourceIndex :=
  ⟨"sha256:789a522d270615a5d889c46f24f4c0468c05279e6dd01d563c1d5e515d75acaa", 59⟩
def streamOrigin : SourceIndex :=
  ⟨"sha256:09f14b6002fa6ad5ce041d0a46fd2be27325872bc8273554ab27c46fa02ec037", 77⟩
def generatorOriginal : SourceIndex :=
  ⟨"sha256:2603d42b08a2878474b626364f50f60c65ff76f8d607c8075627592b126881a6", 76⟩
def initialState : SourceIndex :=
  ⟨"sha256:a7c3e7f660d5066fb4bd322ee5d0ef6f39c6b0e5aef91bb3a9e6e814abb29190", 52⟩
def afterState : SourceIndex :=
  ⟨"sha256:20b38a16309a40a1de9ee1e01b00ed3bdc95bd27a17f0e84e0c3ff2c944dc595", 63⟩
def drawOriginal : SourceIndex :=
  ⟨"sha256:e9c948f287b91ba2b5c38e5ac06bff670baf8bc7f454662e4bc3f095f61d0703", 190⟩
def streamA : SourceIndex :=
  ⟨"sha256:f5b2f6d68f15b541cf4b0826bc354f6518b13c1a5cd827ad3cb3d644418afa13", 378⟩
def streamB : SourceIndex :=
  ⟨"sha256:bb05b3e506f8c175bbd3569b8b309aad73d90a597d992a691ddeacac48fb68b3", 378⟩
def slotOne : SourceIndex :=
  ⟨"sha256:88d9fdb93c6a67c12052065f82740840d28d9273be76ba83f13c57189455d7dd", 351⟩
def slotTwo : SourceIndex :=
  ⟨"sha256:e6ba27a288fbeaf50e10a1ce9401ab63f0ab21730fb899b069a3e895c6e37458", 351⟩
def slotThree : SourceIndex :=
  ⟨"sha256:49b21e7cbc2e2619af4c6fe07f939e6743ac8bb48e6157026b07962563cc638c", 351⟩
def captureOne : SourceIndex :=
  ⟨"sha256:a445c5b02e29231a8c853044822dbd10c1b4904e55a66c7d8e3acda08022747f", 408⟩
def captureTwo : SourceIndex :=
  ⟨"sha256:2475e835c283607fbcd6df37906ca11913be091392fd3ebab849256ce003f452", 225⟩
def captureThree : SourceIndex :=
  ⟨"sha256:41e3d3c8a760349e9cc4c2515975efbca0564092329eebd81dafaf3389d96e22", 408⟩
def fixedRule : SourceIndex :=
  ⟨"sha256:715dbe2076c4f30e184d947bc684d820b8decfce906785ad9f038aa470a77cb5", 55⟩
def filtrationOriginal : SourceIndex :=
  ⟨"sha256:a4ab956b6cd7d71a3f3d84734ef5fda1057c9480c43d3fdac03a360d309c1f6c", 93⟩
def registeredRule : SourceIndex :=
  ⟨"sha256:852417e035dff1b2e8d5774be13b01b8e301bf0fa1bc03b10072fd1c8a2539a0", 187⟩
def timingWarrant : SourceIndex :=
  ⟨"sha256:c8902e9bc89da89772300906387e179daa022fe37256097592bd6f6092cb12d3", 273⟩
def fixedProgram : SourceIndex :=
  ⟨"sha256:74f60df978fdc6c44a32cfeefba4276956e4e891611344e55da342805fbe8e52", 616⟩
def stoppedProgram : SourceIndex :=
  ⟨"sha256:b728663675ff6d318498a3be8133eb79d4e627cf75b88cde8b9f20025230c57c", 855⟩
def fixedTraceOriginal : SourceIndex :=
  ⟨"sha256:342e39a1a86e68d2232e9fd969c23b815dabcf1806dce228f38ed5c979f3e042", 4271⟩
def stoppedTraceOriginal : SourceIndex :=
  ⟨"sha256:39ab43362091d83f57eb7f9d233f445367622793576dd928afa47ff4e8b414dd", 3992⟩
def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
def leftOriginal : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩
def rightOriginal : SourceIndex :=
  ⟨"sha256:dd5bf19ac6413d994e9683cfe11e4f323439de9cb93c98c113e4ca1816300e7b", 37⟩
def leftWarrant : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩
def rightWarrant : SourceIndex :=
  ⟨"sha256:528e313c9a0730c67f23685d3c7297d90bea4dbd32559b8deaef5ed063c8bb7f", 72⟩

def fallback : Band := ⟨0, 1⟩
def firstSlot : Slot := ⟨slotOne, streamA, 0, heldOut, 1 / 4, fallback⟩
def secondSlot : Slot := ⟨slotTwo, streamB, 0, heldOut, 1 / 2, fallback⟩
def thirdSlot : Slot := ⟨slotThree, streamA, 0, heldOut, 1 / 4, fallback⟩

def scope (program : SourceIndex) (kind : TargetKind) : Scope :=
  ⟨program, candidateOriginal, lawOriginal, estimandOriginal, methodOriginal, kind,
    .difference ⟨0, 0, 0, 0, 0, 0, 0⟩⟩

def declaration (originals : Scope) (stopping : Stopping) : Declaration :=
  ⟨originals, ⟨[fitting], [calibration], [heldOut]⟩, .joint jointOriginal, stopping, 1,
    [⟨streamA, streamOrigin, generatorOriginal, initialState⟩,
      ⟨streamB, streamOrigin, generatorOriginal, initialState⟩],
    [firstSlot, secondSlot, thirdSlot]⟩

def fixedDeclaration := declaration (scope fixedProgram .ensembleMean) (.fixed fixedRule)
def stoppedDeclaration := declaration (scope stoppedProgram .sequentialEvaluation)
  (.registered filtrationOriginal registeredRule timingWarrant)

def firstRow : Row :=
  ⟨firstSlot, streamOrigin, generatorOriginal,
    .completed ⟨captureOne, 10, 11, initialState, some afterState, some drawOriginal⟩ ⟨1 / 20, 19 / 20⟩⟩

def failedRow : Row :=
  ⟨secondSlot, streamOrigin, generatorOriginal,
    .failed ⟨captureTwo, 12, 13, initialState, none, none⟩ .numerical⟩

def lastFixedRow : Row :=
  ⟨thirdSlot, streamOrigin, generatorOriginal,
    .completed ⟨captureThree, 14, 15, initialState, some afterState, some drawOriginal⟩ ⟨0, 9 / 10⟩⟩

def lastPendingRow : Row := ⟨thirdSlot, streamOrigin, generatorOriginal, .pending⟩

def fixedTrace : Trace :=
  ⟨fixedDeclaration.originals, fixedDeclaration.stopping, 3, 20, some slotOne,
    [firstRow, failedRow, lastFixedRow]⟩

def stoppedTrace : Trace :=
  ⟨stoppedDeclaration.originals, stoppedDeclaration.stopping, 2, 14, some slotOne,
    [firstRow, failedRow, lastPendingRow]⟩

def leftMarginal : DependentRiskSource.Marginal := ⟨leftOriginal, leftWarrant, 1 / 20⟩
def rightMarginal : DependentRiskSource.Marginal := ⟨rightOriginal, rightWarrant, 1 / 10⟩
def risk : DependentRiskSource.Declaration :=
  ⟨lawOriginal, [leftOriginal, leftOriginal, rightOriginal], [leftMarginal, rightMarginal], 3 / 20⟩

def fixedRequest : Request := ⟨fixedDeclaration, fixedTraceOriginal, risk⟩
def stoppedRequest : Request := ⟨stoppedDeclaration, stoppedTraceOriginal, risk⟩
def fixedReport : Report := ⟨fixedTraceOriginal, ⟨1 / 80, 77 / 80⟩, 3, 3 / 20⟩
def stoppedReport : Report := ⟨stoppedTraceOriginal, ⟨1 / 80, 79 / 80⟩, 3, 3 / 20⟩

end GeoLeanExamples.StatisticalProgramTraces
