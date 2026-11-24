import GeoLean.General.AuthorityEffects

namespace GeoLean.PilotPurposeScopeFixture

open GeoLean.General

private def requestPin : SourceIndex :=
  ⟨"sha256:904d435011145ad79fda55caf4a532cf4a578a5aacfdd6ff9dc25204271f08df", 41⟩
private def modelPin : SourceIndex :=
  ⟨"sha256:ab4d7ea42f937ae28f66fc0c2b0ba171b7e3286381f8116142ee0d072fc2ecd3", 24⟩
private def worldPin : SourceIndex :=
  ⟨"sha256:f97880f7dfb89ede937bd07c31c175b0c00994eb29f80320536fdcbcd2dd6e4d", 24⟩
private def lawPin : SourceIndex :=
  ⟨"sha256:2bd83a0a095c3188dcc95447a6787610e458f05a1004682256b83dc82562ef68", 22⟩
private def conditioningPin : SourceIndex :=
  ⟨"sha256:8de12c883ce89f2ecfa5a9abbedeb11a90ff0448d0b7af1973f56c7158f847f4", 31⟩
private def unitPin : SourceIndex :=
  ⟨"sha256:005e35a93b066388455565389878dad8150507234c62d8aece8d192fbcaded31", 30⟩
private def basinPin : SourceIndex :=
  ⟨"sha256:41fb89cb34294cd4d7ca4589e1fd1d00def9e80084e6cf13a8f53c45d9d2ff3c", 24⟩
private def regimePin : SourceIndex :=
  ⟨"sha256:a1fcac709b312692b0c50f29b5c1b4b6aa69872dfea2a4b948971bab6d4ca77b", 25⟩
private def closurePin : SourceIndex :=
  ⟨"sha256:74b2b29c453b8ef8b833f5d94414634af419f0e268c3799fb807bdb554c653d6", 26⟩
private def premisePin : SourceIndex :=
  ⟨"sha256:fe42fb5549dab3818ca3eb44fd9e5c1abeb91d97f52d520f037bc5b29bfb2f1f", 33⟩
private def horizonPin : SourceIndex :=
  ⟨"sha256:a099c763f744b796eec588de5e29a97c8adbcac77c2a49d6d3916cf1a5e981ba", 26⟩
private def targetPin : SourceIndex :=
  ⟨"sha256:2e7a5818d26567b96524f1d2f2d524f26dc3f7cd6e62e1cb643685264c52e80f", 25⟩
private def resolvedTargetPin : SourceIndex :=
  ⟨"sha256:ecebfdfefc5d1b7aec5092a34848523d05380f2b9de09e060d39ae74e707960f", 39⟩
private def endpointPin : SourceIndex :=
  ⟨"sha256:e2ffc86e22a076a731dee0778c9401da4a7588ffd8c32192e6936edf4796e2f7", 39⟩
private def habEndpointPin : SourceIndex :=
  ⟨"sha256:941f41803ddd8683b197ab122ab8908d278a7661ff6f9d38c89cce215ffe6e27", 43⟩
private def archivePin : SourceIndex :=
  ⟨"sha256:f3ad97ef7983419e92e397eb84b9fc1c052a4dc7080f3cf32c0aa075b15b9575", 40⟩
private def issuePin : SourceIndex :=
  ⟨"sha256:65f2ee54fcb491ab7a8bd212444cd4fa3f64573e36d377dcf2ef704dafd5293a", 33⟩
private def inputPin : SourceIndex :=
  ⟨"sha256:d8980c40f89db136e380507d7bab7aeed69ef7971589013c04f3ee66717ea61f", 36⟩
private def boundaryPin : SourceIndex :=
  ⟨"sha256:206949fc7461c3e6382245896bffe657fd78de3bd9abe6ef34aa7e6dccc5a014", 37⟩
private def availabilityPin : SourceIndex :=
  ⟨"sha256:5352963fbaaab844aad9aa48707b08ea1a91dfce919e173609aa14325e7b4831", 38⟩
private def clockPin : SourceIndex :=
  ⟨"sha256:9186547ad469180162a03891197a90cbbcaab5579fd571a97a34ebcdd4f8275b", 38⟩
private def interventionPin : SourceIndex :=
  ⟨"sha256:bebbad8afead9c47f2bd75068cf84e95d1d57a3cd536b260ef7ee8294b801d7e", 42⟩
private def designPin : SourceIndex :=
  ⟨"sha256:4ab57ce4c24e988233c434faf88670ae780c0f45906fb22fcad1f2fc0ad54786", 36⟩
private def inventoryPin : SourceIndex :=
  ⟨"sha256:c7add677820a312b0f02533999ea72a84c1b74fdb6788675408c8438bbda544e", 37⟩
private def constraintsPin : SourceIndex :=
  ⟨"sha256:6507e8ac5144ee1491e644b38847fa8a2d5d553de6f38f752ea5f79c66f20db1", 39⟩
private def decisionPin : SourceIndex :=
  ⟨"sha256:4c146db261359b1a0b39a920c0c1c61ef9cc56e425ec9f8c6402f1fbc893eb40", 35⟩
private def reviewPin : SourceIndex :=
  ⟨"sha256:22baf92640bfe7bff8e3ddf242e73ec2ea3661811c27f7d1657272127c84b18c", 34⟩

private def scientificScope : ScientificTransportScope :=
  ⟨unitPin, GeoLean.length, modelPin, lawPin, worldPin, conditioningPin,
    ⟨targetPin, .empirical, false, [premisePin]⟩⟩

private def caseScope (process : PilotProcess) (family : PilotMethodFamily)
    (purpose : PilotUsePurpose) : PilotUseScope :=
  ⟨requestPin, process, purpose, ⟨family, regimePin, basinPin, [closurePin], [premisePin]⟩,
    scientificScope, ⟨1 / 10, 1 / 5⟩, horizonPin, targetPin, endpointPin⟩

private def reconstruction : PilotUsePurpose := .reconstruction archivePin
private def forward : PilotUsePurpose := .forecast issuePin [inputPin, boundaryPin] availabilityPin
private def change : PilotUsePurpose := .counterfactual interventionPin designPin
private def resource : PilotUsePurpose := .resourceEstimate inventoryPin constraintsPin
private def operational : PilotUsePurpose := .operationalDecision decisionPin reviewPin

private def strata := caseScope .stratigraphicHistory .geophysical reconstruction
private def flooding := caseScope .floodInundation .freeSurfaceConservation forward
private def carbon := caseScope .carbonCycle .biogeochemistry reconstruction
private def oil := caseScope .oilExtraction .multiphaseFlow resource
private def minerals := caseScope .mineralExtraction .mechanicsFractureExcavation operational
private def wildfire := caseScope .wildfire .combustionFront forward
private def hab := {caseScope .harmfulAlgalBloom .speciesToxinEcology forward with endpoint := habEndpointPin}
private def river := caseScope .riverFormation .morphodynamics change
private def reservoir := caseScope .reservoirFormation .petroleumFormation reconstruction

private def forcing : ClockedMilestone .inputAvailability := ⟨inputPin, clockPin, 1⟩
private def boundary : ClockedMilestone .inputAvailability := ⟨boundaryPin, clockPin, 3⟩

private def forecast : PilotForecastTiming :=
  ⟨⟨issuePin, clockPin, 3⟩, [forcing, boundary], ⟨availabilityPin, clockPin, 5⟩⟩

private def evidence (selected : PilotUseScope) (time : Option PilotForecastTiming) : PilotUseEvidence :=
  ⟨selected, selected.endpoint, time⟩

private def fittedSignal (world : Nat) : Nat := if world < 2 then 5 else 8
private def models : FiniteTarget Nat ℚ :=
  ⟨targetPin, [0, 1, 2], [fun world => fittedSignal world == 5], fun world => if world = 0 then 4 else 6⟩

private def cases : List (PilotUseScope × Option PilotForecastTiming) :=
  [(strata, none), (flooding, some forecast), (carbon, none), (oil, none), (minerals, none),
    (wildfire, some forecast), (hab, some forecast), (river, none), (reservoir, none)]

private def setClaim : PilotTargetClaim := .identifiedSet [4, 6]

theorem synthetic_nine_process_cases_preserve_exact_use :
    cases.length = 9 ∧ cases.all (fun (scope, timing) =>
      scope.check (evidence scope timing) models setClaim) = true := by decide +kernel

theorem equivalent_geological_models_retain_both_values :
    fittedSignal 0 = fittedSignal 1 ∧ models.admittedStates = [0, 1] ∧
      models.admittedStates ≠ [] ∧ ∀ value, value ∈ ([4, 6] : List ℚ) ↔
        ∃ world ∈ models.admittedStates, models.output world = value := by
  have checked : strata.check (evidence strata none) models setClaim = true := by decide +kernel
  exact ⟨rfl, by decide +kernel, PilotUseScope.check_identified_set checked⟩

private def resolvedScope : PilotUseScope := {strata with target := resolvedTargetPin}
private def resolvedModels : FiniteTarget Nat ℚ :=
  {models with
    source := resolvedTargetPin
    assumptions := models.assumptions ++ [fun world => world == 0]}

theorem separately_selected_disambiguation_realizes_point :
    resolvedScope.check (evidence resolvedScope none) resolvedModels (.identifiedPoint 4) = true ∧
      (∃ world ∈ resolvedModels.admittedStates, resolvedModels.output world = 4) ∧
      ∀ world ∈ resolvedModels.admittedStates, resolvedModels.output world = 4 := by
  have checked : resolvedScope.check (evidence resolvedScope none) resolvedModels
      (.identifiedPoint 4) = true := by decide +kernel
  exact ⟨checked, PilotUseScope.check_identified_point checked⟩

theorem counterfactual_proof_preserves_exact_empirical_scope :
    (evidence river none).scope = river ∧ (evidence river none).endpoint = river.endpoint ∧
      models.source = river.target ∧ river.science.authority.Valid ∧
      river.science.authority.unconditionalPhysical = false := by
  have checked : river.check (evidence river none) models setClaim = true := by decide +kernel
  exact PilotUseScope.check_preserves_scope checked

theorem wildfire_forecast_retains_preissue_inputs :
    ∃ timing, (evidence wildfire (some forecast)).forecast = some timing ∧
      timing.inputs.map (·.source) = [inputPin, boundaryPin] ∧
      timing.issue.coordinate < timing.target.coordinate ∧
      ∀ input ∈ timing.inputs, ForecastChronologyAdmissible timing.issue input timing.target := by
  have checked : wildfire.check (evidence wildfire (some forecast)) models setClaim = true := by decide +kernel
  have purpose : wildfire.purpose = .forecast issuePin [inputPin, boundaryPin] availabilityPin := rfl
  obtain ⟨timing, original, _, ordered, _, _, _, chronological, eligible⟩ :=
    PilotUseScope.check_forecast_timing checked purpose
  exact ⟨timing, original, ordered, chronological, eligible⟩

theorem ambiguous_geology_refuses_point_and_incomplete_set :
    strata.check (evidence strata none) models (.identifiedPoint 4) = false ∧
    strata.check (evidence strata none) models (.identifiedSet [4]) = false ∧
    strata.check (evidence strata none) {models with assumptions := [fun _ => false]}
      (.identifiedSet []) = false := by decide +kernel

private def checkedAs (selected supplied : PilotUseScope) (timing : Option PilotForecastTiming) : Bool :=
  selected.check (evidence supplied timing) models setClaim

private def unconditional (scope : PilotUseScope) : PilotUseScope :=
  {scope with science := {scope.science with authority :=
    {scope.science.authority with unconditionalPhysical := true}}}

theorem retrospective_fit_and_unconditional_guarantees_refused :
    checkedAs wildfire {wildfire with purpose := reconstruction} (some forecast) = false ∧
    checkedAs hab {hab with purpose := reconstruction} (some forecast) = false ∧
    checkedAs (unconditional flooding) (unconditional flooding) (some forecast) = false ∧
    checkedAs (unconditional carbon) (unconditional carbon) none = false := by decide +kernel

theorem formation_and_purpose_substitutions_refused :
    checkedAs river {river with process := .fixedChannelRouting} none = false ∧
    checkedAs reservoir {reservoir with process := .productionHistoryMatching} none = false ∧
    checkedAs oil {oil with purpose := operational} none = false ∧
    checkedAs strata {strata with purpose := change} none = false ∧
    checkedAs river {river with purpose := .counterfactual inventoryPin designPin} none = false := by
  decide +kernel

theorem changed_method_and_scientific_scope_refused :
    checkedAs river {river with method := {river.method with domain := modelPin}} none = false ∧
    checkedAs river {river with horizon := availabilityPin} none = false ∧
    checkedAs river {river with science := {river.science with model := worldPin}} none = false ∧
    checkedAs river {river with method := {river.method with assumptions := []}} none = false := by
  decide +kernel

theorem independent_endpoint_substitutions_refused :
    let reused := {river with endpoint := {premisePin with bytes := premisePin.bytes + 1}}
    hab.check {evidence hab (some forecast) with endpoint := endpointPin} models setClaim = false ∧
      checkedAs reused reused none = false := by decide +kernel

theorem forecast_requires_exact_original_timing :
    ([none, some {forecast with inputs := [boundary, forcing]},
      some {forecast with inputs := [{forcing with coordinate := 4}, boundary]},
      some {forecast with target := {forecast.target with coordinate := 3}},
      some {forecast with target := {forecast.target with clock := archivePin}},
      some {forecast with target := {forecast.target with source := endpointPin}}] :
        List (Option PilotForecastTiming)).all (fun timing => !checkedAs wildfire wildfire timing) = true := by
  decide +kernel

#print axioms synthetic_nine_process_cases_preserve_exact_use
#print axioms equivalent_geological_models_retain_both_values
#print axioms separately_selected_disambiguation_realizes_point
#print axioms counterfactual_proof_preserves_exact_empirical_scope
#print axioms wildfire_forecast_retains_preissue_inputs
#print axioms ambiguous_geology_refuses_point_and_incomplete_set
#print axioms retrospective_fit_and_unconditional_guarantees_refused
#print axioms formation_and_purpose_substitutions_refused
#print axioms changed_method_and_scientific_scope_refused
#print axioms independent_endpoint_substitutions_refused
#print axioms forecast_requires_exact_original_timing

end GeoLean.PilotPurposeScopeFixture
