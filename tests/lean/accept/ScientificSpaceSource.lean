import GeoLean.General.SourceCorrespondence

namespace GeoLean.ScientificSpaceSourceFixture
open GeoLean.General
open scoped BigOperators

private def source : SourceIndex := ⟨"scientific-space", 0⟩
private def frame : CoordinateFrame := ⟨⟨"frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"domain", 0⟩, frame, "channel", .none⟩
private def boundary : Boundary := ⟨⟨"boundary", 0⟩, domain, ["wall", "outlet"]⟩
private def lengthUnit : GeoLean.Dimension := {length := 1}
private def space : ScientificSpace :=
  ⟨source, 3, lengthUnit, frame, domain, boundary, by decide⟩

theorem exact_space_accepted :
    ScientificSpace.check source 3 lengthUnit frame domain boundary = some space := by
  decide +kernel

theorem accepted_carrier_is_exact :
    space.vectorType.Carrier = (Fin 3 → ℚ) ∧ space.vectorType.frame = frame.source.digest ∧
      space.vectorType.domain = domain.identifier := by
  obtain ⟨_, _, _, frameExact, domainExact, carrierExact⟩ :=
    ScientificSpace.checked_vector_type exact_space_accepted
  exact ⟨carrierExact, frameExact, domainExact⟩

theorem zero_extent_refused :
    (ScientificSpace.check source 0 lengthUnit frame domain boundary).isNone = true := by
  decide +kernel

theorem changed_frame_refused :
    (ScientificSpace.check source 3 lengthUnit {frame with parent := "changed"} domain
      boundary).isNone = true := by
  decide +kernel

theorem changed_boundary_domain_refused :
    (ScientificSpace.check source 3 lengthUnit frame domain
      {boundary with domain := {domain with identifier := "different"}}).isNone = true := by
  decide +kernel

private def sampleSpace : ScientificSpace :=
  {space with source := ⟨"sample-space", 0⟩, extent := 2, extent_positive := by decide}

private def lawSource : SourceIndex := ⟨"selected-law", 0⟩

theorem original_probability_carriers_admitted :
    ProbabilityLaw.check lawSource "registered-finite" space sampleSpace =
      some ⟨lawSource, "registered-finite", space, sampleSpace⟩ := by
  decide +kernel

theorem missing_original_law_family_refused :
    (ProbabilityLaw.check lawSource "" space sampleSpace).isNone = true := by
  decide +kernel

theorem changed_law_sample_frame_refused :
    (ProbabilityLaw.check lawSource "registered-finite" space
      {sampleSpace with frame := {frame with parent := "foreign-frame"}}).isNone = true := by
  decide +kernel

theorem changed_law_parameter_boundary_refused :
    (ProbabilityLaw.check lawSource "registered-finite"
      {space with boundary := {boundary with domain := {domain with identifier := "other"}}}
      sampleSpace).isNone = true := by
  decide +kernel

private def originalLaw : ProbabilityLaw := ⟨lawSource, "registered-finite", space, sampleSpace⟩
private def variableSource : SourceIndex := ⟨"selected-variable", 0⟩

theorem exact_random_variable_admitted :
    RandomVariable.check variableSource originalLaw sampleSpace lengthUnit =
      some ⟨variableSource, originalLaw, sampleSpace, lengthUnit⟩ := by
  decide +kernel

theorem changed_variable_unit_refused :
    (RandomVariable.check variableSource originalLaw sampleSpace {time := 1}).isNone = true := by
  decide +kernel

theorem changed_variable_geometry_refused :
    (RandomVariable.check variableSource originalLaw
      {sampleSpace with frame := {frame with parent := "foreign"}} lengthUnit).isNone = true := by
  decide +kernel

theorem changed_variable_law_refused :
    (RandomVariable.check variableSource {originalLaw with family := ""} sampleSpace
      lengthUnit).isNone = true := by
  decide +kernel

private def firstSample : originalLaw.sampleSpace.vectorType.Carrier := fun _ => 0
private def secondSample : originalLaw.sampleSpace.vectorType.Carrier := fun _ => 1
private def outsideSample : originalLaw.sampleSpace.vectorType.Carrier := fun _ => 2
private def parameter : originalLaw.parameterSpace.vectorType.Carrier := fun _ => 0

private theorem distinctSamples : firstSample ≠ secondSample := by
  intro same
  have reading := congrFun same ⟨0, by decide +kernel⟩
  norm_num [firstSample, secondSample] at reading

private theorem outsideFirst : outsideSample ≠ firstSample := by
  intro same
  have reading := congrFun same ⟨0, by decide +kernel⟩
  norm_num [outsideSample, firstSample] at reading

private theorem outsideSecond : outsideSample ≠ secondSample := by
  intro same
  have reading := congrFun same ⟨0, by decide +kernel⟩
  norm_num [outsideSample, secondSample] at reading

private noncomputable def support : Finset originalLaw.sampleSpace.vectorType.Carrier := by
  classical
  exact {firstSample, secondSample}

private noncomputable def weight (sample : originalLaw.sampleSpace.vectorType.Carrier) : ℚ := by
  classical
  exact if sample = firstSample then 1 / 4 else if sample = secondSample then 3 / 4 else 0

private noncomputable def lawData : FiniteLawData originalLaw where
  support := fun _ => support
  weight := fun _ => weight
  nonnegative := by
    classical
    intro _ sample
    unfold weight
    split <;> norm_num <;> split <;> norm_num
  normalized := by
    classical
    intro _
    norm_num [support, weight, distinctSamples, distinctSamples.symm]
  zero_outside := by
    classical
    intro _ sample outside
    have notFirst : sample ≠ firstSample := fun same => outside (by simp [support, same])
    have notSecond : sample ≠ secondSample := fun same => outside (by simp [support, same])
    simp [weight, notFirst, notSecond]

theorem exact_original_mass_and_support :
    lawData.pmf parameter firstSample = ENNReal.ofReal (1 / 4 : ℝ) ∧
      lawData.pmf parameter secondSample = ENNReal.ofReal (3 / 4 : ℝ) ∧
      lawData.pmf parameter outsideSample = 0 := by
  have accepted : ProbabilityLaw.check lawSource "registered-finite" space sampleSpace = some originalLaw :=
    original_probability_carriers_admitted
  have masses := (ProbabilityLaw.checked_mass_values accepted lawData parameter).2.2.2.2
  rw [masses, masses, masses]
  norm_num [lawData, weight, distinctSamples, distinctSamples.symm, outsideFirst, outsideSecond]

theorem changed_total_mass_refused (candidate : FiniteLawData originalLaw)
    (sameSupport : candidate.support parameter = support)
    (first : candidate.weight parameter firstSample = 1 / 3)
    (second : candidate.weight parameter secondSample = 1 / 3) : False := by
  classical
  have total := candidate.normalized parameter
  rw [sameSupport] at total
  norm_num [support, distinctSamples, first, second] at total

private def originalVariable : RandomVariable := ⟨variableSource, originalLaw, sampleSpace, lengthUnit⟩

private def collapseSample : originalVariable.law.sampleSpace.vectorType.Carrier →
    originalVariable.outputSpace.vectorType.Carrier := Function.const _ firstSample

theorem original_random_variable_combines_both_sample_masses :
    originalVariable.imagePMF lawData collapseSample parameter firstSample = 1 ∧
      originalVariable.imagePMF lawData collapseSample parameter secondSample = 0 := by
  have accepted : RandomVariable.check variableSource originalLaw sampleSpace lengthUnit =
      some originalVariable := exact_random_variable_admitted
  have firstMass := (RandomVariable.checked_image_mass accepted lawData collapseSample parameter firstSample).2.2.2
  have secondMass := (RandomVariable.checked_image_mass accepted lawData collapseSample parameter secondSample).2.2.2
  constructor
  · rw [firstMass]
    simpa only [collapseSample, Function.const_apply, if_pos rfl] using (lawData.pmf parameter).tsum_coe
  · rw [secondMass]
    simp [collapseSample, distinctSamples.symm]

#print axioms original_random_variable_combines_both_sample_masses
#print axioms exact_original_mass_and_support
#print axioms changed_total_mass_refused
#print axioms exact_random_variable_admitted
#print axioms changed_variable_unit_refused
#print axioms changed_variable_geometry_refused
#print axioms changed_variable_law_refused
#print axioms original_probability_carriers_admitted
#print axioms missing_original_law_family_refused
#print axioms changed_law_sample_frame_refused
#print axioms changed_law_parameter_boundary_refused
#print axioms exact_space_accepted
#print axioms accepted_carrier_is_exact
#print axioms zero_extent_refused
#print axioms changed_frame_refused
#print axioms changed_boundary_domain_refused

end GeoLean.ScientificSpaceSourceFixture
