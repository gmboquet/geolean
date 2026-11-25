import GeoLean.General.ScientificTypes
import GeoLean.General.ScientificTypeSource

/-! Bind original scientific declarations to actual variational targets and worlds. -/
namespace GeoLean.General.ScientificTypeSource

open GeoLean.Wire

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def targetModeName : TargetMode → String
  | .unique => "unique"
  | .setValued => "set-valued"

def authorityName : Authority → String
  | .mathematical => "mathematical"
  | .empirical => "empirical"
  | .review => "review"
  | .operational => "operational"

/-- The named witnesses must supply the claim over the actual selected output image. -/
structure VariationalTargetWitness (model : VariationalModel V) (output : V →L[ℝ] ℝ) where
  existence : String
  uniqueness : Option String
  mode : TargetMode
  valid : mode.Valid (model.outputTarget output)

def TargetDeclaration.VariationalMatches (declaration : TargetDeclaration)
    (sourceDigest : String) (byteCount : Nat) (request : ChartRequest) (source : SourceIndex)
    (requestedTarget : String) (resolveModel : String → Option SourceIndex)
    {model : VariationalModel V} {output : V →L[ℝ] ℝ} (unit : GeoLean.Dimension)
    (witness : VariationalTargetWitness model output) : Prop :=
  source.digest = sourceDigest ∧ source.bytes = byteCount ∧
  request.rootKind = "scientific-declaration" ∧ request.target = requestedTarget ∧
  resolveModel declaration.model = some model.source ∧
  declaration.outputUnit = GeoLean.Scientific.Dimensions.integerWire unit ∧
  declaration.mode = targetModeName witness.mode ∧
  declaration.existence = witness.existence ∧ declaration.uniqueness = witness.uniqueness

private instance {model : VariationalModel V} {output : V →L[ℝ] ℝ}
    (declaration : TargetDeclaration) (sourceDigest : String) (byteCount : Nat)
    (request : ChartRequest) (source : SourceIndex) (requestedTarget : String)
    (resolveModel : String → Option SourceIndex) (unit : GeoLean.Dimension)
    (witness : VariationalTargetWitness model output) :
    Decidable (declaration.VariationalMatches sourceDigest byteCount request source
      requestedTarget resolveModel unit witness) := by
  unfold TargetDeclaration.VariationalMatches
  infer_instance

/-- Resolve original target and request bytes using the verifier's source identity,
model lookup and typed QoI. The numerical witness is a proof about that output image. -/
def OriginalTargetCertificate.resolveVariational {bytes requestBytes limits sourceDigest declaration request}
    (_original : OriginalTargetCertificate bytes requestBytes limits sourceDigest declaration request)
    (source : SourceIndex) (requestedTarget : String) (resolveModel : String → Option SourceIndex)
    {model : VariationalModel V} {output : V →L[ℝ] ℝ} (unit : GeoLean.Dimension)
    (witness : VariationalTargetWitness model output) : Option (ResolvedVariationalTarget model) :=
  if declaration.VariationalMatches sourceDigest bytes.length request source
      requestedTarget resolveModel unit witness then
    some ⟨source, output, witness.mode, witness.valid⟩
  else none

theorem OriginalTargetCertificate.resolveVariational_exact
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel unit}
    (original : OriginalTargetCertificate bytes requestBytes limits sourceDigest declaration request)
    {model : VariationalModel V} {output : V →L[ℝ] ℝ}
    {witness : VariationalTargetWitness model output} {target : ResolvedVariationalTarget model}
    (accepted : original.resolveVariational source requestedTarget resolveModel unit witness = some target) :
    declaration.VariationalMatches sourceDigest bytes.length request source requestedTarget resolveModel unit witness ∧
      target.source = source ∧ target.mode = witness.mode ∧ target.output = output ∧
      target.values = model.outputTarget output := by
  unfold OriginalTargetCertificate.resolveVariational at accepted
  split at accepted
  · rename_i aligned
    cases accepted
    exact ⟨aligned, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem OriginalTargetCertificate.resolveVariational_accepts
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel unit}
    (original : OriginalTargetCertificate bytes requestBytes limits sourceDigest declaration request)
    {model : VariationalModel V} {output : V →L[ℝ] ℝ}
    (witness : VariationalTargetWitness model output) :
    (original.resolveVariational source requestedTarget resolveModel unit witness).isSome = true ↔
      declaration.VariationalMatches sourceDigest bytes.length request source requestedTarget resolveModel unit witness := by
  unfold OriginalTargetCertificate.resolveVariational
  split <;> simp_all

/-- A physical consumer needs the actual realization and independently checked
nonemptiness witness for the original world. The resolved assumptions retain their order. -/
structure OriginalWorldCertificate.RealizesVariational
    {bytes requestBytes limits sourceDigest declaration request}
    (_original : OriginalWorldCertificate bytes requestBytes limits sourceDigest declaration request)
    (source : SourceIndex) (requestedTarget : String) (assumptionMeaning : String → Prop)
    {model : VariationalModel V} {world : World}
    (realization : VariationalRealization model world)
    (independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop) : Prop where
  source_exact : source.digest = sourceDigest ∧ source.bytes = bytes.length
  request_exact : request.rootKind = "scientific-declaration" ∧ request.target = requestedTarget ∧
    request.authority = declaration.authority
  assumptions_exact : world.assumptions = declaration.assumptions.map assumptionMeaning
  authority_exact : declaration.authority = authorityName world.authority
  witness_checked : independentlyChecked source declaration.nonemptyWitness realization

theorem OriginalWorldCertificate.RealizesVariational.assumptions_nonempty
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget assumptionMeaning}
    {original : OriginalWorldCertificate bytes requestBytes limits sourceDigest declaration request}
    {model : VariationalModel V} {world : World} {realization : VariationalRealization model world}
    {independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop}
    (checked : original.RealizesVariational source requestedTarget assumptionMeaning realization independentlyChecked) :
    world.assumptions ≠ [] := by
  rw [checked.assumptions_exact]
  intro empty
  exact declaration.assumptions_nonempty (List.map_eq_nil_iff.mp empty)

theorem OriginalWorldCertificate.RealizesVariational.reachesTarget
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget assumptionMeaning}
    {original : OriginalWorldCertificate bytes requestBytes limits sourceDigest declaration request}
    {model : VariationalModel V} {world : World} {realization : VariationalRealization model world}
    {independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop}
    (checked : original.RealizesVariational source requestedTarget assumptionMeaning realization independentlyChecked)
    (target : ResolvedVariationalTarget model) :
    world.assumptions ≠ [] ∧ independentlyChecked source declaration.nonemptyWitness realization ∧
      ∃ member : world.Carrier, target.output (realization.state member) ∈ target.values :=
  ⟨checked.assumptions_nonempty, checked.witness_checked, target.world_realizes_value realization⟩

/-- An independently checked realization reaches the exact output image of the
original target on the same model. -/
theorem OriginalWorldCertificate.RealizesVariational.reachesOriginalTarget
    {worldBytes worldRequestBytes worldLimits worldDigest worldDeclaration worldRequest worldSource worldTarget
      assumptionMeaning}
    {originalWorld : OriginalWorldCertificate worldBytes worldRequestBytes worldLimits worldDigest
      worldDeclaration worldRequest}
    {model : VariationalModel V} {world : World} {realization : VariationalRealization model world}
    {independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop}
    (checkedWorld : originalWorld.RealizesVariational worldSource worldTarget assumptionMeaning
      realization independentlyChecked)
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel unit output}
    (originalTarget : OriginalTargetCertificate bytes requestBytes limits sourceDigest declaration request)
    {witness : VariationalTargetWitness model output} {target : ResolvedVariationalTarget model}
    (accepted : originalTarget.resolveVariational source requestedTarget resolveModel unit witness = some target) :
    target.source = source ∧ target.mode = witness.mode ∧
      independentlyChecked worldSource worldDeclaration.nonemptyWitness realization ∧
      ∃ member : world.Carrier, output (realization.state member) ∈ model.outputTarget output := by
  obtain ⟨_, exactSource, exactMode, exactOutput, exactImage⟩ := originalTarget.resolveVariational_exact accepted
  obtain ⟨_, checkedWitness, member, belongs⟩ := checkedWorld.reachesTarget target
  exact ⟨exactSource, exactMode, checkedWitness, member, by simpa only [exactOutput, exactImage] using belongs⟩

/-- Distinct outputs of the original independently checked world force the
set-valued mode in both the resolved target and its original declaration. -/
theorem OriginalWorldCertificate.RealizesVariational.distinctOutputs_force_setValued
    {worldBytes worldRequestBytes worldLimits worldDigest worldDeclaration worldRequest worldSource worldTarget
      assumptionMeaning}
    {originalWorld : OriginalWorldCertificate worldBytes worldRequestBytes worldLimits worldDigest
      worldDeclaration worldRequest}
    {model : VariationalModel V} {world : World} {realization : VariationalRealization model world}
    {independentlyChecked : SourceIndex → String → VariationalRealization model world → Prop}
    (checkedWorld : originalWorld.RealizesVariational worldSource worldTarget assumptionMeaning
      realization independentlyChecked)
    {bytes requestBytes limits sourceDigest declaration request source requestedTarget resolveModel unit output}
    (originalTarget : OriginalTargetCertificate bytes requestBytes limits sourceDigest declaration request)
    {witness : VariationalTargetWitness model output} {target : ResolvedVariationalTarget model}
    (accepted : originalTarget.resolveVariational source requestedTarget resolveModel unit witness = some target)
    (first second : world.Carrier) (distinct : output (realization.state first) ≠ output (realization.state second)) :
    target.mode = .setValued ∧ declaration.mode = "set-valued" ∧
      independentlyChecked worldSource worldDeclaration.nonemptyWitness realization := by
  obtain ⟨matching, _, exactMode, _, exactImage⟩ := originalTarget.resolveVariational_exact accepted
  have member (state : world.Carrier) : output (realization.state state) ∈ target.values := by
    rw [exactImage]
    exact ⟨realization.state state, realization.solves state, rfl⟩
  have setValued := target.nonunique_requires_setValued (member first) (member second) distinct
  obtain ⟨_, _, _, _, _, _, originalMode, _, _⟩ := matching
  rw [← exactMode, setValued] at originalMode
  exact ⟨setValued, originalMode, checkedWorld.witness_checked⟩

#print axioms OriginalTargetCertificate.resolveVariational_exact
#print axioms OriginalTargetCertificate.resolveVariational_accepts
#print axioms OriginalWorldCertificate.RealizesVariational.assumptions_nonempty
#print axioms OriginalWorldCertificate.RealizesVariational.reachesTarget
#print axioms OriginalWorldCertificate.RealizesVariational.reachesOriginalTarget
#print axioms OriginalWorldCertificate.RealizesVariational.distinctOutputs_force_setValued

end GeoLean.General.ScientificTypeSource
