import GeoLean.Wire.Scientific.Methods.ResidualCoordinateRules
import GeoLean.Wire.Scientific.Methods.ExactLinearSolution

namespace GeoLean.Scientific.Methods
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims GeoLean.Scientific.Roots
open GeoLean.Scientific.Predicates GeoLean.MatrixBounds

private def modelRhsCandidate {entries reference} (model : ModelView entries reference) : AlignedCandidate model :=
  ⟨model.object.payload.value.rhs,model.rhs,model.sameSpace⟩

theorem rhs_candidate_value {entries reference} (unique : Graph.UniqueEntries entries)
    (model : ModelView entries reference) (rhs : AlignedCandidate model)
    (same : rhs.reference = model.object.payload.value.rhs) : realCandidate unique rhs = realRhs unique model := by
  have aligned := alignedCandidate_unique unique rhs (modelRhsCandidate model) same
  subst rhs
  rfl

inductive EnclosureRange {entries} (unique : Graph.UniqueEntries entries) (goal : PointwiseData entries) where
  | band (lower : goal.model.model.object.payload.value.outputRange.lower.value ≤
      rationalCandidate unique goal.candidate (modelCoordinate goal.model.model)-goal.error)
      (upper : rationalCandidate unique goal.candidate (modelCoordinate goal.model.model)+goal.error ≤
        goal.model.model.object.payload.value.outputRange.upper.value)
  | exactSolution (certificate : ExactRange unique goal.model.model)

def certifyEnclosureRange {entries} (unique : Graph.UniqueEntries entries) (goal : PointwiseData entries) :
    Option (EnclosureRange unique goal) :=
  if lower : goal.model.model.object.payload.value.outputRange.lower.value ≤
      rationalCandidate unique goal.candidate (modelCoordinate goal.model.model)-goal.error then
    if upper : rationalCandidate unique goal.candidate (modelCoordinate goal.model.model)+goal.error ≤
        goal.model.model.object.payload.value.outputRange.upper.value then some (.band lower upper)
    else do return .exactSolution (← certifyExactRange unique goal.model.model)
  else do return .exactSolution (← certifyExactRange unique goal.model.model)

structure EnclosureSupport {entries} (unique : Graph.UniqueEntries entries) (goal : PointwiseData entries) where
  zeroLower : goal.model.model.object.payload.value.outputRange.lower.value ≤ 0
  zeroUpper : 0 ≤ goal.model.model.object.payload.value.outputRange.upper.value
  coefficientRange : EnclosureRange unique goal

/-- Check both Bernoulli outputs against the declared support. The nonzero
output needs the proved coordinate band or an exact original-model solve. -/
def certifyEnclosureSupport {entries} (unique : Graph.UniqueEntries entries) (goal : PointwiseData entries) :
    Option (EnclosureSupport unique goal) := do
  let range := goal.model.model.object.payload.value.outputRange
  let .isTrue zeroLower := inferInstanceAs (Decidable (range.lower.value ≤ 0)) | none
  let .isTrue zeroUpper := inferInstanceAs (Decidable (0 ≤ range.upper.value)) | none
  let coefficientRange ← certifyEnclosureRange unique goal
  return ⟨zeroLower, zeroUpper, coefficientRange⟩

theorem EnclosureRange.sound {entries} (unique : Graph.UniqueEntries entries) (goal : PointwiseData entries)
    (certificate : EnclosureRange unique goal)
    (distance : |modelCoefficient unique goal.model.model goal.model.stable-
      realCandidate unique goal.candidate (modelCoordinate goal.model.model)| ≤ (goal.error : ℝ)) :
    ((goal.model.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤
      modelCoefficient unique goal.model.model goal.model.stable ∧
    modelCoefficient unique goal.model.model goal.model.stable ≤
      ((goal.model.model.object.payload.value.outputRange.upper.value : Rat) : ℝ) := by
  cases certificate with
  | band lower upper =>
    have realLower : ((goal.model.model.object.payload.value.outputRange.lower.value : Rat) : ℝ) ≤
        realCandidate unique goal.candidate (modelCoordinate goal.model.model)-(goal.error : ℝ) := by
      unfold realCandidate
      exact_mod_cast lower
    have realUpper : realCandidate unique goal.candidate (modelCoordinate goal.model.model)+(goal.error : ℝ) ≤
        ((goal.model.model.object.payload.value.outputRange.upper.value : Rat) : ℝ) := by
      unfold realCandidate
      exact_mod_cast upper
    have close := abs_le.mp distance
    constructor <;> linarith
  | exactSolution solution => exact solution.sound unique goal.model.model goal.model.stable

theorem pointwise_from_coordinate {entries} (unique : Graph.UniqueEntries entries)
    (source : QoIData entries) (goal : PointwiseData entries)
    (modelSame : source.reference = goal.reference)
    (candidateSame : source.candidate.reference = goal.candidate.reference)
    (rhsSame : source.rhs.reference = goal.model.model.object.payload.value.rhs)
    (coordinateSame : source.coordinate.val = goal.model.model.object.payload.value.coordinate)
    (budget : source.error ≤ goal.error)
    (zeroLower : goal.model.model.object.payload.value.outputRange.lower.value ≤ 0)
    (zeroUpper : 0 ≤ goal.model.model.object.payload.value.outputRange.upper.value)
    (rangeCertificate : EnclosureRange unique goal)
    (world : World) (proof : source.meaning unique world) : goal.meaning unique world := by
  rcases goal with ⟨gr,⟨gm,gs⟩,gc,ge⟩
  rcases source with ⟨sr,sm,sc,sb,sj,se⟩
  change sr = gr at modelSame
  subst sr
  have models := modelView_unique unique sm gm
  subst sm
  have candidates := alignedCandidate_unique unique sc gc candidateSame
  subst sc
  have rhs := rhs_candidate_value unique gm sb rhsSame
  have coordinate : sj = modelCoordinate gm := Fin.ext coordinateSame
  have distance := proof.2 (unitSolution unique gm gs) (by rw [rhs]; exact unitSolution_solves unique gm gs)
  rw [coordinate] at distance
  change |modelCoefficient unique gm gs-realCandidate unique gc (modelCoordinate gm)| ≤ (se : ℝ) at distance
  have realBudget : (se : ℝ) ≤ (ge : ℝ) := by exact_mod_cast budget
  have bounded := distance.trans realBudget
  have range := rangeCertificate.sound unique ⟨gr,⟨gm,gs⟩,gc,ge⟩ bounded
  refine ⟨?_,⟨by exact_mod_cast zeroLower,by exact_mod_cast zeroUpper⟩,range,?_⟩
  · intro bit u solution
    have coordinate := scaled_solution_coordinate unique gm gs (if bit then 1 else 0) u solution
    cases bit <;> simpa [modelOutput,GeoLean.Bernoulli.output] using coordinate
  · exact GeoLean.Procedure.bit_enclosure _ _ _ _ _ range.1 range.2 bounded

/-- Exact rational endpoints for the two inputs of a proved pointwise claim. -/
def pointwiseBounds {entries} (unique : Graph.UniqueEntries entries)
    (data : PointwiseData entries) (bit : Bool) : ℚ × ℚ :=
  let model := data.model.model
  let range := model.object.payload.value.outputRange
  let candidate := rationalCandidate unique data.candidate (modelCoordinate model)
  cond bit (max range.lower.value (candidate - data.error),
    min range.upper.value (candidate + data.error)) (0, 0)

theorem pointwiseBounds_sound {entries} (unique : Graph.UniqueEntries entries)
    (data : PointwiseData entries) (world : World) (checked : data.meaning unique world)
    (bit : Bool) :
    let bounds := pointwiseBounds unique data bit
    let output := GeoLean.Bernoulli.output
      (modelCoefficient unique data.model.model data.model.stable) bit
    (bounds.1 : ℝ) ≤ output ∧ output ≤ (bounds.2 : ℝ) := by
  cases bit
  · simp [pointwiseBounds, GeoLean.Bernoulli.output]
  · simpa [pointwiseBounds, GeoLean.Procedure.bitLower, GeoLean.Procedure.bitUpper, realCandidate]
      using checked.2.2.2 true

theorem mean_from_pointwise {entries} (unique : Graph.UniqueEntries entries)
    (source : PointwiseData entries) (goal : MeanData entries)
    (modelSame : source.reference = goal.procedure.procedure.experiment.object.payload.value.model)
    (tail : ExponentialData)
    (width : goal.procedure.procedure.experiment.model.object.payload.value.outputRange.lower.value <
      goal.procedure.procedure.experiment.model.object.payload.value.outputRange.upper.value)
    (argument : tail.argument = rationalExponent goal.procedure.procedure)
    (lower : 2/goal.procedure.procedure.object.payload.value.failure.value ≤ tail.lower)
    (world : World) (rangeProof : source.meaning unique world) (tailProof : tail.meaning world) :
    goal.meaning unique world := by
  rcases goal with ⟨gr,⟨gp,gs⟩⟩
  rcases source with ⟨sr,⟨sm,ss⟩,sc,se⟩
  change sr = gp.experiment.object.payload.value.model at modelSame
  subst sr
  have models := modelView_unique unique sm gp.experiment.model
  subst sm
  have coefficient := modelCoefficient_witness_independent unique gp.experiment.model ss gs
  have range := rangeProof.2.2.1
  change _ ≤ modelCoefficient unique gp.experiment.model ss ∧ modelCoefficient unique gp.experiment.model ss ≤ _ at range
  rw [coefficient] at range
  have exponential : 2/procedureFailure gp ≤ Real.exp (2*gp.experiment.object.payload.value.count.val*procedureRadius gp^2 /
      (procedureUpper gp-procedureLower gp)^2) := by
    have realLower : 2/procedureFailure gp ≤ (tail.lower : ℝ) := by
      have lifted : (((2/gp.object.payload.value.failure.value : Rat) : ℝ)) ≤ (tail.lower : ℝ) := by exact_mod_cast lower
      simpa only [procedureFailure,Rat.cast_div,Rat.cast_ofNat] using lifted
    have realArgument : (tail.argument : ℝ) = 2*gp.experiment.object.payload.value.count.val*procedureRadius gp^2 /
        (procedureUpper gp-procedureLower gp)^2 := by rw [argument,rationalExponent_cast]
    exact (realLower.trans tailProof).trans_eq (congrArg Real.exp realArgument)
  apply GeoLean.Procedure.mean_coverage gp.experiment.object.payload.value.count.val
    gp.experiment.object.payload.value.count.property (modelCoefficient unique gp.experiment.model gs)
    (procedureLower gp) (procedureUpper gp) (procedureNumerical gp) (procedureRadius gp) (procedureFailure gp)
  · unfold procedureLower procedureUpper
    exact_mod_cast width
  · exact rangeProof.2.1.1
  · exact rangeProof.2.1.2
  · exact range.1
  · exact range.2
  · unfold procedureRadius
    exact_mod_cast gp.object.payload.valid.2.2.1
  · unfold procedureFailure
    exact_mod_cast gp.object.payload.valid.1
  · exact exponential

def certifyEnclosure {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (model : TypedRef "model") (candidate : TypedRef "vector")
    (error : RationalLiteral) (qoiBound : TypedRef "certificate") : Option (PLift (RuleLemma unique approval view)) := do
  let goal ← describeCore view.conclusion
  let described ← describePointwise unique goal.atom
  if _model : described.data.reference = model then
   if _candidate : described.data.candidate.reference = candidate then
    if _error : described.data.error = error.value then
     let source ← readCoreCertificate fuel entries approval qoiBound
     let qoi ← describeQoI unique source.claim.atom
     if member : qoiBound ∈ view.active then
      if modelSame : qoi.data.reference = described.data.reference then
       if candidateSame : qoi.data.candidate.reference = described.data.candidate.reference then
        if rhsSame : qoi.data.rhs.reference = described.data.model.model.object.payload.value.rhs then
         if coordinateSame : qoi.data.coordinate.val = described.data.model.model.object.payload.value.coordinate then
          if budget : qoi.data.error ≤ described.data.error then do
           let support ← certifyEnclosureSupport unique described.data
           some ⟨liftCoreRule unique view goal (by
             intro world _ premises
             have sourceProof := qoi.coherent world |>.mp (coreCertificate_premise unique world source view.active member premises)
             exact (described.coherent world).mpr (pointwise_from_coordinate unique qoi.data described.data
               modelSame candidateSame rhsSame coordinateSame budget support.zeroLower support.zeroUpper
               support.coefficientRange world sourceProof))⟩
          else none
         else none
        else none
       else none
      else none
     else none
    else none
   else none
  else none

def certifyMean {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) (experiment : TypedRef "experiment") (procedure : TypedRef "procedure")
    (enclosure tail : TypedRef "certificate") : Option (PLift (RuleLemma unique approval view)) := do
  let goal ← describeCore view.conclusion
  let described ← describeMean unique goal.atom
  if _procedure : described.data.reference = procedure then
   if _experiment : described.data.procedure.procedure.object.payload.value.experiment = experiment then
    let source ← readCoreCertificate fuel entries approval enclosure
    let pointwise ← describePointwise unique source.claim.atom
    let tailSource ← readCoreCertificate fuel entries approval tail
    let exponential ← describeExponential unique tailSource.claim.atom
    if enclosureMember : enclosure ∈ view.active then
     if tailMember : tail ∈ view.active then
      if modelSame : pointwise.data.reference = described.data.procedure.procedure.experiment.object.payload.value.model then
       if _candidate : pointwise.data.candidate.reference = described.data.procedure.procedure.object.payload.value.candidate then
        if _budget : pointwise.data.error ≤ described.data.procedure.procedure.object.payload.value.numerical.value then
         if compatible : procedureTailCompatible described.data.procedure.procedure
             exponential.data.argument exponential.data.lower then
          some ⟨liftCoreRule unique view goal (by
            intro world _ premises
            have sourceProof := pointwise.coherent world |>.mp (coreCertificate_premise unique world source view.active enclosureMember premises)
            have tailProof := exponential.coherent world |>.mp (coreCertificate_premise unique world tailSource view.active tailMember premises)
            exact (described.coherent world).mpr
              (mean_from_pointwise unique pointwise.data described.data modelSame exponential.data
                compatible.1 compatible.2.1 compatible.2.2 world sourceProof tailProof))⟩
         else none
        else none
       else none
      else none
     else none
    else none
   else none
  else none

#print axioms certifyEnclosureRange
#print axioms EnclosureRange.sound
#print axioms rhs_candidate_value
#print axioms pointwise_from_coordinate
#print axioms pointwiseBounds_sound
#print axioms mean_from_pointwise
#print axioms certifyEnclosure
#print axioms certifyMean
end GeoLean.Scientific.Methods
