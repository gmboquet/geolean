import GeoLean.Validation.AssemblageCalibratedOriginalReplay

/-! The bounded original observation uses one shared response fraction
for both histories. Their likelihoods and weighted masses interpolate
affinely, including endpoints with zero conditioning mass. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource

def blend (left right weight : ℚ) : ℚ :=
  (1 - weight) * left + weight * right

private theorem blend_zero (weight : ℚ) : blend 0 0 weight = 0 := by
  simp [blend]

private theorem foldl_interpolates {α : Type} (rows : List α) (step : ℚ → ℚ → α → ℚ)
    (left right weight : ℚ) (preserves : ∀ x y row,
      step (blend left right weight) (blend x y weight) row =
        blend (step left x row) (step right y row) weight) (x y : ℚ) :
    rows.foldl (step (blend left right weight)) (blend x y weight) =
      blend (rows.foldl (step left) x) (rows.foldl (step right) y) weight := by
  induction rows generalizing x y with
  | nil => rfl
  | cons row rest ih =>
    simpa only [List.foldl_cons, preserves] using ih (step left x row) (step right y row)

theorem assemblageLikelihood_affine (response : Assemblage) (observed : List Call) (left right weight : ℚ) :
    assemblageLikelihood response observed (blend left right weight) =
      blend (assemblageLikelihood response observed left) (assemblageLikelihood response observed right) weight := by
  let step (fraction total : ℚ) (path : TaphonomicPath) :=
    if callsMatch path.calls observed then total + path.probability fraction else total
  have preserves (x y : ℚ) (path : TaphonomicPath) :
      step (blend left right weight) (blend x y weight) path =
        blend (step left x path) (step right y path) weight := by
    by_cases matched : callsMatch path.calls observed
    · simp only [step, if_pos matched, TaphonomicPath.probability, blend]
      ring
    · simp only [step, if_neg matched]
  unfold assemblageLikelihood
  simpa only [blend_zero] using foldl_interpolates response.paths step left right weight preserves 0 0

theorem historyLikelihood_affine (assay : Assay) (observed : List Call) (history : History)
    (left right weight : ℚ) :
    historyLikelihood assay observed (blend left right weight) history =
      blend (historyLikelihood assay observed left history) (historyLikelihood assay observed right history) weight := by
  let step (fraction total : ℚ) (atom : Atom) :=
    match assay.assemblages.find? (fun row => row.truth == atom.truth) with
    | none => total
    | some response => total + atom.probability * assemblageLikelihood response observed fraction
  have preserves (x y : ℚ) (atom : Atom) :
      step (blend left right weight) (blend x y weight) atom =
        blend (step left x atom) (step right y atom) weight := by
    cases selected : assay.assemblages.find? (fun row => row.truth == atom.truth) with
    | none => simp only [step, selected]
    | some response =>
      simp only [step, selected, assemblageLikelihood_affine]
      unfold blend
      ring
  unfold historyLikelihood
  simpa only [blend_zero] using foldl_interpolates history.distribution step left right weight preserves 0 0

structure LikelihoodPoint where
  fraction : ℚ
  targetLikelihood : ℚ
  alternativeLikelihood : ℚ
  targetMass : ℚ
  alternativeMass : ℚ
  deriving DecidableEq

def LikelihoodPoint.conditioning (point : LikelihoodPoint) : ℚ :=
  point.targetMass + point.alternativeMass

def LikelihoodPoint.positiveConditioning (point : LikelihoodPoint) : Bool :=
  decide (0 < point.conditioning)

def likelihoodAt (packet : Packet) (fraction : ℚ) : LikelihoodPoint :=
  let target := historyLikelihood packet.assay packet.observation.calls fraction packet.target
  let alternative := historyLikelihood packet.assay packet.observation.calls fraction packet.alternative
  ⟨fraction, target, alternative, packet.target.prior * target, packet.alternative.prior * alternative⟩

def LikelihoodPoint.interpolate (left right : LikelihoodPoint) (weight : ℚ) : LikelihoodPoint where
  fraction := blend left.fraction right.fraction weight
  targetLikelihood := blend left.targetLikelihood right.targetLikelihood weight
  alternativeLikelihood := blend left.alternativeLikelihood right.alternativeLikelihood weight
  targetMass := blend left.targetMass right.targetMass weight
  alternativeMass := blend left.alternativeMass right.alternativeMass weight

theorem likelihoodAt_affine (packet : Packet) (left right weight : ℚ) :
    likelihoodAt packet (blend left right weight) =
      (likelihoodAt packet left).interpolate (likelihoodAt packet right) weight := by
  simp only [likelihoodAt, LikelihoodPoint.interpolate, historyLikelihood_affine]
  congr 1 <;> unfold blend <;> ring

theorem conditioningAt_affine (packet : Packet) (left right weight : ℚ) :
    (likelihoodAt packet (blend left right weight)).conditioning =
      blend (likelihoodAt packet left).conditioning (likelihoodAt packet right).conditioning weight := by
  rw [likelihoodAt_affine]
  unfold LikelihoodPoint.interpolate LikelihoodPoint.conditioning blend
  ring

theorem likelihoodAt_registered (packet : Packet) :
    (likelihoodAt packet packet.sharedFraction).conditioning = conditioningMass packet :=
  rfl

def CheckedCalibratedOriginal.likelihoodEndpoints {registerSelection registerOriginal limits}
    {register : CheckedObservationRegister registerSelection registerOriginal limits}
    {selection packetOriginal evidence} {replay : CheckedOriginalReplay selection packetOriginal evidence limits}
    {assayPin assayOriginal} {acquisition : CheckedAcquisition replay assayPin assayOriginal}
    {registered : RegisteredAcquisition register acquisition} {originals exposure}
    {lineage : CheckedObservationLineage register registered originals exposure} {ancestryPin ancestryOriginal}
    {ancestry : CheckedSpecimenAncestry lineage ancestryPin ancestryOriginal}
    {registration : CheckedReferenceRegistration ancestry} {sources}
    {closure : CheckedReferenceOriginals registration sources} (checked : CheckedCalibratedOriginal closure) :
    LikelihoodPoint × LikelihoodPoint :=
  let support := checked.batch.mixtureSupport
  (likelihoodAt replay.decoded.val support.1, likelihoodAt replay.decoded.val support.2)

#print axioms assemblageLikelihood_affine
#print axioms historyLikelihood_affine
#print axioms likelihoodAt_affine
#print axioms conditioningAt_affine
#print axioms likelihoodAt_registered

end GeoLean.Validation.AssemblageObservation
