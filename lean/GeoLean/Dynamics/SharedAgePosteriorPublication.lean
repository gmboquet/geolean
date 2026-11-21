import GeoLean.Dynamics.SharedAgeFitPublication
import GeoLean.Statistics.E2EFossilPosterior

/-! Check the fitted posterior on every registered cell of the same fixed
continuum quantity, using the published fit's exact trajectory documents. -/
namespace GeoLean.Dynamics.SharedAgePosteriorPublication

open Set GeoLean.Wire
open GeoLean.Wire.Graph (mapM_some_relation forall2_left)
open GeoLean.Statistics
open GeoLean.Statistics.FiniteFittedLikelihood (envelope envelope_contains mulBand mul_enclosed posterior_enclosed)
open GeoLean.UQ.AffinePolygonMoments (Band)
open GeoLean.UQ.CalibratedPosteriorBounds
open GeoLean.UQ.CalibratedPosteriorMixture (probability subtractEndpoints)
open FEMForcingTransfer (QoI)
open FEMReservoirSampling (physicalOutput physicalOutput_mem)
open ForcedSharedAgeSupport
open ForcedSharedAgeSupport.FittedReadouts (OriginalPair OriginalLikelihood OriginalTrajectoryExists originalPair_at
  likelihoodPrior replay_likelihood_and_trajectory)
open ForcedSharedAgeSupport.InversePublication (PosteriorCustody PosteriorProjection)
open SharedAgeFitPublication (Context HistoryInput)

structure Histories where
  first : HistoryInput
  second : HistoryInput

def Histories.names (histories : Histories) : List String :=
  [histories.first.name, histories.second.name]

structure Counts where
  publication : E2EObservationReplay.Publication
  terms : List E2EFossilCounts.Term

structure InnerAges where
  first : List (List ℕ)
  second : List (List ℕ)

structure CellReadouts where
  interval : Band
  index : ℕ
  first : Band
  second : Band

private def readoutIn (ctx : Context) (history : HistoryInput) (interval : ℚ × ℚ)
    (index : ℕ) (inner : List (List ℕ)) : Option Band := do
  let row ← history.cells[index]?
  guard (row.interval = interval)
  FittedReadouts.replay ctx.bits ctx.resultBits ctx.base history.trajectory row.trajectory ctx.registration
    ctx.packet interval.1 interval.2 (some ctx.groups) inner

private def readCell (ctx : Context) (histories : Histories) (inner : List InnerAges)
    (key : (ℚ × ℚ) × ℕ) : Option CellReadouts := do
  let ages ← inner[key.2]?
  let first ← readoutIn ctx histories.first key.1 key.2 ages.first
  let second ← readoutIn ctx histories.second key.1 key.2 ages.second
  return ⟨key.1, key.2, first, second⟩

def weight (prior : List (String × ℚ)) (name : String) : ℚ :=
  (prior.lookup name).getD 0

def fittedBand (histories : Histories) (counts : Counts) (row : CellReadouts) (name : String) : Band :=
  mulBand (if name = histories.first.name then row.first else row.second)
    (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)

def cellNormalizer (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (row : CellReadouts) : Band :=
  weightedBand histories.names (weight prior) (fittedBand histories counts row)

def cellProbability (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (name : String) (row : CellReadouts) : Band :=
  let part := scaleBand (weight prior name) (fittedBand histories counts row name)
  probability part (subtractEndpoints (cellNormalizer histories counts prior row) part)

private def hull (f : CellReadouts → Band) (first : CellReadouts) (rest : List CellReadouts) : Band :=
  envelope (f first) (rest.map f)

private def summarize (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (first : CellReadouts) (rest : List CellReadouts) : PosteriorProjection :=
  let normalizer := hull (cellNormalizer histories counts prior) first rest
  if 0 < normalizer.1 then
    ⟨"BOUNDED", normalizer, some (histories.names.map (fun name =>
      (name, hull (cellProbability histories counts prior name) first rest)))⟩
  else
    ⟨if normalizer.2 = 0 then "ZERO_EVIDENCE" else "POSITIVE_NORMALIZER_UNRESOLVED", normalizer, none⟩

structure Replayed where
  fit : InversePublication.Projection
  prior : List (String × ℚ)
  first : CellReadouts
  rest : List CellReadouts
  posterior : PosteriorProjection

def Replayed.cells (result : Replayed) : List CellReadouts :=
  result.first :: result.rest

/-- Rebuild the registered cell likelihoods and verify the fitted posterior.
Keep the cell evidence for subsequent checks on the same registered law. -/
def replayWithCells (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (inner : List InnerAges) (publication : Value) : Option Replayed := do
  let fit ← SharedAgeFitPublication.replay ctx ⟨pins.alignment, pins.femPacket, pins.identification⟩
    [histories.first, histories.second] publication
  guard (histories.first.name ≠ histories.second.name ∧
    histories.names.Perm (E2EFossilPosterior.histories counts.terms))
  let prior ← likelihoodPrior ctx.bits ctx.protocol ctx.alignment
  guard (histories.names.all (fun name => decide (0 ≤ weight prior name)))
  let partition ← registeredDyadicCells ctx.alignment ctx.lower ctx.upper
  guard (inner.length = partition.length)
  let first :: rest ← partition.zipIdx.mapM (readCell ctx histories inner) | none
  let report ← InversePublication.decodePosterior ctx.resultBits histories.names pins publication
  guard (report = summarize histories counts prior first rest)
  return ⟨fit, prior, first, rest, report⟩

def replay (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (inner : List InnerAges) (publication : Value) : Option PosteriorProjection :=
  (replayWithCells ctx pins histories counts inner publication).map Replayed.posterior

noncomputable def fittedMass (counts : Counts) (readouts : String → ℝ) (name : String) : ℝ :=
  readouts name * E2EFossilPosterior.originalCountProduct counts.terms name

noncomputable def normalizer (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (readouts : String → ℝ) : ℝ :=
  weightedMass histories.names (weight prior) (fittedMass counts readouts)

/-- The probability formula is available exactly in the branch with a
strictly positive checked lower normalizer. -/
def PosteriorFor (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (published : PosteriorProjection) (readouts : String → ℝ) : Prop :=
  let z := normalizer histories counts prior readouts
  Contains published.normalizer z ∧ (published.normalizer.2 = 0 → z = 0) ∧
    ∀ table, published.historyProbabilities = some table →
      0 < z ∧ ∀ name ∈ histories.names, ∃ band, table.lookup name = some band ∧
        Contains band ((weight prior name : ℝ) * fittedMass counts readouts name / z)

private theorem hull_contains (f : CellReadouts → Band) {first selected : CellReadouts}
    {rest : List CellReadouts} {x : ℝ} (member : selected ∈ first :: rest)
    (bounded : Contains (f selected) x) : Contains (hull f first rest) x :=
  envelope_contains (List.mem_map.mpr ⟨selected, member, rfl⟩) bounded

private theorem fitted_mass_bounds {histories : Histories} {counts : Counts}
    {selected : CellReadouts} {readouts : String → ℝ}
    (different : histories.first.name ≠ histories.second.name)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
      (E2EFossilPosterior.originalCountProduct counts.terms name))
    (left : MassBound selected.first (readouts histories.first.name))
    (right : MassBound selected.second (readouts histories.second.name)) :
    ∀ name ∈ histories.names,
      MassBound (fittedBand histories counts selected name) (fittedMass counts readouts name) := by
  intro name named
  have atEither : name = histories.first.name ∨ name = histories.second.name := by
    simpa [Histories.names] using named
  rcases atEither with rfl | rfl
  · simpa [fittedBand, fittedMass] using mul_enclosed left (fossils histories.first.name named)
  · simpa [fittedBand, fittedMass, Ne.symm different] using mul_enclosed right (fossils histories.second.name named)

private theorem summarize_sound {histories : Histories} {counts : Counts} {prior : List (String × ℚ)}
    {first selected : CellReadouts} {rest : List CellReadouts} {readouts : String → ℝ}
    (member : selected ∈ first :: rest) (weights : ∀ name ∈ histories.names, 0 ≤ weight prior name)
    (fitted : ∀ name ∈ histories.names,
      MassBound (fittedBand histories counts selected name) (fittedMass counts readouts name)) :
    PosteriorFor histories counts prior (summarize histories counts prior first rest) readouts := by
  have localBound : MassBound (cellNormalizer histories counts prior selected)
      (normalizer histories counts prior readouts) :=
    weighted_mass_enclosed _ _ _ _ weights fitted
  have globalBound := hull_contains (cellNormalizer histories counts prior) member
    (show Contains _ _ from ⟨localBound.lower, localBound.upper⟩)
  have nonnegative : 0 ≤ normalizer histories counts prior readouts :=
    (show (0 : ℝ) ≤ _ by exact_mod_cast localBound.nonnegative).trans localBound.lower
  unfold PosteriorFor
  dsimp only
  have normalization : (summarize histories counts prior first rest).normalizer =
      hull (cellNormalizer histories counts prior) first rest := by
    unfold summarize
    dsimp only
    split <;> rfl
  rw [normalization]
  refine ⟨globalBound, ?_, ?_⟩
  · intro zero
    apply le_antisymm _ nonnegative
    simpa only [zero, Rat.cast_zero] using globalBound.2
  · intro table published
    unfold summarize at published
    dsimp only at published
    split at published
    next positive =>
      cases Option.some.inj published
      refine ⟨lt_of_lt_of_le (by exact_mod_cast positive) globalBound.1, ?_⟩
      intro name named
      refine ⟨_, List.lookup_graph _ named, ?_⟩
      have ordered : (cellNormalizer histories counts prior selected).1 ≤
          (cellNormalizer histories counts prior selected).2 := by
        exact_mod_cast localBound.lower.trans localBound.upper
      have cellEdge := hull_contains (cellNormalizer histories counts prior) member
        (show Contains (cellNormalizer histories counts prior selected)
            ((cellNormalizer histories counts prior selected).1 : ℝ) from
          ⟨le_rfl, by exact_mod_cast ordered⟩)
      have cellPositive : 0 < (cellNormalizer histories counts prior selected).1 :=
        positive.trans_le (by exact_mod_cast cellEdge.1)
      exact hull_contains (cellProbability histories counts prior name) member
        (posterior_enclosed weights fitted cellPositive named)
    next _ => contradiction

private theorem readoutIn_sound {ctx : Context} {history : HistoryInput} {interval : ℚ × ℚ}
    {index : ℕ} {inner : List (List ℕ)} {band : Band} {q : ℝ}
    (accepted : readoutIn ctx history interval index inner = some band)
    (cell : q ∈ Icc (interval.1 : ℝ) (interval.2 : ℝ)) :
    OriginalLikelihood ctx.bits ctx.resultBits ctx.base history.trajectory ctx.registration
      interval.1 interval.2 (some ctx.groups) band ∧
    OriginalTrajectoryExists ctx.bits ctx.resultBits ctx.base history.trajectory ctx.registration q := by
  unfold readoutIn at accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, replayed⟩ := Option.bind_eq_some_iff.mp remaining
  have sound := replay_likelihood_and_trajectory replayed
  exact ⟨sound.1, sound.2 q cell⟩

private theorem readCell_pair {ctx : Context} {histories : Histories} {inner : List InnerAges}
    {key : (ℚ × ℚ) × ℕ} {row : CellReadouts} {q : ℝ} {claim : (String → ℝ) → Prop}
    (checked : readCell ctx histories inner key = some row)
    (cell : q ∈ Icc (key.1.1 : ℝ) (key.1.2 : ℝ))
    (distinct : histories.first.name ≠ histories.second.name)
    (claim_sound : ∀ readouts, MassBound row.first (readouts histories.first.name) →
      MassBound row.second (readouts histories.second.name) → claim readouts) :
    row.interval = key.1 ∧
    OriginalPair ctx.bits ctx.resultBits ctx.base histories.first.trajectory histories.second.trajectory
      ctx.registration (some ctx.groups) q histories.first.name histories.second.name claim := by
  unfold readCell at checked
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨first, firstRun, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨second, secondRun, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : CellReadouts.mk key.1 key.2 first second = row := Option.some.inj returned
  subst row
  obtain ⟨left, leftExists⟩ := readoutIn_sound firstRun cell
  obtain ⟨right, rightExists⟩ := readoutIn_sound secondRun cell
  exact ⟨rfl, originalPair_at left right leftExists rightExists cell distinct claim_sound⟩

def Consequences (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (publication : Value) (published : PosteriorProjection) : Prop :=
  (∃ fit, SharedAgeFitPublication.Consequences ctx [histories.first, histories.second] publication fit) ∧
  InversePublication.decodePosterior ctx.resultBits histories.names pins publication = some published ∧
  ∃ prior, likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
    OriginalPair ctx.bits ctx.resultBits ctx.base histories.first.trajectory histories.second.trajectory
      ctx.registration (some ctx.groups) (physicalOutput ctx.packet) histories.first.name histories.second.name
      (PosteriorFor histories counts prior published)

structure CellConsequences (ctx : Context) (pins : PosteriorCustody) (histories : Histories)
    (counts : Counts) (publication : Value) (result : Replayed) : Prop where
  fit : SharedAgeFitPublication.Consequences ctx [histories.first, histories.second] publication result.fit
  posterior : Consequences ctx pins histories counts publication result.posterior
  registeredPrior : likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some result.prior
  distinct : histories.first.name ≠ histories.second.name
  weights : ∀ name ∈ histories.names, 0 ≤ weight result.prior name
  fittedAt : ∃ row ∈ result.cells,
    physicalOutput ctx.packet ∈ Icc (row.interval.1 : ℝ) (row.interval.2 : ℝ) ∧
    OriginalPair ctx.bits ctx.resultBits ctx.base histories.first.trajectory histories.second.trajectory
      ctx.registration (some ctx.groups) (physicalOutput ctx.packet) histories.first.name histories.second.name
      (fun readouts => ∀ name ∈ histories.names,
        MassBound (fittedBand histories counts row name) (fittedMass counts readouts name))

theorem replayWithCells_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {inner : List InnerAges} {publication : Value} {result : Replayed}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
      (E2EFossilPosterior.originalCountProduct counts.terms name))
    (accepted : replayWithCells ctx pins histories counts inner publication = some result) :
    CellConsequences ctx pins histories counts publication result := by
  unfold replayWithCells at accepted
  obtain ⟨fit, fitRun, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, historiesCheck, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨prior, priorRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, priorCheck, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨partition, grid, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨rows, run, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  cases rows with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨report, decoded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    obtain ⟨_, compared, returned⟩ := Option.bind_eq_some_iff.mp remaining
    have same : Replayed.mk fit prior first rest report = result := Option.some.inj returned
    subst result
    have agreement : report = summarize histories counts prior first rest := by
      by_contra wrong
      simp [guard, wrong] at compared
    have distinct : histories.first.name ≠ histories.second.name := by
      by_contra wrong
      simp [guard, wrong] at historiesCheck
    have weights : ∀ name ∈ histories.names, 0 ≤ weight prior name := by
      simpa [guard] using priorCheck
    obtain ⟨cell, member, bounded⟩ := (registeredDyadicCells_sound grid _).mpr (physicalOutput_mem fem)
    rw [← List.zipIdx_map_fst 0 partition] at member
    obtain ⟨key, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨row, listed, checked⟩ := forall2_left (mapM_some_relation (readCell ctx histories inner) run) present
    obtain ⟨interval, fitted⟩ :=
      readCell_pair checked bounded distinct (fun _ => fitted_mass_bounds distinct fossils)
    have verifiedFit := SharedAgeFitPublication.replay_sound fem fitRun
    refine ⟨verifiedFit, ⟨⟨fit, verifiedFit⟩, decoded, prior, priorRead, ?_⟩,
      priorRead, distinct, weights, ⟨row, listed, ?_, fitted⟩⟩
    · rw [agreement]
      exact fitted.imp (fun _ bounds => summarize_sound listed weights bounds)
    · simpa only [interval] using bounded

theorem replay_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {inner : List InnerAges} {publication : Value} {published : PosteriorProjection}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
      (E2EFossilPosterior.originalCountProduct counts.terms name))
    (accepted : replay ctx pins histories counts inner publication = some published) :
    Consequences ctx pins histories counts publication published := by
  obtain ⟨result, cells, same⟩ := Option.map_eq_some_iff.mp accepted
  rw [← same]
  exact (replayWithCells_sound fem fossils cells).posterior

/-- Bind the verified posterior to the same raw chronology, protocol,
individual fossil records and registered FEM/trajectory documents. -/
theorem original_registered_posterior {ctx : Context} {pins : PosteriorCustody}
    {histories : Histories} {counts : Counts} {inner : List InnerAges} {published : PosteriorProjection}
    {bytes : SharedAgeFitPublication.OriginalDocuments} {ids : OriginalIdentities}
    {numerical request registration affine basePublication inverse : Value}
    {claim : GeoLean.FEM.MixedSquareReplay.Claim} {r : RegisteredFEMPublication.Replay}
    {observationPins contextBytes observationContext fossils roster observations}
    (sources : SharedAgeFitPublication.SourceBinding ctx bytes ids [histories.first, histories.second]
      numerical request registration affine basePublication inverse claim r)
    (contextSource : Grammar.ByteDocument contextBytes observationContext)
    (observed : E2EObservationReplay.Checks observationPins ctx.protocol observationContext
      bytes.chronology fossils roster observations counts.terms counts.publication)
    (fitted : E2EFossilPosterior.FitChecks counts.publication counts.terms)
    (accepted : replay ctx pins histories counts inner inverse = some published) :
    Grammar.ByteDocument bytes.inverse inverse ∧
    E2EObservationReplay.FromOriginal observationPins bytes.protocol contextBytes bytes.chronology
      fossils counts.publication ∧
    Consequences ctx pins histories counts inverse published := by
  obtain ⟨original, _, _, countBounds⟩ :=
    E2EFossilPosterior.original_fitted_counts sources.protocolSource contextSource observed fitted
  refine ⟨sources.inverseSource, original, replay_sound ?_ (fun name _ => countBounds name) accepted⟩
  rw [← sources.bounds.1, ← sources.bounds.2]
  exact sources.fem.enclosures.continuumOutput

#print axioms replay_sound
#print axioms original_registered_posterior

end GeoLean.Dynamics.SharedAgePosteriorPublication
