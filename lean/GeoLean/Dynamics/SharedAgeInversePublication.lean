import GeoLean.Dynamics.SharedAgeDifferencePublication
import GeoLean.Dynamics.SharedAgeOrderingPublication

/-! Replay the four fitted shared-age sections of one original inverse report
using one registered FEM output, one fit replay and one set of posterior cells. -/
namespace GeoLean.Dynamics.SharedAgeInversePublication

open GeoLean.Wire
open GeoLean.Statistics
open GeoLean.UQ.CalibratedPosteriorBounds (MassBound)
open FEMForcingTransfer (QoI)
open ForcedSharedAgeSupport (OriginalIdentities)
open ForcedSharedAgeSupport.InversePublication (PosteriorCustody)
open SharedAgeFitPublication (Context)
open SharedAgePosteriorPublication (Histories Counts InnerAges replayWithCells replayWithCells_sound)

structure Projection where
  fit : ForcedSharedAgeSupport.InversePublication.Projection
  posterior : ForcedSharedAgeSupport.InversePublication.PosteriorProjection
  ordering : ForcedSharedAgeSupport.AgeOrderingPublication.Projection
  differences : ForcedSharedAgeSupport.AgeDifferencePublication.Projection
  deriving DecidableEq

def replay (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (publication : Value) : Option Projection := do
  let posterior ← replayWithCells ctx pins histories counts ages publication
  let ordering ← SharedAgeOrderingPublication.replayFromPosterior ctx pins histories counts ages posterior publication
  let differences ← SharedAgeDifferencePublication.replayFromFit ctx [histories.first, histories.second]
    posterior.fit publication
  return ⟨posterior.fit, posterior.posterior, ordering, differences⟩

structure OriginalReplay where
  document : Value
  projection : Projection

def replayBytes (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (original : List UInt8) (limits : Limits := {}) : Option OriginalReplay :=
  Fields.decodeBytes (fun document =>
    (replay ctx pins histories counts ages document).map (OriginalReplay.mk document)) original limits

structure Consequences (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (publication : Value) (result : Projection) : Prop where
  fit : SharedAgeFitPublication.Consequences ctx [histories.first, histories.second] publication result.fit
  posterior : SharedAgePosteriorPublication.Consequences ctx pins histories counts publication result.posterior
  ordering : SharedAgeOrderingPublication.Consequences ctx histories counts result.ordering
  differences : SharedAgeDifferencePublication.Consequences ctx [histories.first, histories.second]
    publication result.differences

theorem replay_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {ages : List InnerAges} {publication : Value} {result : Projection}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
        (E2EFossilPosterior.originalCountProduct counts.terms name))
    (accepted : replay ctx pins histories counts ages publication = some result) :
    Consequences ctx pins histories counts publication result := by
  unfold replay at accepted
  obtain ⟨posterior, fitted, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨ordering, ordered, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨differences, enclosed, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Projection.mk posterior.fit posterior.posterior ordering differences = result :=
    Option.some.inj returned
  subst result
  have checked := replayWithCells_sound fem fossils fitted
  exact ⟨checked.fit, checked.posterior, SharedAgeOrderingPublication.replayFromPosterior_sound checked ordered,
    SharedAgeDifferencePublication.replayFromFit_sound fem checked.fit enclosed⟩

theorem replayBytes_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {ages : List InnerAges} {raw : List UInt8} {limits : Limits} {result : OriginalReplay}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
        (E2EFossilPosterior.originalCountProduct counts.terms name))
    (accepted : replayBytes ctx pins histories counts ages raw limits = some result) :
    Grammar.ByteDocument raw result.document ∧ Grammar.Admissible limits raw result.document ∧
    Consequences ctx pins histories counts result.document result.projection := by
  unfold replayBytes at accepted
  obtain ⟨doc, grammar, admissible, decoded⟩ := Fields.decodeBytes_sound accepted
  obtain ⟨projection, replayed, returned⟩ := Option.map_eq_some_iff.mp decoded
  subst result
  exact ⟨grammar, admissible, replay_sound fem fossils replayed⟩

/-- Bind the four sections of the exact original inverse bytes to the registered
FEM and trajectories and to the same chronology and individual fossil counts. -/
theorem original_registered_inverse {ctx : Context} {pins : PosteriorCustody}
    {histories : Histories} {counts : Counts} {ages : List InnerAges} {limits : Limits} {result : OriginalReplay}
    {bytes : SharedAgeFitPublication.OriginalDocuments} {ids : OriginalIdentities}
    {numerical request registration affine basePublication : Value}
    {claim : GeoLean.FEM.MixedSquareReplay.Claim} {r : RegisteredFEMPublication.Replay}
    {observationPins contextBytes observationContext fossils roster observations}
    (sources : SharedAgeFitPublication.SourceBinding ctx bytes ids [histories.first, histories.second]
      numerical request registration affine basePublication result.document claim r)
    (contextSource : Grammar.ByteDocument contextBytes observationContext)
    (observed : E2EObservationReplay.Checks observationPins ctx.protocol observationContext
      bytes.chronology fossils roster observations counts.terms counts.publication)
    (fitted : E2EFossilPosterior.FitChecks counts.publication counts.terms)
    (accepted : replayBytes ctx pins histories counts ages bytes.inverse limits = some result) :
    Grammar.ByteDocument bytes.inverse result.document ∧ Grammar.Admissible limits bytes.inverse result.document ∧
    E2EObservationReplay.FromOriginal observationPins bytes.protocol contextBytes bytes.chronology
      fossils counts.publication ∧ Consequences ctx pins histories counts result.document result.projection := by
  obtain ⟨original, _, _, countBounds⟩ :=
    E2EFossilPosterior.original_fitted_counts sources.protocolSource contextSource observed fitted
  have fem : QoI ctx.packet ctx.lower ctx.upper := by
    rw [← sources.bounds.1, ← sources.bounds.2]
    exact sources.fem.enclosures.continuumOutput
  obtain ⟨parsed, admissible, verified⟩ := replayBytes_sound fem (fun name _ => countBounds name) accepted
  exact ⟨parsed, admissible, original, verified⟩

#print axioms replay_sound
#print axioms replayBytes_sound
#print axioms original_registered_inverse

end GeoLean.Dynamics.SharedAgeInversePublication
