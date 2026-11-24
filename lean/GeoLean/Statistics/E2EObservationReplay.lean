import GeoLean.Statistics.E2EChronologyObservations

/-! Bind the nominal-age and censored-count claims to the frozen wire protocol,
archived context and measured original CSVs. The probability statements use the
declared common-age draws and conditional count/classification law. -/
namespace GeoLean.Statistics.E2EObservationReplay

open GeoLean.Wire GeoLean.Wire.Fields
open E2EChronologyObservations E2EFossilCounts
open scoped BigOperators

structure SourcePins where
  protocol : String
  chronology : String
  fossils : String

private def objectFields : Value → Option (List (String × Value))
  | .object fields => some fields
  | _ => none

private def checkAttachment (container : Value) (listName name digest : String)
    (length : Nat) (mediaType : String := "text/csv") : Option Unit := do
  let fields ← objectFields container
  let .array items ← field? fields listName | none
  let parsed ← items.mapM objectFields
  let [item] := parsed.filter (fun item => ((field? item "id").bind (literal? name)).isSome) | none
  literal? digest (← field? item "sha256")
  literal? "controlled" (← field? item "origin")
  literal? mediaType (← field? item "media_type")
  let size ← natural? length (← field? item "bytes")
  guard (size = length)

private def checkContextProtocol (protocolDigest : String) (protocol context : Value) : Option Unit := do
  let protocolFields ← objectFields protocol
  let contextFields ← objectFields context
  let published ← object? ["identity", "source_sha256"] (← field? contextFields "protocol")
  let declared ← object? ["algorithm", "digest"] (← field? protocolFields "identity")
  literal? "scicert-canonical-json-sha256-domain" (← field? declared "algorithm")
  let .string declaredDigest ← field? declared "digest" | none
  literal? declaredDigest (← field? published "identity")
  literal? protocolDigest (← field? published "source_sha256")

/-- The three SHA-256 arguments are supplied by measuring the original
buffers. Lean checks their exact associations and the attachment sizes. -/
def checkSources (pins : SourcePins) (protocol context : Value)
    (chronology fossils : List UInt8) : Option Unit := do
  checkContextProtocol pins.protocol protocol context
  let contextFields ← objectFields context
  checkAttachment protocol "inputs" "chronology" pins.chronology chronology.length
  checkAttachment protocol "inputs" "fossil-counts" pins.fossils fossils.length
  checkAttachment (← field? contextFields "source") "attachments" "chronology" pins.chronology
    chronology.length

/-- Associate measured original model and readout digests with the same
frozen observational protocol. -/
def checkAffineSources (protocol : Value) (sourceDigest readingsDigest : String)
    (source readings : List UInt8) : Option Unit := do
  checkAttachment protocol "inputs" "affine-source" sourceDigest source.length "application/json"
  checkAttachment protocol "inputs" "affine-observations" readingsDigest readings.length

/-- Check the same measured affine files in both the frozen protocol and
the scientific context before interpreting their model-clock records. -/
def checkAffineContextSources (protocolDigest sourceDigest readingsDigest : String)
    (protocol context : Value) (source readings : List UInt8) : Option Unit := do
  checkContextProtocol protocolDigest protocol context
  checkAffineSources protocol sourceDigest readingsDigest source readings
  let fields ← objectFields context
  let manifest ← field? fields "source"
  checkAttachment manifest "attachments" "affine-source" sourceDigest source.length "application/json"
  checkAttachment manifest "attachments" "affine-observations" readingsDigest readings.length

/-- Select the conditional publication with only the frozen observation
uncertainties. Other uncertainty models require their own proof. -/
def checkUncertainty (protocol : Value) : Option Unit := do
  let fields ← objectFields protocol
  let laws ← objectFields (← field? fields "observation_laws")
  literal? "Only the explicitly frozen chronology, censoring, preservation, detection and classification laws; no unregistered Gaussian error."
    (← field? laws "measurement_uncertainty")

structure DateSummary where
  group : String
  size : Nat
  mass : ℚ
  meanBP : ℚ
  meanCE : ℚ
  variance : ℚ
  deriving DecidableEq, Repr

def DateSummary.ofGroup (group : DateGroup) : DateSummary :=
  ⟨group.name, group.size, group.ageMass, group.mean, EpochFrame.calendarYear group.mean, group.variance⟩

structure CountBand where
  observation : String
  history : String
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def CountBand.key (band : CountBand) : String × String := (band.observation, band.history)

def CountBand.Covers (band : CountBand) (terms : List Term) : Prop :=
  0 ≤ band.lower ∧ band.lower ≤ (observationBand terms band.key).1 ∧
    (observationBand terms band.key).2 ≤ band.upper

instance (band : CountBand) (terms : List Term) : Decidable (band.Covers terms) := by
  unfold CountBand.Covers
  infer_instance

theorem CountBand.sound {band : CountBand} {terms : List Term}
    (valid : ∀ t ∈ terms, t.Valid) (covers : band.Covers terms) :
    (band.lower : ℝ) ≤ observationLikelihood terms band.key ∧
      observationLikelihood terms band.key ≤ (band.upper : ℝ) := by
  obtain ⟨lo, hi⟩ := observationBand_sound terms band.key valid
  exact ⟨(show (band.lower : ℝ) ≤ _ by exact_mod_cast covers.2.1).trans lo,
    hi.trans (by exact_mod_cast covers.2.2)⟩

structure Publication where
  dates : List DateSummary
  temporalTargets : List (String × String)
  countBands : List CountBand

structure Checks (pins : SourcePins) (protocol context : Value) (chronology fossils : List UInt8)
    (roster : Roster) (observations : List OriginalCountRow) (terms : List Term)
    (publication : Publication) : Prop where
  sources : checkSources pins protocol context chronology fossils = some ()
  uncertainty : checkUncertainty protocol = some ()
  dateRoster : reconstruct protocol chronology = some roster
  fossilRoster : readOriginalRoster fossils = some observations
  joined : comesFrom roster observations = true
  temporalFrame : EpochFrame.replay context roster = some publication.temporalTargets
  dateSummaries : roster.groups.map DateSummary.ofGroup = publication.dates
  countTerms : reconstructValues protocol fossils = some terms
  completeBands : publication.countBands.map CountBand.key = observedKeys terms
  validTerms : ∀ i : Fin terms.length, (terms.get i).Valid
  covers : ∀ i : Fin publication.countBands.length, (publication.countBands.get i).Covers terms

structure Replayed where
  roster : Roster
  observations : List OriginalCountRow
  terms : List Term

/-- Reconstruct the observation and latent count rosters from the submitted
records, and validate the requested summaries and count bands. -/
def replay (pins : SourcePins) (protocol context : Value) (chronology fossils : List UInt8)
    (publication : Publication) : Option Replayed := do
  checkSources pins protocol context chronology fossils
  checkUncertainty protocol
  let roster ← reconstruct protocol chronology
  let observations ← readOriginalRoster fossils
  guard (comesFrom roster observations)
  let targets ← EpochFrame.replay context roster
  guard (targets = publication.temporalTargets ∧ roster.groups.map DateSummary.ofGroup = publication.dates)
  let terms ← reconstructValues protocol fossils
  guard (publication.countBands.map CountBand.key = observedKeys terms)
  guard (terms.all (fun term => decide term.Valid) ∧
    publication.countBands.all (fun band => decide (band.Covers terms)))
  return ⟨roster, observations, terms⟩

theorem replay_sound {pins protocol context chronology fossils publication result}
    (accepted : replay pins protocol context chronology fossils publication = some result) :
    Checks pins protocol context chronology fossils result.roster result.observations result.terms publication := by
  unfold replay at accepted
  obtain ⟨_, sources, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, uncertainty, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨roster, dates, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨observations, countRows, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, joined, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨targets, temporal, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, summaries, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨terms, counted, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, complete, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, bands, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk roster observations terms = result := Option.some.inj returned
  subst result
  have matched : targets = publication.temporalTargets ∧ roster.groups.map DateSummary.ofGroup = publication.dates := by
    simpa [guard] using summaries
  have validated : (∀ t ∈ terms, t.Valid) ∧ (∀ band ∈ publication.countBands, band.Covers terms) := by
    simpa [guard] using bands
  exact ⟨by simpa using sources, by simpa using uncertainty, dates, countRows, by simpa [guard] using joined,
    temporal.trans (congrArg some matched.1), matched.2, counted, by simpa [guard] using complete,
    fun i => validated.1 _ (List.get_mem terms i), fun i => validated.2 _ (List.get_mem publication.countBands i)⟩

structure Consequences (roster : Roster) (observations : List OriginalCountRow) (terms : List Term)
    (publication : Publication) : Prop where
  joined : ∀ fossil ∈ observations, ∃ date ∈ roster.rows,
    date.name = fossil.observation.ageGroup ∧ date.group.partition = fossil.observation.partition
  calendarMean : ∀ g ∈ roster.groups,
    (∑ i ∈ Finset.range g.size, EpochFrame.calendarYear ((g.lower : ℚ) + (i : ℚ))) / (g.size : ℚ) =
      EpochFrame.calendarYear g.mean
  sharedCovariance : ∀ weights : Fin roster.rows.length → ℚ,
    0 ≤ ∑ i, ∑ j, weights i * weights j *
      registeredPairCovariance (roster.rows.get i).group (roster.rows.get j).group
  countLikelihoods : ∀ band ∈ publication.countBands,
    (band.lower : ℝ) ≤ observationLikelihood terms band.key ∧
      observationLikelihood terms band.key ≤ (band.upper : ℝ)

def FromOriginal (pins : SourcePins) (protocolBytes contextBytes chronology fossils : List UInt8)
    (publication : Publication) : Prop :=
  ∃ protocol context roster observations terms,
    Grammar.ByteDocument protocolBytes protocol ∧ Grammar.ByteDocument contextBytes context ∧
    Checks pins protocol context chronology fossils roster observations terms publication ∧
    Consequences roster observations terms publication

theorem original_observations {pins protocolBytes contextBytes protocol context chronology fossils
    roster observations terms publication}
    (protocolSource : Grammar.ByteDocument protocolBytes protocol)
    (contextSource : Grammar.ByteDocument contextBytes context)
    (checked : Checks pins protocol context chronology fossils roster observations terms publication) :
    FromOriginal pins protocolBytes contextBytes chronology fossils publication := by
  refine ⟨protocol, context, roster, observations, terms, protocolSource, contextSource, checked,
    comesFrom_sound checked.joined, fun g _ => EpochFrame.calendar_mean_formula g,
    registeredCovariance_psd (fun i => (roster.rows.get i).group), ?_⟩
  intro band present
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp present
  apply CountBand.sound (covers := checked.covers i)
  intro t termPresent
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp termPresent
  exact checked.validTerms j

/-- The same dating and likelihood conclusions use the count and censoring
cells of the originally decoded specimens, in their original row order. -/
def FossilCountCorrespondence (protocolBytes chronology fossils : List UInt8)
    (publication : Publication) : Prop :=
  ∃ protocol roster observations terms cells,
    Grammar.ByteDocument protocolBytes protocol ∧
    reconstruct protocol chronology = some roster ∧
    readOriginalRoster fossils = some observations ∧
    reconstructValues protocol fossils = some terms ∧
    originalCountCells fossils = some cells ∧
    List.Forall₂ (fun input (row : OriginalCountRow) => row.SourceCells input) cells observations ∧
    Consequences roster observations terms publication

theorem FromOriginal.fossil_count_correspondence {pins protocolBytes contextBytes chronology fossils publication}
    (verified : FromOriginal pins protocolBytes contextBytes chronology fossils publication) :
    FossilCountCorrespondence protocolBytes chronology fossils publication := by
  obtain ⟨protocol, _, roster, observations, terms, protocolSource, _, checked, conclusions⟩ := verified
  obtain ⟨cells, decoded, sources⟩ := readOriginalRoster_sourceCells checked.fossilRoster
  exact ⟨protocol, roster, observations, terms, cells, protocolSource, checked.dateRoster,
    checked.fossilRoster, checked.countTerms, decoded, sources, conclusions⟩

#print axioms CountBand.sound
#print axioms replay_sound
#print axioms original_observations
#print axioms FromOriginal.fossil_count_correspondence

end GeoLean.Statistics.E2EObservationReplay
