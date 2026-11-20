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

/-- The three SHA-256 arguments are supplied by measuring the original
buffers. Lean checks their exact associations and the attachment sizes. -/
def checkSources (pins : SourcePins) (protocol context : Value)
    (chronology fossils : List UInt8) : Option Unit := do
  let protocolFields ← objectFields protocol
  let contextFields ← objectFields context
  let published ← object? ["identity", "source_sha256"] (← field? contextFields "protocol")
  let declared ← object? ["algorithm", "digest"] (← field? protocolFields "identity")
  literal? "scicert-canonical-json-sha256-domain" (← field? declared "algorithm")
  let .string declaredDigest ← field? declared "digest" | none
  literal? declaredDigest (← field? published "identity")
  literal? pins.protocol (← field? published "source_sha256")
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

#print axioms CountBand.sound
#print axioms original_observations

end GeoLean.Statistics.E2EObservationReplay
