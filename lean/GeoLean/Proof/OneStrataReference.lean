import GeoLean.Proof.OneStrataUseSource

/-! Original Meishan ash dates and their disclosed overlap with OneStrata inputs. -/
namespace GeoLean.Proof.OneStrataReference

open GeoLean.Proof.ControlledStudyOriginals (Pinned)
open OneStrataUseSource (CheckedSection Section Position)

def archiveDigest := "sha256:4f22da968ae738853da794318e01c9c14d7c3c00db70f0e56ec70d09d560600f"

private def header :=
  "bed,sample_id,age_ma,analytical_2sigma_ma,second_reported_uncertainty_ma,included_zircons,mswd"

private def sampleKey (text : String) : String :=
  String.mk ((text.toList.map Char.toLower).filter fun c =>
    ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9'))

structure Sample where
  bed : Nat
  id : String
  age : ℚ
  analyticalTwoSigma : ℚ
  secondReportedUncertainty : ℚ
  includedZircons : Nat
  mswd : ℚ
  deriving DecidableEq

private def decimal? (text : String) : Option ℚ := do
  let .number value ← OneStrataDecimal.decodeBytes text.toUTF8.data.toList ⟨64, 1, 1, 64⟩
    | none
  some value

private def sample? (line : String) : Option Sample := do
  let [bed, id, age, analytical, second, zircons, mswd] := line.splitOn "," | none
  unless !((sampleKey id).isEmpty) do none
  let age ← decimal? age
  let analytical ← decimal? analytical
  let second ← decimal? second
  let zircons ← zircons.toNat?
  let mswd ← decimal? mswd
  unless 0 < age && 0 ≤ analytical && 0 ≤ second && 0 < zircons && 0 ≤ mswd do none
  some ⟨← bed.toNat?, id, age, analytical, second, zircons, mswd⟩

def decode (raw : List UInt8) : Option (List Sample) := do
  unless raw.length ≤ 4096 && raw.all (· < 128) do none
  let csv := String.mk (raw.map fun byte => Char.ofNat byte.toNat)
  let [first, a, b, c, d, e, last] := csv.splitOn "\n" | none
  unless first == header && last.isEmpty do none
  let samples ← [a, b, c, d, e].mapM sample?
  unless samples.map Sample.bed == [22, 25, 28, 33, 34] &&
      (samples.map fun sample => sampleKey sample.id).eraseDups.length == samples.length do none
  some samples

structure Marker where
  position : Nat
  label : String
  pointWindow : Option ℚ
  sameAtPublishedPrecision : Bool
  deriving DecidableEq

def withinPublishedPrecision (point age : ℚ) : Bool :=
  decide (|point - age| < 1 / 2000)

theorem withinPublishedPrecision_iff (point age : ℚ) :
    withinPublishedPrecision point age = true ↔ |point - age| < 1 / 2000 := by
  simp [withinPublishedPrecision]

private def pointWindow? (position : Position) : Option ℚ := do
  let window ← position.suppliedWindow
  if window.lower = window.upper then some window.lower else none

def possibleMarker (sample : Sample) (position : Position) : Option Marker := do
  let stem := "age_ms_".toList
  let label := position.label.toList
  unless label.take stem.length == stem do none
  unless sampleKey (String.mk (label.drop stem.length)) == sampleKey sample.id do none
  let point := pointWindow? position
  some ⟨position.index, position.label, point,
    point.any (fun value => withinPublishedPrecision value sample.age)⟩

structure BedDisclosure where
  sample : Sample
  possibleInputMatches : List Marker
  deriving DecidableEq

def disclose (samples : List Sample) (checked : Section) : List BedDisclosure :=
  samples.map fun sample => ⟨sample, checked.positions.filterMap (possibleMarker sample)⟩

structure CheckedReference {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) (raw : List UInt8) where
  samples : List Sample
  archivePinned : Pinned hash raw archiveDigest
  archiveRead : decode raw = some samples
  profile : checked.observed.profile = "SE202212020604733" ∧ checked.observed.name = "Meishan D"

def bind {hash selected request sectionRaw service limits}
    (checked : CheckedSection hash selected request sectionRaw service limits) (raw : List UInt8) :
    Option (CheckedReference checked raw) := do
  let .isTrue archivePinned := inferInstanceAs (Decidable (Pinned hash raw archiveDigest)) | none
  let ⟨samples, archiveRead⟩ ← (decode raw).attach
  if profile : checked.observed.profile = "SE202212020604733" ∧ checked.observed.name = "Meishan D" then
    some ⟨samples, archivePinned, archiveRead, profile⟩
  else none

def CheckedReference.disclosure {hash selected request sectionRaw service limits}
    {checked : CheckedSection hash selected request sectionRaw service limits} {raw}
    (reference : CheckedReference checked raw) : List BedDisclosure :=
  disclose reference.samples checked.observed

theorem CheckedReference.disclosure_originals {hash selected request sectionRaw service limits}
    {checked : CheckedSection hash selected request sectionRaw service limits} {raw}
    (reference : CheckedReference checked raw) :
    Pinned hash request selected ∧ Pinned hash sectionRaw checked.target.sectionDigest ∧
    Pinned hash service checked.target.metadataDigest ∧ Pinned hash raw archiveDigest ∧
    checked.observed.profile = "SE202212020604733" ∧ checked.observed.name = "Meishan D" ∧
    (∃ samples, decode raw = some samples ∧ reference.disclosure = disclose samples checked.observed) :=
  ⟨checked.requestPinned, checked.sectionPinned, checked.servicePinned, reference.archivePinned,
    reference.profile.1, reference.profile.2, reference.samples, reference.archiveRead, rfl⟩

end GeoLean.Proof.OneStrataReference
