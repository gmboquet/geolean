import GeoLean.Proof.OneStrataReference

namespace OneStrataArchivePositive

open GeoLean.Proof.OneStrataUseSource (DescriptiveReport)
open GeoLean.Proof.OneStrataReference (BedDisclosure Marker)

def bytes (text : String) := text.toUTF8.data.toList

def request := bytes (include_str "section-request.json")
def originalSection := bytes (include_str "precomputed.json")
def metadata := bytes (include_str "metadata.json")
def reference := bytes (include_str "meishan_ash_beds.csv")

def requestPin := "sha256:018b956f5ff487a8d76f3bd3039bef830e79ff30b557c8f224a5eaf1e55776fe"
def sectionPin := "sha256:1c3af7cbb52ac37a6acded134ecb4216a268f94af3499bd83affcf675d533f87"
def metadataPin := "sha256:1054092830a3f7ac248b8ac4f6023044cb845174e800612809a0b211efe0dde5"
def referencePin := "sha256:4f22da968ae738853da794318e01c9c14d7c3c00db70f0e56ec70d09d560600f"

/-- The fixture runner checks the SHA-256 of each input before Lean compilation.
The finite hasher below admits exactly the four fixture byte strings. -/
def hashKnown (raw : List UInt8) : String :=
  (([(request, requestPin), (originalSection, sectionPin), (metadata, metadataPin),
    (reference, referencePin)].find? fun item => item.1 == raw).map Prod.snd).getD ""

def limits : GeoLean.Wire.Limits := ⟨4194304, 32, 100000, 4096⟩

def selected := GeoLean.Proof.OneStrataUseSource.bind hashKnown requestPin request originalSection metadata limits

def archiveResult := do
  let checked ← selected
  let trajectory ← checked.trajectory
  let direct : DescriptiveReport ← checked.descriptive
  let admitted ← GeoLean.Proof.OneStrataReference.bind checked reference
  let bedMatches := admitted.disclosure.map fun (row : BedDisclosure) =>
    (row.sample.bed, row.possibleInputMatches.map fun (marker : Marker) =>
      (marker.position, marker.sameAtPublishedPrecision))
  return (trajectory.positions, trajectory.passes, trajectory.rawReversals, trajectory.windowMisses,
    direct.settings.intervalAlpha, direct.profileIntervalMatches, bedMatches)

def expected : Option (Nat × Bool × List Nat × List Nat × ℚ × Option Bool × List (Nat × List (Nat × Bool))) :=
  some (90, true, [], [9, 12, 21, 24, 25, 26, 44, 50, 56, 63, 77, 79, 81, 83], 99 / 100,
    some true, [(22, [(4, true)]), (25, [(46, true)]), (28, [(72, true)]), (33, []), (34, [])])

#guard archiveResult == expected

#print axioms GeoLean.Proof.OneStrataUseSource.CheckedSection.trajectory_originals
#print axioms GeoLean.Proof.OneStrataUseSource.CheckedSection.descriptive_originals
#print axioms GeoLean.Proof.OneStrataReference.CheckedReference.disclosure_originals

end OneStrataArchivePositive
