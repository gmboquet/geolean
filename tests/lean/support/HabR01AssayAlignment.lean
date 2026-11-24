import GeoLean.HAB.R01.AssayAlignment

namespace GeoLean.HabR01AssayFixture

open GeoLean.General GeoLean.HAB.R01.AssayAlignment

private def source (name : String) : SourceIndex := ⟨"fixture:" ++ name, name.utf8ByteSize⟩

def selection : Selection where
  version := "geolean-hab-r01-assay-alignment/1"
  request := source "request"
  protocol := source "protocol"
  partition := source "partition"
  receiverRun := source "receiving-run"
  prediction := source "prediction"
  support := ⟨"fixture receiver", "fixture epoch", 7 / 3, "fixed collection patch"⟩
  reviewer := "adopting reviewer"
  issuedAt := 1
  runStart := 2
  runFinish := 3
  reviewAt := 10
  species := ⟨"selected taxon", source "species-method", "species observer",
    source "species-observation", source "species-release"⟩
  toxin := ⟨"selected analyte", source "toxin-method", "toxin observer",
    source "toxin-observation", source "toxin-release"⟩

private def sample (role : Role) (kind : AssayKind) (raw : SourceIndex)
    (collectedAt availableAt attestedAt : ℕ) : Sample :=
  let target := selection.endpoint role
  ⟨selection.protocol, selection.support, role, role.format, target.analyte, target.method, kind, role.unit,
    target.observation, raw, target.release, target.issuer, collectedAt, availableAt, attestedAt⟩

def samples : SamplePair :=
  ⟨sample .species .microscopy (source "species-raw") 4 5 7,
    sample .toxin .toxinAssay (source "toxin-raw") 4 6 8⟩

theorem exact_independent_assay_pair_is_admitted : accepts selection samples = true := by decide +kernel

theorem same_support_retains_both_bound_roles :
    samples.species.Binds selection .species ∧ samples.toxin.Binds selection .toxin ∧
    samples.species.support = samples.toxin.support ∧ (selectedDigests selection samples).Nodup :=
  (checked_alignment exact_independent_assay_pair_is_admitted).2

#print axioms exact_independent_assay_pair_is_admitted
#print axioms same_support_retains_both_bound_roles

end GeoLean.HabR01AssayFixture
