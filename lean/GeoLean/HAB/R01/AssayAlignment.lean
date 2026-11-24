import GeoLean.General.ScientificTypes

/-! Passive sample metadata for the registered freshwater endpoints. The host
authenticates the original source identities and release signatures before
projecting the assay metadata. No concentration or biological model is used. -/
namespace GeoLean.HAB.R01.AssayAlignment

open GeoLean.General

inductive Role where
  | species
  | toxin
  deriving DecidableEq

def Role.format : Role → String
  | .species => "scicert-hab-species-observation/1"
  | .toxin => "scicert-hab-toxin-observation/1"

def Role.unit : Role → String
  | .species => "cells/L"
  | .toxin => "ug/L"

inductive AssayKind where
  | microscopy
  | molecularCellCount
  | toxinAssay
  deriving DecidableEq

def Role.allowedAssays : Role → List AssayKind
  | .species => [.microscopy, .molecularCellCount]
  | .toxin => [.toxinAssay]

structure SampleSupport where
  receiver : String
  epoch : String
  atSeconds : ℚ
  spatialSupport : String
  deriving DecidableEq

structure Endpoint where
  analyte : String
  method : SourceIndex
  issuer : String
  observation : SourceIndex
  release : SourceIndex
  deriving DecidableEq

structure Selection where
  version : String
  request : SourceIndex
  protocol : SourceIndex
  partition : SourceIndex
  receiverRun : SourceIndex
  prediction : SourceIndex
  support : SampleSupport
  reviewer : String
  issuedAt : ℕ
  runStart : ℕ
  runFinish : ℕ
  reviewAt : ℕ
  species : Endpoint
  toxin : Endpoint
  deriving DecidableEq

def Selection.endpoint (selection : Selection) : Role → Endpoint
  | .species => selection.species
  | .toxin => selection.toxin

def Selection.Valid (selection : Selection) : Prop :=
  selection.version = "geolean-hab-r01-assay-alignment/1" ∧
    selection.issuedAt < selection.runStart ∧ selection.runStart ≤ selection.runFinish ∧
    [selection.reviewer, selection.species.issuer, selection.toxin.issuer].Nodup

instance (selection : Selection) : Decidable selection.Valid := by
  unfold Selection.Valid
  infer_instance

structure Sample where
  protocol : SourceIndex
  support : SampleSupport
  role : Role
  format : String
  analyte : String
  method : SourceIndex
  kind : AssayKind
  unit : String
  observation : SourceIndex
  rawSource : SourceIndex
  release : SourceIndex
  issuer : String
  collectedAt : ℕ
  availableAt : ℕ
  attestedAt : ℕ
  deriving DecidableEq

def Sample.Binds (sample : Sample) (selection : Selection) (role : Role) : Prop :=
  let endpoint := selection.endpoint role
  sample.support = selection.support ∧ sample.role = role ∧ sample.format = role.format ∧
    sample.unit = role.unit ∧ sample.kind ∈ role.allowedAssays ∧ sample.protocol = selection.protocol ∧
    sample.analyte = endpoint.analyte ∧ sample.method = endpoint.method ∧ sample.issuer = endpoint.issuer ∧
    sample.observation = endpoint.observation ∧ sample.release = endpoint.release ∧
    selection.runFinish < sample.collectedAt ∧ sample.collectedAt ≤ sample.availableAt ∧
    sample.availableAt ≤ sample.attestedAt ∧ sample.attestedAt ≤ selection.reviewAt

instance (sample : Sample) (selection : Selection) (role : Role) : Decidable (sample.Binds selection role) := by
  unfold Sample.Binds
  infer_instance

structure SamplePair where
  species : Sample
  toxin : Sample
  deriving DecidableEq

def selectedDigests (selection : Selection) (pair : SamplePair) : List String :=
  [selection.request, selection.protocol, selection.partition, selection.receiverRun, selection.prediction,
    selection.species.method, selection.toxin.method, pair.species.observation, pair.toxin.observation,
    pair.species.release, pair.toxin.release, pair.species.rawSource, pair.toxin.rawSource].map SourceIndex.digest

def accepts (selection : Selection) (pair : SamplePair) : Bool :=
  decide (selection.Valid ∧ pair.species.Binds selection .species ∧ pair.toxin.Binds selection .toxin ∧
    (selectedDigests selection pair).Nodup)

theorem checked_alignment {selection : Selection} {pair : SamplePair}
    (accepted : accepts selection pair = true) :
    selection.Valid ∧ pair.species.Binds selection .species ∧ pair.toxin.Binds selection .toxin ∧
      pair.species.support = pair.toxin.support ∧ (selectedDigests selection pair).Nodup := by
  obtain ⟨valid, species, toxin, noAlias⟩ := of_decide_eq_true accepted
  exact ⟨valid, species, toxin, species.1.trans toxin.1.symm, noAlias⟩

theorem toxin_role_cannot_fill_species {selection : Selection} {pair : SamplePair}
    (wrongRole : pair.species.role = .toxin) : accepts selection pair = false := by
  cases accepted : accepts selection pair with
  | false => rfl
  | true =>
    have bound := (checked_alignment accepted).2.1.2.1
    rw [wrongRole] at bound
    cases bound

end GeoLean.HAB.R01.AssayAlignment
