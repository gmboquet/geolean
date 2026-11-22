import GeoLean.General.ScientificTypes
import Mathlib.Data.List.Dedup

/-! Exact original proxy products and shared physical and scientific lineage. -/
namespace GeoLean.Statistics.JointProxyInference

open GeoLean.General (SourceIndex)

structure Scope where
  study : SourceIndex
  candidate : SourceIndex
  law : SourceIndex
  procedure : SourceIndex
  selectionRule : SourceIndex
  deriving DecidableEq

structure Origin where
  archive : SourceIndex
  specimen : SourceIndex
  site : SourceIndex
  deriving DecidableEq

def Origin.SamePhysical (first second : Origin) : Prop :=
  first.archive = second.archive ∨ first.specimen = second.specimen

instance (first second : Origin) : Decidable (first.SamePhysical second) := by
  unfold Origin.SamePhysical
  infer_instance

structure Lineage where
  origin : Origin
  proxyFamily : SourceIndex
  dating : SourceIndex
  chronology : SourceIndex
  calibration : SourceIndex
  forcing : SourceIndex
  modelAncestry : SourceIndex
  deriving DecidableEq

structure Product where
  original : SourceIndex
  lineage : Lineage
  unit : SourceIndex
  deriving DecidableEq

structure Use where
  attempt : SourceIndex
  product : SourceIndex
  inference : SourceIndex
  deriving DecidableEq

structure Roster where
  originals : Scope
  development : List Origin
  protectedProducts : List Product
  uses : List Use
  deriving DecidableEq

def Roster.productOriginals (selected : Roster) : List SourceIndex :=
  selected.protectedProducts.map Product.original

def Roster.unitOriginals (selected : Roster) : List SourceIndex :=
  (selected.protectedProducts.map Product.unit).dedup

def Roster.effectiveUnits (selected : Roster) : ℕ :=
  selected.unitOriginals.length

def Roster.Valid (selected : Roster) : Prop :=
  selected.protectedProducts ≠ [] ∧ selected.productOriginals.Nodup ∧
    selected.uses ≠ [] ∧ (selected.uses.map Use.attempt).Nodup ∧
    (∀ use ∈ selected.uses, use.product ∈ selected.productOriginals) ∧
    (∀ product ∈ selected.protectedProducts, ∀ development ∈ selected.development,
      ¬ product.lineage.origin.SamePhysical development) ∧
    (∀ product ∈ selected.protectedProducts, ∀ other ∈ selected.protectedProducts,
      product.lineage.origin.SamePhysical other.lineage.origin → product.unit = other.unit)

instance (selected : Roster) : Decidable selected.Valid := by
  unfold Roster.Valid
  infer_instance

theorem Roster.same_archive_or_specimen_same_unit {selected : Roster} (valid : selected.Valid)
    {first second : Product} (first_enrolled : first ∈ selected.protectedProducts)
    (second_enrolled : second ∈ selected.protectedProducts)
    (same : first.lineage.origin.SamePhysical second.lineage.origin) : first.unit = second.unit :=
  valid.2.2.2.2.2.2 first first_enrolled second second_enrolled same

theorem Roster.reencoding_preserves_unit_roster {selected : Roster} (valid : selected.Valid)
    {first reencoded : Product} (first_enrolled : first ∈ selected.protectedProducts)
    (reencoded_enrolled : reencoded ∈ selected.protectedProducts)
    (same : reencoded.lineage.origin.SamePhysical first.lineage.origin) :
    (reencoded.unit :: selected.protectedProducts.map Product.unit).dedup = selected.unitOriginals := by
  have exactUnit := Roster.same_archive_or_specimen_same_unit valid reencoded_enrolled first_enrolled same
  apply List.dedup_cons_of_mem
  exact List.mem_map.mpr ⟨first, first_enrolled, exactUnit.symm⟩

theorem Roster.protected_origin_excludes_development {selected : Roster} (valid : selected.Valid)
    {product : Product} (enrolled : product ∈ selected.protectedProducts)
    {development : Origin} (prepared : development ∈ selected.development) :
    ¬ product.lineage.origin.SamePhysical development :=
  valid.2.2.2.2.2.1 product enrolled development prepared

theorem Roster.exact_product_for_use {selected : Roster} (valid : selected.Valid)
    {use : Use} (enrolled : use ∈ selected.uses) :
    ∃! product, product ∈ selected.protectedProducts ∧ product.original = use.product := by
  obtain ⟨product, present, original⟩ := List.mem_map.mp (valid.2.2.2.2.1 use enrolled)
  refine ⟨product, ⟨present, original⟩, ?_⟩
  intro alternate exactMatch
  exact List.inj_on_of_nodup_map valid.2.1 exactMatch.1 present (exactMatch.2.trans original.symm)

#print axioms Roster.same_archive_or_specimen_same_unit
#print axioms Roster.reencoding_preserves_unit_roster
#print axioms Roster.protected_origin_excludes_development
#print axioms Roster.exact_product_for_use

end GeoLean.Statistics.JointProxyInference
