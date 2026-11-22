import GeoLean.General.ScientificTypes
import Mathlib.Data.List.Dedup
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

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

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Band.Ordered (band : Band) : Prop := band.lower ≤ band.upper

instance (band : Band) : Decidable band.Ordered := by unfold Band.Ordered; infer_instance

def Band.Contains (band : Band) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

inductive Reading where
  | point (value : ℚ)
  | range (band : Band)
  | atMost (upper : ℚ)
  | atLeast (lower : ℚ)
  | missing
  deriving DecidableEq

def Reading.lower : Reading → Option ℚ
  | .point value | .atLeast value => some value
  | .range band => some band.lower
  | .atMost _ | .missing => none

def Reading.upper : Reading → Option ℚ
  | .point value | .atMost value => some value
  | .range band => some band.upper
  | .atLeast _ | .missing => none

def Reading.Valid : Reading → Prop
  | .range band => band.Ordered
  | _ => True

instance (reading : Reading) : Decidable reading.Valid := by
  cases reading <;> unfold Reading.Valid <;> infer_instance

def Reading.Contains (reading : Reading) (raw : ℝ) : Prop :=
  (∀ lower ∈ reading.lower.toList, (lower : ℝ) ≤ raw) ∧
    (∀ upper ∈ reading.upper.toList, raw ≤ (upper : ℝ))

def Reading.informative : Reading → Bool
  | .missing => false
  | _ => true

structure Transfer where
  window : Band
  slope : ℚ
  intercept : ℚ
  calibrationError : ℚ
  forcingError : ℚ
  ancestryError : ℚ
  instrumentError : ℚ
  deriving DecidableEq

def Transfer.Valid (transfer : Transfer) : Prop :=
  transfer.window.Ordered ∧ 0 ≤ transfer.calibrationError ∧ 0 ≤ transfer.forcingError ∧
    0 ≤ transfer.ancestryError ∧ 0 ≤ transfer.instrumentError

instance (transfer : Transfer) : Decidable transfer.Valid := by
  unfold Transfer.Valid
  infer_instance

def Transfer.radius (transfer : Transfer) : ℚ :=
  transfer.calibrationError + transfer.forcingError + transfer.ancestryError + transfer.instrumentError

def Transfer.signal (transfer : Transfer) (age : ℝ) : ℝ :=
  (transfer.slope : ℝ) * age + (transfer.intercept : ℝ)

def Transfer.ageImage (transfer : Transfer) : Band :=
  let left := transfer.slope * transfer.window.lower + transfer.intercept
  let right := transfer.slope * transfer.window.upper + transfer.intercept
  ⟨min left right, max left right⟩

theorem Transfer.age_image_contains {transfer : Transfer} {age : ℝ}
    (included : transfer.window.Contains age) : transfer.ageImage.Contains (transfer.signal age) := by
  let left := (transfer.slope : ℝ) * (transfer.window.lower : ℝ) + (transfer.intercept : ℝ)
  let right := (transfer.slope : ℝ) * (transfer.window.upper : ℝ) + (transfer.intercept : ℝ)
  have destination : (min left right ≤ transfer.signal age ∧ transfer.signal age ≤ max left right) →
      transfer.ageImage.Contains (transfer.signal age) := by
    intro extremes
    simpa only [Band.Contains, Transfer.ageImage, Rat.cast_min, Rat.cast_max, Rat.cast_mul, Rat.cast_add, left, right]
      using extremes
  apply destination
  by_cases nonnegative : 0 ≤ (transfer.slope : ℝ)
  · exact ⟨(min_le_left left right).trans (add_le_add_right (mul_le_mul_of_nonneg_left included.1 nonnegative) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left included.2 nonnegative) _).trans (le_max_right left right)⟩
  · have nonpositive : (transfer.slope : ℝ) ≤ 0 := (lt_of_not_ge nonnegative).le
    exact ⟨(min_le_right left right).trans (add_le_add_right (mul_le_mul_of_nonpos_left included.2 nonpositive) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left included.1 nonpositive) _).trans (le_max_left left right)⟩

inductive Projection where
  | empty
  | closed (band : Band)
  deriving DecidableEq

def Projection.Contains : Projection → ℝ → Prop
  | .empty, _ => False
  | .closed band, value => band.Contains value

def Transfer.intersection (transfer : Transfer) (reading : Reading) : Band :=
  let signal := transfer.ageImage
  let lower := match reading.lower with
    | none => signal.lower
    | some endpoint => max signal.lower (endpoint - transfer.radius)
  let upper := match reading.upper with
    | none => signal.upper
    | some endpoint => min signal.upper (endpoint + transfer.radius)
  ⟨lower, upper⟩

def Transfer.project (transfer : Transfer) (reading : Reading) : Projection :=
  let intersection := transfer.intersection reading
  if intersection.Ordered then .closed intersection else .empty

theorem Transfer.project_sound {transfer : Transfer} {reading : Reading} {age raw : ℝ}
    (dated : transfer.window.Contains age) (observed : reading.Contains raw)
    (bounded_error : |raw - transfer.signal age| ≤ (transfer.radius : ℝ)) :
    (transfer.project reading).Contains (transfer.signal age) := by
  have chronological := Transfer.age_image_contains dated
  have distance := abs_le.mp bounded_error
  have at_least : ((transfer.intersection reading).lower : ℝ) ≤ transfer.signal age := by
    unfold Transfer.intersection
    cases observedLower : reading.lower with
    | none => exact chronological.1
    | some endpoint =>
      simp only [Rat.cast_max, Rat.cast_sub, max_le_iff]
      have original := observed.1 endpoint (by simp [observedLower])
      exact ⟨chronological.1, by linarith [distance.2]⟩
  have at_most : transfer.signal age ≤ ((transfer.intersection reading).upper : ℝ) := by
    unfold Transfer.intersection
    cases observedUpper : reading.upper with
    | none => exact chronological.2
    | some endpoint =>
      simp only [Rat.cast_min, Rat.cast_add, le_min_iff]
      have original := observed.2 endpoint (by simp [observedUpper])
      exact ⟨chronological.2, by linarith [distance.1]⟩
  have ordered : (transfer.intersection reading).Ordered := by
    exact_mod_cast at_least.trans at_most
  rw [Transfer.project, if_pos ordered]
  exact ⟨at_least, at_most⟩

theorem Transfer.incompatible_excludes_joint_premises {transfer : Transfer} {reading : Reading} {age raw : ℝ}
    (empty : transfer.project reading = .empty) (dated : transfer.window.Contains age)
    (observed : reading.Contains raw) :
    (transfer.radius : ℝ) < |raw - transfer.signal age| := by
  by_contra! bounded
  have included := Transfer.project_sound dated observed bounded
  rw [empty] at included
  exact included

#print axioms Roster.same_archive_or_specimen_same_unit
#print axioms Roster.reencoding_preserves_unit_roster
#print axioms Roster.protected_origin_excludes_development
#print axioms Roster.exact_product_for_use
#print axioms Transfer.age_image_contains
#print axioms Transfer.project_sound
#print axioms Transfer.incompatible_excludes_joint_premises

end GeoLean.Statistics.JointProxyInference
