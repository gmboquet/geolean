import GeoLean.Validation.DatedControlDeposition
import GeoLean.General.ScientificTypes

/-! A mixed provenance roster preserves the enrolled source horizons and
their separately supported material ages. A material date may rule out a
component only by empty intersection with its original support. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open SharedSystematicConsistency (Band realBand)

def overlaps (first second : Band) : Bool :=
  decide (max first.1 second.1 ≤ min first.2 second.2)

theorem overlaps_iff (first second : Band) :
    overlaps first second = true ↔ ∃ age, age ∈ realBand first ∧ age ∈ realBand second := by
  change decide (max first.1 second.1 ≤ min first.2 second.2) = true ↔ _
  rw [decide_eq_true_iff]
  constructor
  · intro nonempty
    have ordered : max (first.1 : ℝ) second.1 ≤ min (first.2 : ℝ) second.2 := by
      exact_mod_cast nonempty
    refine ⟨max (first.1 : ℝ) second.1, ?_, ?_⟩
    · exact ⟨le_max_left _ _, ordered.trans (min_le_left _ _)⟩
    · exact ⟨le_max_right _ _, ordered.trans (min_le_right _ _)⟩
  · rintro ⟨age, enrolled, observed⟩
    have both : max (first.1 : ℝ) second.1 ≤ min (first.2 : ℝ) second.2 :=
      (max_le enrolled.1 observed.1).trans (le_min enrolled.2 observed.2)
    exact_mod_cast both

structure SourceComponent where
  origin : SourceIndex
  materialAge : Band
  mass : ℚ
  deriving DecidableEq

def mixtureValid (components : List SourceComponent) : Prop :=
  components ≠ [] ∧ (components.map (fun item => item.origin.digest)).Nodup ∧
    (components.map SourceComponent.mass).sum = 1 ∧
      ∀ component ∈ components, 0 < component.mass ∧ component.materialAge.1 ≤ component.materialAge.2

instance (components : List SourceComponent) : Decidable (mixtureValid components) := by
  unfold mixtureValid
  infer_instance

def compatibleComponents (components : List SourceComponent) (material : Band) : List SourceComponent :=
  components.filter (fun component => overlaps component.materialAge material)

theorem compatibleComponents_exact {components : List SourceComponent} {material : Band} {source : SourceComponent} :
    source ∈ compatibleComponents components material ↔
      source ∈ components ∧ ∃ age, age ∈ realBand source.materialAge ∧ age ∈ realBand material := by
  rw [compatibleComponents, List.mem_filter, overlaps_iff]

theorem witnessed_source_retained {components : List SourceComponent} {material : Band}
    {source : SourceComponent} {actual : ℝ} (enrolled : source ∈ components)
    (origin : actual ∈ realBand source.materialAge) (observed : actual ∈ realBand material) :
    source ∈ compatibleComponents components material :=
  compatibleComponents_exact.mpr ⟨enrolled, actual, origin, observed⟩

theorem empty_components_adverse {components : List SourceComponent} {material : Band} {actual : ℝ}
    (empty : compatibleComponents components material = []) (observed : actual ∈ realBand material) :
    ¬ ∃ component ∈ components, actual ∈ realBand component.materialAge := by
  rintro ⟨component, enrolled, supported⟩
  have kept := witnessed_source_retained enrolled supported observed
  rw [empty] at kept
  exact List.not_mem_nil kept

#print axioms overlaps_iff
#print axioms compatibleComponents_exact
#print axioms empty_components_adverse

end GeoLean.Validation.DatedControls
