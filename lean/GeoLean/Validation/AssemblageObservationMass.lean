import GeoLean.Validation.AssemblageObservationCoarsening
import GeoLean.Wire.Graph.ReferenceNodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A decoded joint fossil assay supplies nested physical masks and two
normalized terminal laws. Their registered shared fraction preserves
nonnegative path probabilities and total mass. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Wire (Value)
open GeoLean.Wire.Graph (mapM_some_relation forall2_right)

theorem array_decoded_member {α : Type} {decode : Value → Option α} {original decoded}
    (accepted : GeoLean.Wire.Fields.array? decode original = some decoded) {result : α} (present : result ∈ decoded) :
    ∃ value, decode value = some result := by
  cases original <;> try contradiction
  rename_i originals
  obtain ⟨source, _, exact⟩ := forall2_right (mapM_some_relation decode accepted) present
  exact ⟨source, exact⟩

theorem probability_bounds {original value} (accepted : probability? original = some value) :
    0 ≤ value ∧ value ≤ 1 := by
  simp only [probability?, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨decoded, _, exact⟩ := accepted
  split at exact
  · rename_i bounded
    cases exact
    exact bounded
  · contradiction

structure AdmittedPath (truth : ℕ) (path : TaphonomicPath) : Prop where
  preservation : (path.preserved &&& truth) = path.preserved
  recovery : (path.recovered &&& path.preserved) = path.recovered
  lower : 0 ≤ path.lower ∧ path.lower ≤ 1
  upper : 0 ≤ path.upper ∧ path.upper ≤ 1

theorem decodePath_admitted {taxa truth original path} (accepted : decodePath taxa truth original = some path) :
    AdmittedPath truth path := by
  simp only [decodePath, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, weights, parsed, exact⟩ := accepted
  split at exact
  · rename_i lower upper
    split at exact
    · rename_i physical
      cases exact
      obtain ⟨_, lowerRead⟩ := array_decoded_member (result := lower) parsed (by simp)
      obtain ⟨_, upperRead⟩ := array_decoded_member (result := upper) parsed (by simp)
      exact ⟨physical.1, physical.2, probability_bounds lowerRead, probability_bounds upperRead⟩
    · contradiction
  · contradiction

structure AdmittedAssemblage (assemblage : Assemblage) : Prop where
  paths : ∀ path ∈ assemblage.paths, AdmittedPath assemblage.truth path
  path_roster : pathRosterValid assemblage.paths
  lower_total : pathMass assemblage.paths false = 1
  upper_total : pathMass assemblage.paths true = 1

theorem decodeAssemblage_admitted {taxa original assemblage} (accepted : decodeAssemblage taxa original = some assemblage) :
    AdmittedAssemblage assemblage := by
  simp only [decodeAssemblage, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, paths, decoded, exact⟩ := accepted
  split at exact
  · rename_i bounded
    cases exact
    refine ⟨fun path enrolled => ?_, bounded.2.2.1, bounded.2.2.2.1, bounded.2.2.2.2⟩
    obtain ⟨_, pathRead⟩ := array_decoded_member decoded enrolled
    exact decodePath_admitted pathRead
  · contradiction

theorem decodeAssay_admitted {original assay} (accepted : decodeAssay original = some assay) :
    ∀ assemblage ∈ assay.assemblages, AdmittedAssemblage assemblage := by
  simp only [decodeAssay, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, parsed⟩ := accepted
  split at parsed
  · rename_i first second originalTaxa
    by_cases duplicate : first = second
    · rw [if_pos duplicate] at parsed
      contradiction
    · rw [if_neg duplicate] at parsed
      simp only [Option.bind_eq_some_iff] at parsed
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, decoded⟩ := parsed
      split at decoded
      · rename_i left right originalEndmembers
        by_cases duplicateEndmember : left = right
        · rw [if_pos duplicateEndmember] at decoded
          contradiction
        · rw [if_neg duplicateEndmember] at decoded
          simp only [Option.bind_eq_some_iff] at decoded
          obtain ⟨_, _, _, rowsRead, exact⟩ := decoded
          split at exact
          · cases exact
            intro assemblage enrolled
            obtain ⟨_, read⟩ := array_decoded_member rowsRead enrolled
            exact decodeAssemblage_admitted read
          · contradiction
      · contradiction
  · contradiction

theorem AdmittedPath.probability_bounds {truth path} (admitted : AdmittedPath truth path)
    {fraction : ℚ} (selected : 0 ≤ fraction ∧ fraction ≤ 1) :
    0 ≤ path.probability fraction ∧ path.probability fraction ≤ 1 := by
  have opposite : 0 ≤ 1 - fraction := sub_nonneg.mpr selected.2
  have form : path.probability fraction = path.lower * (1 - fraction) + path.upper * fraction := by
    unfold TaphonomicPath.probability
    ring
  rw [form]
  exact ⟨add_nonneg (mul_nonneg admitted.lower.1 opposite) (mul_nonneg admitted.upper.1 selected.1),
    by
      have lower := mul_le_mul_of_nonneg_right admitted.lower.2 opposite
      have upper := mul_le_mul_of_nonneg_right admitted.upper.2 selected.1
      linarith⟩

private theorem pathMass_sum (paths : List TaphonomicPath) (side : Bool) (total : ℚ) :
    paths.foldl (fun running path => running + if side then path.upper else path.lower) total =
      total + (paths.map (fun path => if side then path.upper else path.lower)).sum := by
  induction paths generalizing total with
  | nil => simp
  | cons first rest ih => simp [ih, add_assoc]

private theorem probability_sum (paths : List TaphonomicPath) (fraction : ℚ) :
    (paths.map (fun path => path.probability fraction)).sum =
      (1 - fraction) * (paths.map TaphonomicPath.lower).sum + fraction * (paths.map TaphonomicPath.upper).sum := by
  induction paths with
  | nil => simp
  | cons first rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    unfold TaphonomicPath.probability
    ring

theorem AdmittedAssemblage.probability_total {assemblage} (admitted : AdmittedAssemblage assemblage)
    (fraction : ℚ) : (assemblage.paths.map (fun path => path.probability fraction)).sum = 1 := by
  have lower := admitted.lower_total
  rw [pathMass, pathMass_sum, zero_add] at lower
  change (assemblage.paths.map TaphonomicPath.lower).sum = 1 at lower
  have upper := admitted.upper_total
  rw [pathMass, pathMass_sum, zero_add] at upper
  change (assemblage.paths.map TaphonomicPath.upper).sum = 1 at upper
  rw [probability_sum, lower, upper]
  ring

private theorem compatible_sum_bounds (paths : List TaphonomicPath) (observed : List Call) (fraction : ℚ)
    (nonnegative : ∀ path ∈ paths, 0 ≤ path.probability fraction) :
    let weights := (compatiblePaths paths observed).map (fun path => path.probability fraction)
    0 ≤ weights.sum ∧ weights.sum ≤ (paths.map (fun path => path.probability fraction)).sum := by
  induction paths with
  | nil => simp [compatiblePaths]
  | cons head rest ih =>
    have first := nonnegative head List.mem_cons_self
    have tail := ih fun path enrolled => nonnegative path (List.mem_cons_of_mem _ enrolled)
    cases matched : callsMatch head.calls observed
    · simp only [compatiblePaths, List.filter_cons, matched, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons]
      exact ⟨tail.1, tail.2.trans (le_add_of_nonneg_left first)⟩
    · simp only [compatiblePaths, List.filter_cons, matched, if_true, List.map_cons, List.sum_cons]
      exact ⟨add_nonneg first tail.1, add_le_add_left tail.2 _⟩

theorem AdmittedAssemblage.likelihood_bounds {assemblage} (admitted : AdmittedAssemblage assemblage)
    (observed : List Call) {fraction : ℚ} (selected : 0 ≤ fraction ∧ fraction ≤ 1) :
    0 ≤ assemblageLikelihood assemblage observed fraction ∧ assemblageLikelihood assemblage observed fraction ≤ 1 := by
  rw [assemblageLikelihood_compatible_sum]
  have bounds := compatible_sum_bounds assemblage.paths observed fraction
    (fun path enrolled => ((admitted.paths path enrolled).probability_bounds selected).1)
  rw [admitted.probability_total] at bounds
  exact bounds

#print axioms probability_bounds
#print axioms decodePath_admitted
#print axioms decodeAssemblage_admitted
#print axioms decodeAssay_admitted
#print axioms AdmittedPath.probability_bounds
#print axioms AdmittedAssemblage.probability_total
#print axioms AdmittedAssemblage.likelihood_bounds

end GeoLean.Validation.AssemblageObservation
