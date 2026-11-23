import GeoLean.General.AssemblageLikelihoodSource
import Mathlib.Data.List.Forall2

/-! An observed unknown call retains every terminal assay outcome.
An observed unreported call selects the explicit reporting outcome. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource

def Compatible (actual observed : Call) : Prop :=
  observed = .unknown ∨ actual = observed

theorem callsMatch_exact (actual observed : List Call) :
    callsMatch actual observed = true ↔ List.Forall₂ Compatible actual observed := by
  induction actual generalizing observed with
  | nil => cases observed <;> simp [callsMatch]
  | cons actual rest ih =>
    cases observed with
    | nil => simp [callsMatch]
    | cons selected tail =>
      cases selected <;> simp [callsMatch, ih, Compatible, List.forall₂_cons]

theorem observed_unreported (actual : Call) :
    callsMatch [actual] [.unreported] = true ↔ actual = .unreported := by
  simp [callsMatch]

theorem observed_negative (actual : Call) :
    callsMatch [actual] [.negative] = true ↔ actual = .negative := by
  simp [callsMatch]

theorem observed_unknown (actual : Call) :
    callsMatch [actual] [.unknown] = true := rfl

def compatiblePaths (paths : List TaphonomicPath) (observed : List Call) : List TaphonomicPath :=
  paths.filter (fun path => callsMatch path.calls observed)

theorem compatiblePaths_exact (paths : List TaphonomicPath) (observed : List Call) (path : TaphonomicPath) :
    path ∈ compatiblePaths paths observed ↔ path ∈ paths ∧ List.Forall₂ Compatible path.calls observed := by
  rw [compatiblePaths, List.mem_filter, callsMatch_exact]

private theorem sum_compatible_paths (paths : List TaphonomicPath) (observed : List Call) (fraction total : ℚ) :
    paths.foldl (fun running path =>
      if callsMatch path.calls observed then running + path.probability fraction else running) total =
        total + ((compatiblePaths paths observed).map (fun path => path.probability fraction)).sum := by
  induction paths generalizing total with
  | nil => simp [compatiblePaths]
  | cons path rest ih =>
    cases matched : callsMatch path.calls observed <;>
      simp [compatiblePaths, matched, ih, add_assoc]

theorem assemblageLikelihood_compatible_sum (assemblage : Assemblage) (observed : List Call) (fraction : ℚ) :
    assemblageLikelihood assemblage observed fraction =
      ((compatiblePaths assemblage.paths observed).map (fun path => path.probability fraction)).sum := by
  simpa only [assemblageLikelihood, zero_add] using sum_compatible_paths assemblage.paths observed fraction 0

#print axioms callsMatch_exact
#print axioms observed_unreported
#print axioms observed_negative
#print axioms observed_unknown
#print axioms compatiblePaths_exact
#print axioms assemblageLikelihood_compatible_sum

end GeoLean.Validation.AssemblageObservation
