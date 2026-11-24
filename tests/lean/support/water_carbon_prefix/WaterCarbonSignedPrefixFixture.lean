import GeoLean.Coupling.WaterCarbonSignedPrefix

/-! Typed projection of the original-backed synthetic scheduled prism.
Geometry witness sha256:c92f93433e875235833c0a3355927307ced86a4e57ec0d39742e88ecff531d27
Signed nominal inputs sha256:ef05e1e8282cf430408df7b9fe675acd314c51cb2ea4e4d9ed564a5b91ea0201 -/
namespace GeoLean.WaterCarbonSignedPrefixFixture
open GeoLean.Coupling.WaterCarbonSignedPrefix

def prism : List Slab := [
 ⟨⟨[("west", ((1 : ℚ) / 6))], [("down", ((1 : ℚ) / 6))], [⟨"west", "down", ((1 : ℚ) / 6)⟩]⟩, ![((-12 : ℚ) / 1)]⟩,
 ⟨⟨[("west", ((1 : ℚ) / 12))], [("up", ((1 : ℚ) / 12))], [⟨"west", "up", ((1 : ℚ) / 12)⟩]⟩, ![((-12 : ℚ) / 1)]⟩,
 ⟨⟨[("west", ((1 : ℚ) / 4))], [("up", ((1 : ℚ) / 4))], [⟨"west", "up", ((1 : ℚ) / 4)⟩]⟩, ![((-12 : ℚ) / 1)]⟩]

def changedPartition : List Slab := [
 ⟨⟨[("west", ((1 : ℚ) / 6))], [("down", ((1 : ℚ) / 6))], [⟨"west", "down", ((1 : ℚ) / 6)⟩]⟩, ![((-12 : ℚ) / 1)]⟩,
 ⟨⟨[("west", ((1 : ℚ) / 12))], [("up", ((1 : ℚ) / 12))], [⟨"west", "up", ((1 : ℚ) / 13)⟩]⟩, ![((-12 : ℚ) / 1)]⟩,
 ⟨⟨[("west", ((1 : ℚ) / 4))], [("up", ((1 : ℚ) / 4))], [⟨"west", "up", ((1 : ℚ) / 4)⟩]⟩, ![((-12 : ℚ) / 1)]⟩]

def admitted : Checked prism :=
  (check prism).get (by decide +kernel)

def firstCut : Fin (prism.length + 1) := ⟨1, by decide⟩
def horizon : Fin (prism.length + 1) := ⟨3, by decide⟩

theorem first_cut :
    mappedPrefix prism firstCut = (-2 : ℚ) ∧ donorPrefix prism firstCut = (-2 : ℚ) := by
  have amount : donorPrefix prism firstCut = (-2 : ℚ) := by decide +kernel
  exact ⟨(admitted.conserves_signed_prefix firstCut).trans amount, amount⟩

theorem full_horizon :
    mappedPrefix prism horizon = (-6 : ℚ) ∧ donorPrefix prism horizon = (-6 : ℚ) := by
  have amount : donorPrefix prism horizon = (-6 : ℚ) := by decide +kernel
  exact ⟨(admitted.conserves_signed_prefix horizon).trans amount, amount⟩

theorem changed_partition_refused :
    (check changedPartition).isNone = true := by decide +kernel

#print axioms first_cut
#print axioms full_horizon
#print axioms changed_partition_refused

end GeoLean.WaterCarbonSignedPrefixFixture
