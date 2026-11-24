import GeoLean.Proof.Logic
open GeoLean.Scientific.Shared.Logic
namespace GeoLeanOwnedLibraryFixture
theorem accepted : (2 : Nat) ∈ merge [1] [2] :=
  (mem_merge 2 [1] [2]).2 (Or.inr (by simp))
#print axioms accepted
end GeoLeanOwnedLibraryFixture
