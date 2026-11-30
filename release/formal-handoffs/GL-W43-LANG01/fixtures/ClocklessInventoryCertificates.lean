import GeoLean.Statistics.MixedAffineFeasibility

namespace ClocklessInventoryCertificates

open GeoLean.Statistics.AffineFeasibility (Row entry)
open GeoLean.Statistics.MixedAffineFeasibility

def balances (cap : ℚ) : List Row :=
  [⟨[1, 1, 0], 6⟩, ⟨[-1, -1, 0], -6⟩,
   ⟨[1, -1, 0], 2⟩, ⟨[-1, 1, 0], -2⟩,
   ⟨[-1/2, 1/2, 1], 0⟩, ⟨[1/2, -1/2, -1], 0⟩,
   ⟨[1, 0, 0], cap⟩]

def tags (strict : Bool) : List Bool :=
  [false, false, false, false, false, false, strict]

def originalPoint : List ℚ := [4, 2, 1]
def originalWeights : List ℚ := [0, 1/2, 0, 1/2, 0, 0, 1]

theorem closed_cap_fits : Fits 3 (balances 4) (tags false) (fun j => entry originalPoint j) :=
  point_sound (by decide +kernel : PointOK 3 (balances 4) (tags false) originalPoint)

theorem wider_strict_cap_fits : Fits 3 (balances 5) (tags true) (fun j => entry originalPoint j) :=
  point_sound (by decide +kernel : PointOK 3 (balances 5) (tags true) originalPoint)

theorem zero_bound_strict_conflict : ¬ ∃ x, Fits 3 (balances 4) (tags true) x :=
  dual_sound (by decide +kernel : DualOK 3 (balances 4) (tags true) originalWeights)

theorem negative_bound_closed_conflict : ¬ ∃ x, Fits 3 (balances 3) (tags false) x :=
  dual_sound (by decide +kernel : DualOK 3 (balances 3) (tags false) originalWeights)

theorem closed_zero_bound_rejects_certificate : ¬ DualOK 3 (balances 4) (tags false) originalWeights := by
  decide +kernel

#print axioms closed_cap_fits
#print axioms wider_strict_cap_fits
#print axioms zero_bound_strict_conflict
#print axioms negative_bound_closed_conflict
#print axioms closed_zero_bound_rejects_certificate
end ClocklessInventoryCertificates
