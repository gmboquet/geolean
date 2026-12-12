import GeoLean.Geophysics.AvailableStationComposition

/-!
# Karinen–Mursula (2005): conditional station composition

Source: OA-GEO-W2153985013, physical pages 3–5 (printed pages 477–479),
Sections 2.3 and 3.3.  The finite-set formula transcribes prose; it is not a
new numbered source equation.  Availability, nonzero time-varying dipole
latitude cosines, and local-time/UT input alignment remain explicit premises.
-/

namespace GeoLean.Geophysics.KarinenMursula2005StationComposition

open scoped BigOperators
open GeoLean.Geophysics.AvailableStationComposition

noncomputable section

/-- Reconstructed order: subtract Sq at each station, divide by that station's
cosine latitude, then average over exactly the nonempty available set `J`. -/
def reconstructedDst {ι : Type*} (J : Finset ι) (deltaH sq cosine : ι → ℝ) : ℝ :=
  cosineNormalizedAverage J deltaH sq cosine

/-- The contrasting original-formula order described by the paper: average
station disturbances first, then divide by the average cosine.  This is kept
as a separate operation and is not used to specify the reconstruction. -/
def originalFormulaOrder {ι : Type*} (J : Finset ι) (disturbance cosine : ι → ℝ) : ℝ :=
  finiteAverage J disturbance / finiteAverage J cosine

/-- Explicit expanded composition law, with station-wise subtraction and
normalization preceding the available-set average. -/
theorem reconstructedDst_eq {ι : Type*} (J : Finset ι) (deltaH sq cosine : ι → ℝ) :
    reconstructedDst J deltaH sq cosine =
      (∑ j ∈ J, (deltaH j - sq j) / cosine j) / (J.card : ℝ) := by
  rfl

/-- Conditional nonzero-cosine recovery of a station disturbance. -/
theorem station_disturbance_recovery {deltaH sq cosine : ℝ} (hcos : cosine ≠ 0) :
    normalizedDisturbance deltaH sq cosine * cosine = deltaH - sq :=
  normalizedDisturbance_mul_cosine hcos

/-- Conditional absolute bound for the reconstructed available-station mean.
No observational error estimate is supplied or inferred. -/
theorem abs_reconstructedDst_le {ι : Type*} {J : Finset ι}
    {deltaH sq cosine : ι → ℝ} {B : ℝ} (hJ : J.Nonempty)
    (hbound : ∀ j ∈ J,
      |normalizedDisturbance (deltaH j) (sq j) (cosine j)| ≤ B) :
    |reconstructedDst J deltaH sq cosine| ≤ B := by
  exact abs_finiteAverage_le hJ hbound

/-- The two normalization orders are mathematically distinct.  Two stations
with disturbances `1, 0` and cosines `1, 2` give reconstructed value `1/2`,
versus original-order value `1/3`; hence the paper's order distinction cannot
be erased as an algebraic identity. -/
theorem reconstructed_and_original_orders_differ :
    let deltaH : Fin 2 → ℝ := ![1, 0]
    let sq : Fin 2 → ℝ := ![0, 0]
    let cosine : Fin 2 → ℝ := ![1, 2]
    reconstructedDst Finset.univ deltaH sq cosine ≠
      originalFormulaOrder Finset.univ
        (fun j => stationDisturbance (deltaH j) (sq j)) cosine := by
  dsimp only
  norm_num [reconstructedDst, cosineNormalizedAverage, originalFormulaOrder,
    finiteAverage, normalizedDisturbance, stationDisturbance, Fin.sum_univ_two]

end

end GeoLean.Geophysics.KarinenMursula2005StationComposition
