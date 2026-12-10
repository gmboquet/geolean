import GeoLean.Statistics.StrictEnergyScore

/-! The energy score on p. 1322 of Scheuerer and Hamill (2015), with power one. -/

namespace GeoLean.Statistics.ScheuererHamillEnergyPropriety

open MeasureTheory

theorem section_one_energy_strictly_proper (Site : Type*) [Fintype Site] :
    ProperScoreComposition.StrictlyProperOn
      (EnergyScore.score (fun xy : EuclideanSpace ℝ Site × EuclideanSpace ℝ Site => ‖xy.1 - xy.2‖))
      {F | IsProbabilityMeasure F ∧ Integrable (fun x : EuclideanSpace ℝ Site => ‖x‖) F} := by
  have h : EnergyScore.normPower (E := EuclideanSpace ℝ Site) 1 = fun xy => ‖xy.1 - xy.2‖ := by
    funext xy
    simp [EnergyScore.normPower]
  simpa only [h, StrictEnergyScore.lawFamily, Real.rpow_one] using
    StrictEnergyScore.strictly_proper (Site := Site) 1 ⟨zero_lt_one, by norm_num⟩

end GeoLean.Statistics.ScheuererHamillEnergyPropriety
