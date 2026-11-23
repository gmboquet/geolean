import GeoLean.Validation.AssemblageDyadicSearch

/-! Both sides of an event interval use the same exact calibration risk
and the possible opportunity count. Preserve each inversion certificate. -/
namespace GeoLean.Validation.AssemblageObservation

inductive DyadicLowerMass (trials cutoff bits : ℕ) (risk : ℚ)
  | noHits (zero_count : cutoff = 0)
  | inverted (bracket : AdjacentDyadicBracket trials cutoff bits risk)

def invertLowerMass {trials cutoff bits : ℕ} {risk : ℚ}
    (attainable : cutoff ≤ trials) (positiveRisk : 0 < risk) (riskBelowOne : risk < 1) :
    DyadicLowerMass trials cutoff bits risk :=
  if zero : cutoff = 0 then .noHits zero
  else .inverted (initialDyadicBracket (Nat.pos_of_ne_zero zero) attainable positiveRisk riskBelowOne).finish

def DyadicLowerMass.index {trials cutoff bits : ℕ} {risk : ℚ} :
    DyadicLowerMass trials cutoff bits risk → ℕ
  | .noHits _ => 0
  | .inverted bracket => bracket.low

def DyadicLowerMass.value {trials cutoff bits : ℕ} {risk : ℚ}
    (result : DyadicLowerMass trials cutoff bits risk) : ℚ :=
  (result.index : ℚ) / (2 ^ bits : ℕ)

theorem DyadicLowerMass.index_le_grid {trials cutoff bits : ℕ} {risk : ℚ}
    (result : DyadicLowerMass trials cutoff bits risk) : result.index ≤ 2 ^ bits := by
  cases result with
  | noHits _ => exact Nat.zero_le _
  | inverted bracket => exact bracket.ordered.le.trans bracket.bounded

theorem DyadicLowerMass.unit {trials cutoff bits : ℕ} {risk : ℚ}
    (result : DyadicLowerMass trials cutoff bits risk) : 0 ≤ result.value ∧ result.value ≤ 1 := by
  unfold DyadicLowerMass.value
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast result.index_le_grid)⟩

theorem invertLowerMass_zero {trials bits : ℕ} {risk : ℚ}
    (positiveRisk : 0 < risk) (riskBelowOne : risk < 1) :
    (invertLowerMass (bits := bits) (Nat.zero_le trials) positiveRisk riskBelowOne).value = 0 := by
  simp [invertLowerMass, DyadicLowerMass.value, DyadicLowerMass.index]

theorem DyadicLowerMass.greatest {trials cutoff bits : ℕ} {risk : ℚ}
    (result : DyadicLowerMass trials cutoff bits risk) (positiveCutoff : 0 < cutoff)
    {point : ℕ} (within : point ≤ 2 ^ bits) :
    dyadicTailAtMost trials cutoff bits risk point = true ↔ point ≤ result.index := by
  cases result with
  | noHits zero => omega
  | inverted bracket => exact bracket.greatest within

structure CalibrationEventInterval (counts : CalibrationCounts) (bits : ℕ) (risk : ℚ) where
  hits : DyadicLowerMass counts.opportunities counts.hits bits risk
  exclusions : DyadicLowerMass counts.opportunities counts.exclusions bits risk

def CalibrationEventInterval.lower {counts : CalibrationCounts} {bits : ℕ} {risk : ℚ}
    (interval : CalibrationEventInterval counts bits risk) : ℚ :=
  interval.hits.value

def CalibrationEventInterval.upper {counts : CalibrationCounts} {bits : ℕ} {risk : ℚ}
    (interval : CalibrationEventInterval counts bits risk) : ℚ :=
  1 - interval.exclusions.value

def calibrationEventInterval (counts : CalibrationCounts) {bits : ℕ} {risk : ℚ}
    (feasible : counts.hits + counts.exclusions ≤ counts.opportunities)
    (positiveRisk : 0 < risk) (riskBelowOne : risk < 1) : CalibrationEventInterval counts bits risk :=
  ⟨invertLowerMass (by omega) positiveRisk riskBelowOne, invertLowerMass (by omega) positiveRisk riskBelowOne⟩

theorem CalibrationEventInterval.unit {counts : CalibrationCounts} {bits : ℕ} {risk : ℚ}
    (interval : CalibrationEventInterval counts bits risk) :
    (0 ≤ interval.lower ∧ interval.lower ≤ 1) ∧ (0 ≤ interval.upper ∧ interval.upper ≤ 1) := by
  obtain ⟨nonnegative, atMostOne⟩ := interval.exclusions.unit
  exact ⟨interval.hits.unit, sub_nonneg.mpr atMostOne, sub_le_self _ nonnegative⟩

#print axioms DyadicLowerMass.unit
#print axioms invertLowerMass_zero
#print axioms DyadicLowerMass.greatest
#print axioms CalibrationEventInterval.unit

end GeoLean.Validation.AssemblageObservation
