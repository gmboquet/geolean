import Mathlib.Tactic

namespace GeoLean.Numerics.CanyonExchange

theorem two_reaches (s e f u v : ℚ) :
    s+e+f = u+v+(s+e-u+f-v) := by ring

theorem deposit_alias :
    ((2:ℚ)+4+0)/2 = (2+0+4)/2 ∧ ((2:ℚ)+4)/(12+2+4) = 1/3 ∧ (2:ℚ)/(12+2) = 1/7 := by
  norm_num

theorem strict_contrast (e : ℚ) (h : e < 2/21) :
    1/7+e < 1/3-e := by linarith

theorem delivered_lead (early recorded lag uncertainty delivery : ℚ)
    (h : recorded - lag - uncertainty ≤ early) :
    recorded - lag - uncertainty - delivery ≤ early - delivery := by linarith

theorem no_onset_credit (onset cue issue : ℚ) (h : onset ≤ cue) (d : cue ≤ issue) :
    onset - issue ≤ 0 := by linarith

end GeoLean.Numerics.CanyonExchange
