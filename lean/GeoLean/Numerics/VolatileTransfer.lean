import Mathlib.Tactic

namespace GeoLean.Numerics.VolatileTransfer

theorem partition (q f s : ℚ) :
    (q-q*f)*s + (q-q*f)*(1-s) + q*f = q := by ring

theorem conserved (air mantle core new outgas ingas loss : ℚ) :
    air+mantle+core+new =
      (air+new+outgas-ingas-loss)+(mantle+ingas-outgas)+core+loss := by ring

theorem compensated (q u v a b : ℚ) (h : a-b = u-v) :
    q-u+a = q-v+b := by linarith

theorem integrated (earlier later dt₁ dt₂ : ℚ) :
    earlier*dt₁ + later*dt₂ - later*(dt₁+dt₂) = (earlier-later)*dt₁ := by ring

theorem preserved_ratio : ((6:ℚ)/20 - 7/30) = 1/15 := by norm_num

end GeoLean.Numerics.VolatileTransfer
