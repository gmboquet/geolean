import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Advective and conductive heat flux for a one-dimensional temperature field -/

noncomputable section

namespace GeoLean.Geochemistry.XiaoHeavyOilHeat

abbrev Field := ℝ × ℝ → ℝ

def gradient (T : Field) (x t : ℝ) : ℝ := deriv (fun y => T (y,t)) x

def heatFlux (T : Field) (capacity velocity conductivity x t : ℝ) : ℝ :=
  capacity * velocity * T (x,t) - conductivity * gradient T x t

end GeoLean.Geochemistry.XiaoHeavyOilHeat

namespace GeoLean.Physics.FourierHeatFlux

export GeoLean.Geochemistry.XiaoHeavyOilHeat (Field gradient heatFlux)

end GeoLean.Physics.FourierHeatFlux
