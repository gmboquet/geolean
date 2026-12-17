import Mathlib.Tactic

namespace GeoLean.Numerics.RegolithSelection

def captured (f a b : ℚ) := f*a/(f*a+(1-f)*b)

theorem selection_alias :
    captured (1/2) 1 1 = (1/2) ∧ captured (2/3) (1/2) 1 = (1/2) := by
  norm_num [captured]

theorem accounting (c f x a m n e g : ℚ) :
    (c-x)*(1-m-e)+(f+x+a)*(1-n-g)+(c-x)*(m+e)+(f+x+a)*(n+g) =
      c+f+a := by ring

theorem observation_alias (f w t : ℚ) :
    (w+f)/2 = ((w-t)+(f+t))/2 := by ring

theorem strict_resolution (r : ℚ) (hr : r < 1/12) :
    1/2+r < 2/3-r := by linarith

theorem crps_at_first (x y w : ℚ) :
    w*|x-x|+(1-w)*|x-y|-w*(1-w)*|x-y| = (1-w)^2*|x-y| := by
  rw [sub_self, abs_zero]
  ring

end GeoLean.Numerics.RegolithSelection
