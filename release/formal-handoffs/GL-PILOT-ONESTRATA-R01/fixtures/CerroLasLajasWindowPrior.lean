import GeoLean.OneStrata.R01.WindowPriorScreen

namespace CerroLasLajasWindowPrior

open GeoLean.OneStrata.R01.WindowPriorScreen

def fossilWindowCenter : ℚ := center (2057 / 10) 237
def nearFossils : List ℚ := [fossilWindowCenter, fossilWindowCenter, fossilWindowCenter]
def fullDomainCenter : ℚ := center 0 700

theorem selected_screen_exact_centers :
    average (fullDomainCenter :: nearFossils) = 20281 / 80 ∧ average nearFossils = 4427 / 20 := by
  decide +kernel

theorem full_domain_window_changes_screen :
    average (fullDomainCenter :: nearFossils) - average nearFossils = 2573 / 80 := by
  decide +kernel

#print axioms selected_screen_exact_centers
#print axioms full_domain_window_changes_screen

end CerroLasLajasWindowPrior
