import GeoLean.RiverFormation.R01.PointInlet

namespace RiverR01HullInletOriginal

open GeoLean.RiverFormation.R01.PointInlet
open GeoLean.RiverFormation.R01.InitiationTrigger
open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def sourcePins : ArchivePins where
  selection := "sha256:844483587e3e91c140e830ba27c99bfa4122ad19b5b066fa2b69d1182518c60c"
  table := "sha256:71d85cf9a1ee10608bb313a7036c1440e28ef6bc604349fa7945b70b5427b017"

def originalText : String := include_str "hull-clock-original.json"

def ascii (text : String) : List UInt8 :=
  text.toList.map (fun c => UInt8.ofNat c.toNat)

def controlText : String := include_str "hull-clock-conversion-control.json"

def originalInterval : NominalInterval := ⟨0, 7200, 1 / 1200⟩

theorem originalClock_reopens :
    reopen sourcePins (ascii originalText) = some originalInterval := by
  decide +kernel

theorem changedFlow_refuses :
    reopen sourcePins (ascii controlText) = none := by
  decide +kernel

theorem nominalHullOutletVolume {cells : ℕ} (network : Drainage cells)
    (interval : NominalInterval) (selected : reopen sourcePins (ascii originalText) = some interval)
    (area : Fin cells → ℝ) (inlet : Fin cells) (positive : ∀ cell, 0 < area cell)
    {outflow : Fin cells → ℝ}
    (routes : network.Routes (fun cell => area cell *
      arealRate area inlet interval.discharge cell) outflow) :
    (∑ cell, outflow cell * network.exportFraction cell) *
      ((interval.finish : ℝ) - interval.start) = 6 := by
  have exactInterval : interval = originalInterval := Option.some.inj (selected.symm.trans originalClock_reopens)
  subst interval
  have volume := nominalExportVolume_eq_inlet network area inlet originalInterval positive routes
  norm_num [originalInterval] at volume ⊢
  exact volume

#print axioms originalClock_reopens
#print axioms changedFlow_refuses
#print axioms nominalHullOutletVolume

end RiverR01HullInletOriginal
