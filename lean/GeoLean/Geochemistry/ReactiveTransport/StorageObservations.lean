import GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

/-! # Inventory and reporting basis for stored mass -/

namespace GeoLean.Geochemistry.ReactiveTransport.StorageObservations

open GeoLean.Geochemistry.ReactiveTransport.CarbonStorage
open GeoLean.Continuum.OrientedMeshConservation

/-- A one-cell witness for a single initially empty compartment with
prescribed injection and export. All quantities share one mass basis. -/
def oneCell (injected exported : ℚ) : InjectionRun Unit Empty Unit Empty where
  mesh := ⟨Empty.elim, Empty.elim⟩
  weight := fun _ => 1
  stoich := Empty.elim
  extent := fun _ => Empty.elim
  flux := fun _ => Empty.elim
  stock := fun _ _ => injected - exported
  source := fun _ _ => injected
  sink := fun _ _ => exported
  conserved := fun j => nomatch j
  balance := by
    intros
    norm_num [afterStep, incoming, outgoing]

/-- The component balance gives the necessary condition and a one-cell
witness gives sufficiency for these three totals. This says nothing
about the spatial distribution of the inventory. -/
theorem feasible_totals {injected exported stored : ℚ} :
    (∃ r : InjectionRun Unit Empty Unit Empty, r.total r.source = injected ∧
      r.total r.stock = stored ∧ r.total r.sink = exported) ↔
    injected = stored + exported := by
  constructor
  · rintro ⟨r, rfl, rfl, rfl⟩
    exact r.closes
  · intro h
    refine ⟨oneCell injected exported, ?_, ?_, ?_⟩ <;>
      norm_num [InjectionRun.total, oneCell]
    linarith

/-- Converting a prediction per unit mass of water to one per unit mass
of brine can move it below the measured interval. The salt loading is
mass of salt per unit water mass. -/
theorem brine_basis_gap {prediction measured uncertainty salt gap : ℝ}
    (loading : 0 ≤ salt)
    (water : |prediction - measured| ≤ uncertainty)
    (loss : 2 * uncertainty + gap < salt * (measured - uncertainty - gap)) :
    prediction / (1 + salt) < measured - uncertainty - gap := by
  apply (div_lt_iff₀ (by linarith : 0 < 1 + salt)).mpr
  linarith [(abs_le.mp water).2]

/-- Compare an upper bound for the exact ratio to a plot reading after
a multiplicative allowance and a separate additive solver error. -/
theorem ratio_gap {exactRatio computed upper reading allowance err : ℚ}
    (axis : 0 < allowance) (bound : exactRatio ≤ upper)
    (error : |computed - exactRatio| ≤ err) :
    (reading - allowance * (upper + err)) / allowance ≤ reading / allowance - computed := by
  rw [sub_div, mul_div_cancel_left₀ _ axis.ne']
  linarith [(abs_le.mp error).2]

end GeoLean.Geochemistry.ReactiveTransport.StorageObservations
