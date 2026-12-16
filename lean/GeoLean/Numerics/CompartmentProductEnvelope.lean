import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Product envelopes for sample-held compartment transfers

Each directed transfer uses one rate parameter and the donor's opening
inventory. A four-row affine enclosure applies to the product on its
rectangle. The exact finite trace embeds by taking the actual products,
with the same parameter valuation on every slab. Internal transfers
cancel for any choice of the shared edge fluxes.
-/

namespace GeoLean.Numerics.CompartmentProductEnvelope

open scoped BigOperators

/-- The four McCormick rows. The bounds on the two coordinates are
separate constraints. -/
structure Rows (rateLo rateHi stockLo stockHi rate stock flux : ℝ) : Prop where
  lowerLo : rateLo * stock + stockLo * rate - rateLo * stockLo ≤ flux
  lowerHi : rateHi * stock + stockHi * rate - rateHi * stockHi ≤ flux
  upperRateLo : flux ≤ rateLo * stock + stockHi * rate - rateLo * stockHi
  upperRateHi : flux ≤ rateHi * stock + stockLo * rate - rateHi * stockLo

theorem product_mem {rateLo rateHi stockLo stockHi rate stock : ℝ}
    (rateBounds : rateLo ≤ rate ∧ rate ≤ rateHi)
    (stockBounds : stockLo ≤ stock ∧ stock ≤ stockHi) :
    Rows rateLo rateHi stockLo stockHi rate stock (rate * stock) := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rateBounds.1) (sub_nonneg.mpr stockBounds.1)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rateBounds.2) (sub_nonneg.mpr stockBounds.2)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rateBounds.1) (sub_nonneg.mpr stockBounds.2)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr rateBounds.2) (sub_nonneg.mpr stockBounds.1)]

theorem flux_eq_of_rate_point {rateLo rateHi stockLo stockHi rate stock flux : ℝ}
    (rateBounds : rateLo ≤ rate ∧ rate ≤ rateHi) (point : rateLo = rateHi)
    (rows : Rows rateLo rateHi stockLo stockHi rate stock flux) :
    flux = rate * stock := by
  have fixed : rate = rateLo := le_antisymm (by simpa only [← point] using rateBounds.2) rateBounds.1
  have lower := rows.lowerLo
  have upper := rows.upperRateHi
  rw [← point] at upper
  rw [fixed] at lower upper ⊢
  exact le_antisymm (by nlinarith only [upper]) (by nlinarith only [lower])

theorem flux_eq_of_stock_point {rateLo rateHi stockLo stockHi rate stock flux : ℝ}
    (stockBounds : stockLo ≤ stock ∧ stock ≤ stockHi) (point : stockLo = stockHi)
    (rows : Rows rateLo rateHi stockLo stockHi rate stock flux) :
    flux = rate * stock := by
  have fixed : stock = stockLo := le_antisymm (by simpa only [← point] using stockBounds.2) stockBounds.1
  have lower := rows.lowerLo
  have upper := rows.upperRateLo
  rw [← point] at upper
  rw [fixed] at lower upper ⊢
  exact le_antisymm (by nlinarith only [upper]) (by nlinarith only [lower])

theorem rows_iff_of_point {rateLo rateHi stockLo stockHi rate stock flux : ℝ}
    (rateBounds : rateLo ≤ rate ∧ rate ≤ rateHi)
    (stockBounds : stockLo ≤ stock ∧ stock ≤ stockHi)
    (point : rateLo = rateHi ∨ stockLo = stockHi) :
    Rows rateLo rateHi stockLo stockHi rate stock flux ↔ flux = rate * stock := by
  constructor
  · intro rows
    rcases point with ratePoint | stockPoint
    · exact flux_eq_of_rate_point rateBounds ratePoint rows
    · exact flux_eq_of_stock_point stockBounds stockPoint rows
  · rintro rfl
    exact product_mem rateBounds stockBounds

variable {Cell Edge Parameter : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Edge]

/-- The receiver gains and the donor loses the same edge flux. If both
ports are the same cell the edge contribution is identically zero. -/
def incidence (donor receiver : Edge → Cell) (cell : Cell) (edge : Edge) : ℝ :=
  (if cell = receiver edge then 1 else 0) - (if cell = donor edge then 1 else 0)

theorem incidence_column_sum (donor receiver : Edge → Cell) (edge : Edge) :
    (∑ cell, incidence donor receiver cell edge) = 0 := by
  simp only [incidence, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, sub_self]

/-- Flux is inventory per unit time. Addition is the signed external
quantity over this slab, in the same inventory units as the stock. -/
def advance (donor receiver : Edge → Cell) (duration : ℝ)
    (opening addition : Cell → ℝ) (flux : Edge → ℝ) (cell : Cell) : ℝ :=
  opening cell + duration * (∑ edge, incidence donor receiver cell edge * flux edge) + addition cell

theorem advance_inventory (donor receiver : Edge → Cell) (duration : ℝ)
    (opening addition : Cell → ℝ) (flux : Edge → ℝ) :
    (∑ cell, advance donor receiver duration opening addition flux cell) =
      (∑ cell, opening cell) + ∑ cell, addition cell := by
  have cancel : (∑ cell, duration * (∑ edge, incidence donor receiver cell edge * flux edge)) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, incidence_column_sum, zero_mul, Finset.sum_const_zero, mul_zero]
  simp only [advance, Finset.sum_add_distrib, cancel, add_zero]

/-- Embed a physically specified discrete update into the outer rows for
all scheduled slabs. The single parameter valuation `rate` is shared
across slabs and wherever the same parameter key occurs. -/
theorem trace_lifts (horizon : ℕ) (donor receiver : Edge → Cell) (rateKey : Edge → Parameter)
    (rateLo rateHi rate : Parameter → ℝ) (stockLo stockHi stock : ℕ → Cell → ℝ)
    (duration : ℕ → ℝ) (addition : ℕ → Cell → ℝ)
    (rateBounds : ∀ key, rateLo key ≤ rate key ∧ rate key ≤ rateHi key)
    (stockBounds : ∀ slab < horizon, ∀ cell,
      stockLo slab cell ≤ stock slab cell ∧ stock slab cell ≤ stockHi slab cell)
    (physical : ∀ slab < horizon, ∀ cell, stock (slab + 1) cell =
      advance donor receiver (duration slab) (stock slab) (addition slab)
        (fun edge => rate (rateKey edge) * stock slab (donor edge)) cell) :
    ∃ flux : ℕ → Edge → ℝ,
      (∀ slab < horizon, ∀ edge, Rows (rateLo (rateKey edge)) (rateHi (rateKey edge))
        (stockLo slab (donor edge)) (stockHi slab (donor edge))
        (rate (rateKey edge)) (stock slab (donor edge)) (flux slab edge)) ∧
      (∀ slab < horizon, ∀ cell, stock (slab + 1) cell =
        advance donor receiver (duration slab) (stock slab) (addition slab) (flux slab) cell) := by
  refine ⟨fun slab edge => rate (rateKey edge) * stock slab (donor edge), ?_, physical⟩
  intro slab scheduled edge
  exact product_mem (rateBounds (rateKey edge)) (stockBounds slab scheduled (donor edge))

/-- With an exterior receiver, the donor stock leaves the modeled domain. -/
def boundaryIncidence (donor : Edge → Cell) (receiver : Edge → Option Cell) (cell : Cell) (edge : Edge) : ℝ :=
  (if some cell = receiver edge then 1 else 0) - (if cell = donor edge then 1 else 0)

theorem boundaryIncidence_column_sum (donor : Edge → Cell) (receiver : Edge → Option Cell) (edge : Edge) :
    (∑ cell, boundaryIncidence donor receiver cell edge) = if receiver edge = none then -1 else 0 := by
  cases target : receiver edge with
  | none => simp [boundaryIncidence, target, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  | some cell => simp [boundaryIncidence, target, Finset.sum_sub_distrib, Finset.sum_ite_eq']

/-- Sum the finite-volume update on internal cells, retaining exterior export. -/
theorem advance_inventory_with_boundary (donor : Edge → Cell) (receiver : Edge → Option Cell)
    (duration : ℝ) (opening addition : Cell → ℝ) (flux : Edge → ℝ) :
    (∑ cell, (opening cell + duration * (∑ edge, boundaryIncidence donor receiver cell edge * flux edge) +
        addition cell)) =
      (∑ cell, opening cell) + (∑ cell, addition cell) -
        duration * (∑ edge, if receiver edge = none then flux edge else 0) := by
  have exchange :
      (∑ cell, duration * (∑ edge, boundaryIncidence donor receiver cell edge * flux edge)) =
        -(duration * (∑ edge, if receiver edge = none then flux edge else 0)) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, boundaryIncidence_column_sum]
    have pointwise (edge : Edge) :
        (if receiver edge = none then (-1 : ℝ) else 0) * flux edge =
          -(if receiver edge = none then flux edge else 0) := by
      split <;> simp
    simp_rw [pointwise, Finset.sum_neg_distrib, mul_neg]
  simp only [Finset.sum_add_distrib, exchange]
  ring

#print axioms product_mem
#print axioms rows_iff_of_point
#print axioms advance_inventory
#print axioms advance_inventory_with_boundary
#print axioms trace_lifts

end GeoLean.Numerics.CompartmentProductEnvelope
