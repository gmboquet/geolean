import GeoLean.Numerics.NonlinearCompartmentStability

/-! Disturbance transport for donor-dependent compartment steps. Edge and
external-supply errors compare the two laws at one identical opening. -/
namespace GeoLean.Numerics.CompartmentDisturbance

open scoped BigOperators
open CompartmentProductEnvelope (boundaryIncidence)
open NonlinearCompartmentStability (Law weightedGap weightedGap_triangle trace_gap)

variable {Cell Edge : Type*} [Fintype Cell] [DecidableEq Cell] [Fintype Edge]

/-- Replace the rates and external supply on the same registered edge graph. -/
def withInputs (reference : Law Cell Edge) (rate : Edge → ℝ → ℝ) (supply : Cell → ℝ) : Law Cell Edge :=
  { reference with rate := rate, supply := supply }

def fluxDifference (reference : Law Cell Edge) (rate : Edge → ℝ → ℝ) (stock : Cell → ℝ) (edge : Edge) : ℝ :=
  rate edge (stock (reference.donor edge)) - reference.rate edge (stock (reference.donor edge))

def incidentDifference (reference : Law Cell Edge) (edgeDifference : Edge → ℝ) (cell : Cell) : ℝ :=
  ∑ edge, boundaryIncidence reference.donor reference.receiver cell edge * edgeDifference edge

def incidentLower (reference : Law Cell Edge) (lower upper : Edge → ℝ) (cell : Cell) : ℝ :=
  ∑ edge, min (boundaryIncidence reference.donor reference.receiver cell edge * lower edge)
    (boundaryIncidence reference.donor reference.receiver cell edge * upper edge)

def incidentUpper (reference : Law Cell Edge) (lower upper : Edge → ℝ) (cell : Cell) : ℝ :=
  ∑ edge, max (boundaryIncidence reference.donor reference.receiver cell edge * lower edge)
    (boundaryIncidence reference.donor reference.receiver cell edge * upper edge)

private theorem signed_product_mem {coefficient lower value upper : ℝ}
    (lowerBound : lower ≤ value) (upperBound : value ≤ upper) :
    min (coefficient * lower) (coefficient * upper) ≤ coefficient * value ∧
      coefficient * value ≤ max (coefficient * lower) (coefficient * upper) := by
  rcases le_total 0 coefficient with nonnegative | nonpositive
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left lowerBound nonnegative),
      (mul_le_mul_of_nonneg_left upperBound nonnegative).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left upperBound nonpositive),
      (mul_le_mul_of_nonpos_left lowerBound nonpositive).trans (le_max_left _ _)⟩

/-- Use the same signed error for both incident cells. The incidence of a
self-edge is zero before accumulating either endpoint. -/
theorem incident_enclosure (reference : Law Cell Edge) {lower difference upper : Edge → ℝ}
    (edgeBounds : ∀ edge, lower edge ≤ difference edge ∧ difference edge ≤ upper edge) (cell : Cell) :
    incidentLower reference lower upper cell ≤ incidentDifference reference difference cell ∧
      incidentDifference reference difference cell ≤ incidentUpper reference lower upper cell := by
  unfold incidentLower incidentDifference incidentUpper
  constructor
  · exact Finset.sum_le_sum fun edge _ => (signed_product_mem
      (coefficient := boundaryIncidence reference.donor reference.receiver cell edge)
      (edgeBounds edge).1 (edgeBounds edge).2).1
  · exact Finset.sum_le_sum fun edge _ => (signed_product_mem
      (coefficient := boundaryIncidence reference.donor reference.receiver cell edge)
      (edgeBounds edge).1 (edgeBounds edge).2).2

/-- Exact subtraction between two input laws at one stock. An edge error
is a signed rate difference, and the duration converts it to inventory. -/
theorem same_state_step_difference (reference : Law Cell Edge) (rate : Edge → ℝ → ℝ) (supply stock : Cell → ℝ)
    (duration : ℝ) (cell : Cell) :
    (withInputs reference rate supply).step duration stock cell - reference.step duration stock cell =
      duration * (incidentDifference reference (fluxDifference reference rate stock) cell +
        (supply cell - reference.supply cell)) := by
  simp only [Law.step, withInputs, incidentDifference, fluxDifference, mul_sub, Finset.sum_sub_distrib]
  ring

theorem same_state_step_enclosure (reference : Law Cell Edge) (rate : Edge → ℝ → ℝ) (supply stock : Cell → ℝ)
    {duration : ℝ} (clock : 0 ≤ duration) {edgeLo edgeHi : Edge → ℝ} {supplyLo supplyHi : Cell → ℝ}
    (edgeBounds : ∀ edge, edgeLo edge ≤ fluxDifference reference rate stock edge ∧
      fluxDifference reference rate stock edge ≤ edgeHi edge)
    (supplyBounds : ∀ cell, supplyLo cell ≤ supply cell - reference.supply cell ∧
      supply cell - reference.supply cell ≤ supplyHi cell) (cell : Cell) :
    duration * (incidentLower reference edgeLo edgeHi cell + supplyLo cell) ≤
      (withInputs reference rate supply).step duration stock cell - reference.step duration stock cell ∧
    (withInputs reference rate supply).step duration stock cell - reference.step duration stock cell ≤
      duration * (incidentUpper reference edgeLo edgeHi cell + supplyHi cell) := by
  have bound := incident_enclosure reference edgeBounds cell
  rw [same_state_step_difference]
  exact ⟨mul_le_mul_of_nonneg_left (add_le_add bound.1 (supplyBounds cell).1) clock,
    mul_le_mul_of_nonneg_left (add_le_add bound.2 (supplyBounds cell).2) clock⟩

def intervalWeightedRadius (weights lower upper : Cell → ℝ) : ℝ :=
  ∑ cell, weights cell * max |lower cell| |upper cell|

private theorem absolute_le_endpoint_max {lower value upper : ℝ}
    (lo : lower ≤ value) (hi : value ≤ upper) : |value| ≤ max |lower| |upper| := by
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans lo),
    hi.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Keep coefficient and supply contributions as separate weighted sums.
The state gap belongs to a different comparison. -/
theorem same_state_step_gap (reference : Law Cell Edge) (rate : Edge → ℝ → ℝ)
    (supply stock weights : Cell → ℝ) {duration : ℝ} (clock : 0 ≤ duration)
    (positiveWeights : ∀ cell, 0 ≤ weights cell) {edgeLo edgeHi : Edge → ℝ} {supplyLo supplyHi : Cell → ℝ}
    (edgeBounds : ∀ edge, edgeLo edge ≤ fluxDifference reference rate stock edge ∧
      fluxDifference reference rate stock edge ≤ edgeHi edge)
    (supplyBounds : ∀ cell, supplyLo cell ≤ supply cell - reference.supply cell ∧
      supply cell - reference.supply cell ≤ supplyHi cell) :
    weightedGap weights ((withInputs reference rate supply).step duration stock) (reference.step duration stock) ≤
      duration * intervalWeightedRadius weights (incidentLower reference edgeLo edgeHi)
        (incidentUpper reference edgeLo edgeHi) + duration * intervalWeightedRadius weights supplyLo supplyHi := by
  rw [weightedGap, intervalWeightedRadius, intervalWeightedRadius, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro cell _
  have edge := incident_enclosure reference edgeBounds cell
  have edgeAbs := absolute_le_endpoint_max edge.1 edge.2
  have supplyAbs := absolute_le_endpoint_max (supplyBounds cell).1 (supplyBounds cell).2
  rw [same_state_step_difference, abs_mul, abs_of_nonneg clock]
  calc
    _ ≤ weights cell * (duration * (|incidentDifference reference (fluxDifference reference rate stock) cell| +
        |supply cell - reference.supply cell|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) clock) (positiveWeights cell)
    _ ≤ weights cell * (duration * (max |incidentLower reference edgeLo edgeHi cell|
        |incidentUpper reference edgeLo edgeHi cell| + max |supplyLo cell| |supplyHi cell|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add edgeAbs supplyAbs) clock) (positiveWeights cell)
    _ = _ := by ring

/-- Advance with the admitted reference map when comparing different states.
Evaluate the model discrepancy at the identical true opening. The actual
map need not be nonexpansive. -/
theorem trace_gap_with_disturbance (weights : Cell → ℝ) (exactTrace discreteTrace : ℕ → Cell → ℝ)
    (reference actual : ℕ → (Cell → ℝ) → Cell → ℝ) (temporal coefficient supply projection : ℕ → ℝ) (n : ℕ)
    (nonnegative : ∀ cell, 0 ≤ weights cell)
    (stable : ∀ i < n, weightedGap weights (reference i (exactTrace i)) (reference i (discreteTrace i)) ≤
      weightedGap weights (exactTrace i) (discreteTrace i))
    (sameOpeningTemporal : ∀ i < n, weightedGap weights (exactTrace (i + 1)) (actual i (exactTrace i)) ≤ temporal i)
    (sameOpeningDisturbance : ∀ i < n, weightedGap weights (actual i (exactTrace i)) (reference i (exactTrace i)) ≤
      coefficient i + supply i)
    (rounding : ∀ i < n, weightedGap weights (reference i (discreteTrace i)) (discreteTrace (i + 1)) ≤ projection i) :
    weightedGap weights (exactTrace n) (discreteTrace n) ≤ weightedGap weights (exactTrace 0) (discreteTrace 0) +
      (∑ i ∈ Finset.range n, temporal i) + (∑ i ∈ Finset.range n, coefficient i) +
      (∑ i ∈ Finset.range n, supply i) + ∑ i ∈ Finset.range n, projection i := by
  have localDefect (i : ℕ) (hi : i < n) :
      weightedGap weights (exactTrace (i + 1)) (reference i (exactTrace i)) ≤
        temporal i + (coefficient i + supply i) :=
    (weightedGap_triangle weights _ _ _ nonnegative).trans
      (add_le_add (sameOpeningTemporal i hi) (sameOpeningDisturbance i hi))
  have bound := trace_gap weights exactTrace discreteTrace reference
    (fun i => temporal i + (coefficient i + supply i)) projection n nonnegative stable localDefect rounding
  simp only [Finset.sum_add_distrib] at bound
  linarith only [bound]

/-- Extract a donor coordinate from the weighted stock error when its
weight is strictly positive. -/
theorem donor_state_gap (weights first second : Cell → ℝ) (donor : Cell)
    (nonnegative : ∀ cell, 0 ≤ weights cell) (donorPositive : 0 < weights donor) :
    |first donor - second donor| ≤ weightedGap weights first second / weights donor := by
  apply (le_div_iff₀ donorPositive).mpr
  rw [mul_comm]
  exact Finset.single_le_sum
    (fun cell _ => mul_nonneg (nonnegative cell) (abs_nonneg (first cell - second cell)))
    (Finset.mem_univ donor)

/-- A signed coefficient error evaluated at the actual donor stock stays
separate from the stock error under the reference rate and the readout's
time-discretization error. -/
theorem outlet_readout_enclosure
    {truth actualRate referenceRate actualStock referenceStock rateUpper stockGap : ℝ}
    {coefficientLo coefficientHi temporalLo temporalHi : ℝ}
    (referenceNonnegative : 0 ≤ referenceRate) (referenceUpper : referenceRate ≤ rateUpper)
    (stock : |actualStock - referenceStock| ≤ stockGap)
    (coefficient : coefficientLo ≤ (actualRate - referenceRate) * actualStock ∧
      (actualRate - referenceRate) * actualStock ≤ coefficientHi)
    (temporal : temporalLo ≤ truth - actualRate * actualStock ∧ truth - actualRate * actualStock ≤ temporalHi) :
    coefficientLo - rateUpper * stockGap + temporalLo ≤ truth - referenceRate * referenceStock ∧
      truth - referenceRate * referenceStock ≤ coefficientHi + rateUpper * stockGap + temporalHi := by
  have state : |referenceRate * (actualStock - referenceStock)| ≤ rateUpper * stockGap := by
    rw [abs_mul, abs_of_nonneg referenceNonnegative]
    exact mul_le_mul referenceUpper stock (abs_nonneg _) (referenceNonnegative.trans referenceUpper)
  obtain ⟨stateLo, stateHi⟩ := abs_le.mp state
  have split : truth - referenceRate * referenceStock =
      (actualRate - referenceRate) * actualStock + referenceRate * (actualStock - referenceStock) +
        (truth - actualRate * actualStock) := by ring
  rw [split]
  constructor
  · simpa only [sub_eq_add_neg] using add_le_add (add_le_add coefficient.1 stateLo) temporal.1
  · exact add_le_add (add_le_add coefficient.2 stateHi) temporal.2

#print axioms incident_enclosure
#print axioms same_state_step_difference
#print axioms same_state_step_enclosure
#print axioms same_state_step_gap
#print axioms trace_gap_with_disturbance
#print axioms donor_state_gap
#print axioms outlet_readout_enclosure

end GeoLean.Numerics.CompartmentDisturbance
