import Mathlib.Tactic

/-!
Conditional identities for the closed column in the GC060 mixing study.
x increases downward. The tracer and upward buoyancy are transported by
the same symmetric pair exchanges. All quantities use coherent SI units.
-/
namespace GeoLean.Numerics.StratifiedExchange

def suppression (background enhancement shear floor a b dz : ℚ) : ℚ :=
  background + enhancement * ((shear ^ 2 + floor) /
    (shear ^ 2 + floor + |a - b| / dz))

theorem label_symmetry (k c s r a b h : ℚ) :
    suppression k c (-s) r b a h = suppression k c s r a b h := by
  unfold suppression
  rw [neg_sq, abs_sub_comm b a]

/-- After exchange of fraction f of two equal volumes. -/
def update (x y f : ℚ) : ℚ := x - f * (x - y)

theorem conserved (x y f : ℚ) :
    update x y f + update y x f = x + y := by
  unfold update
  ring

theorem positive_contraction {x y f : ℚ} (order : y ≤ x) (hy : 0 ≤ y)
    (hf : 0 ≤ f) (stable : 2 * f ≤ 1) :
    0 ≤ update y x f ∧ update y x f ≤ update x y f ∧ update x y f ≤ x := by
  unfold update
  have d := sub_nonneg.mpr order
  have lo := mul_nonneg hf d
  have hi := mul_nonneg (sub_nonneg.mpr stable) d
  constructor
  · linarith
  constructor <;> linarith

/-- For an ordered four-cell column, the new central difference is
the surviving central jump plus contributions from both neighbours. -/
theorem central_order {a b c d u f v : ℚ}
    (ab : b ≤ a) (bc : c ≤ b) (cd : d ≤ c) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hf : 2 * f ≤ 1) :
    c + f * (b - c) - v * (c - d) ≤ b + u * (a - b) - f * (b - c) := by
  linarith [mul_nonneg hu (sub_nonneg.mpr ab),
    mul_nonneg hv (sub_nonneg.mpr cd),
    mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr bc)]

/-- Equal local exchange weights preserve an affine relation, even
if those weights are recalculated nonlinearly before every step. -/
def move (left center right u v : ℚ) : ℚ :=
  center + u * (left - center) - v * (center - right)

theorem co_transport (a b c u v slope offset : ℚ) :
    move (slope * a + offset) (slope * b + offset) (slope * c + offset) u v =
      slope * move a b c u v + offset := by
  unfold move
  ring

theorem central_work (a b slope offset density volume dz : ℚ) :
    density * dz * (volume * ((slope * a + offset) - (slope * b + offset))) =
      density * dz * slope * (volume * (a - b)) := by
  ring

/-- With signed upward buoyancy and a downward cell index, the
positive change of potential energy uses the first moment of the
buoyancy increments. The face fluxes telescope exactly. -/
theorem moment (left center right density dz : ℚ) :
    density * dz * ((left - center) + 2 * (center - right) + 3 * right) =
      density * dz * left + density * dz * center + density * dz * right := by
  ring

structure Step where
  centralMass : ℚ
  otherWork : ℚ
  heat : ℚ
  supply : ℚ

def balance (factor : ℚ) (s : Step) : ℚ :=
  s.supply - (factor * s.centralMass + s.otherWork + s.heat)

def available (opening : ℚ) (ss : List Step) : ℚ :=
  opening + (ss.map Step.supply).sum

/-- A time subdivision cannot evade this bound at fixed vertical
spacing when other faces require work and heat is nonnegative. -/
theorem integrated_work (factor opening : ℚ) (ss : List Step)
    (other : ∀ s ∈ ss, 0 ≤ s.otherWork ∧ 0 ≤ s.heat)
    (stock : 0 ≤ opening + (ss.map (balance factor)).sum) :
    factor * (ss.map Step.centralMass).sum ≤ available opening ss := by
  have bound : (ss.map (balance factor)).sum +
      factor * (ss.map Step.centralMass).sum ≤ (ss.map Step.supply).sum := by
    clear stock
    induction ss with
    | nil => simp
    | cons s ss ih =>
      obtain ⟨ha, hb⟩ := other s (by simp)
      have ht := ih (fun z hz => other z (List.mem_cons_of_mem _ hz))
      simp only [List.map_cons, List.sum_cons, balance] at ht ⊢
      linarith
  unfold available
  linarith

/-- Reject the common transport model if even the lowest compatible
net tracer transfer would spend more than the whole external budget. -/
theorem incompatible {factor opening measured radius : ℚ} {ss : List Step}
    (hf : 0 ≤ factor) (other : ∀ s ∈ ss, 0 ≤ s.otherWork ∧ 0 ≤ s.heat)
    (tooSmall : available opening ss < factor * (measured - radius))
    (matches : |(ss.map Step.centralMass).sum - measured| ≤ radius) :
    opening + (ss.map (balance factor)).sum < 0 := by
  by_contra! h
  have low : measured - radius ≤ (ss.map Step.centralMass).sum := by
    linarith [(abs_le.mp matches).1]
  exact (not_le.mpr tooSmall)
    ((mul_le_mul_of_nonneg_left low hf).trans (integrated_work factor opening ss other h))

theorem four_layer_example :
    (20 : ℚ) < 1000 * (1 / 2) * (1 / 2) * (1 / 10 - 1 / 100) := by
  norm_num

end GeoLean.Numerics.StratifiedExchange
