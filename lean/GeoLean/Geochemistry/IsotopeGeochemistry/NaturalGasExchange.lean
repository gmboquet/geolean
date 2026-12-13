import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import GeoLean.Geochemistry.IsotopeGeochemistry.ExchangeEquilibrium
import GeoLean.Dynamics.FirstOrderBalance

/-! # Gas isotope exchange, finite inventories and methane mixing

Ratios are heavy/light for one isotope system at one temperature.
The clumping calculation uses molecule counts with a separate light-methane
denominator. The closed-box exchange example uses prescribed light pools.
-/

namespace GeoLean.Geochemistry.IsotopeGeochemistry.NaturalGasExchange

open Finset Set

/-- A site exchange partition ratio, with positive harmonic mode factors. -/
noncomputable def beta {n : ℕ} (light heavy : Fin n → ℝ) : ℝ :=
  ∏ i, (heavy i / light i) * (Real.sinh (light i/2) / Real.sinh (heavy i/2))

theorem beta_pos {n : ℕ} {light heavy : Fin n → ℝ}
    (hl : ∀ i, 0 < light i) (hh : ∀ i, 0 < heavy i) : 0 < beta light heavy := by
  apply Finset.prod_pos
  intro i _
  exact mul_pos (div_pos (hh i) (hl i))
    (div_pos (Real.sinh_pos_iff.mpr (half_pos (hl i))) (Real.sinh_pos_iff.mpr (half_pos (hh i))))

/-- The common chemical potential fixes each species' heavy inventory
once its light inventory and the closed total heavy stock are prescribed. -/
theorem closed_inventory {ι : Type} [Fintype ι] {H L q : ι → ℝ} {k μ total : ℝ}
    (hk : 0 < k) (heavy : ∀ i, 0 < H i) (light : ∀ i, 0 < L i) (part : ∀ i, 0 < q i)
    (balance : ∑ j, H j = total)
    (equil : ∀ j, k * Real.log ((H j / L j) / q j) = μ) (i : ι) :
    H i = total * (q i * L i) / ∑ j, q j * L j := by
  have cross (j : ι) : H i * (q j * L j) = H j * (q i * L i) := by
    have eq := StableIsotopeFractionation.exchange_fractionation hk
      (div_pos (heavy i) (light i)) (div_pos (heavy j) (light j))
      (part i) (part j) ((equil i).trans (equil j).symm)
    field_simp [(light i).ne', (light j).ne', (heavy j).ne', (part j).ne'] at eq
    linear_combination eq
  have pos : 0 < ∑ j, q j * L j :=
    Finset.sum_pos (fun j _ => mul_pos (part j) (light j)) ⟨i, mem_univ _⟩
  apply (eq_div_iff pos.ne').mpr
  rw [← balance, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => cross j)

/-- Transfer between two retained pools in a homogeneous closed system.
Forward and reverse first-order rates act on the heavy tracer. -/
theorem exchange_solution (x y : ℝ → ℝ) {a b t T total : ℝ}
    (forward : 0 < a) (reverse : 0 < b)
    (cons : ∀ s ∈ Icc 0 T, x s + y s = total)
    (cont : ContinuousOn x (Icc 0 T))
    (law : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (b*y s-a*x s) (Ici s) s)
    (time : t ∈ Icc 0 T) :
    x t = total*b/(a+b) + (x 0 - total*b/(a+b)) * Real.exp (-(a+b)*t) := by
  have hab := add_pos forward reverse
  have sol := GeoLean.Dynamics.FirstOrderBalance.affine_solution
    (fun s => x s - x 0) (a+b) (b*total - (a+b)*x 0) T hab.ne'
    (by simp) (cont.sub continuousOn_const)
    (by
      intro s hs
      convert (law s hs).sub_const (x 0) using 1
      linear_combination -b * (cons s ⟨hs.1, hs.2.le⟩)) t time
  dsimp only at sol
  rw [neg_mul]
  field_simp [hab.ne'] at sol ⊢
  linarith

/-- For any autonomous vector field, multiplying all rates by c
reparametrizes time and preserves the initial condition. -/
theorem rescale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : ℝ → E) (v : E → E) (c : ℝ) (law : ∀ t, HasDerivAt x (v (x t)) t) :
    (fun s => x (c*s)) 0 = x 0 ∧
    ∀ t, HasDerivAt (fun s => x (c*s)) (c • v (x (c*t))) t := by
  refine ⟨by simp, fun t => ?_⟩
  simpa only [mul_one, Function.comp_def] using
    (law (c*t)).scomp t ((hasDerivAt_id' t).const_mul c)

/-- A reachable product without outflow cannot be stationary at positive
reactant activity. Other source terms may only increase its rate. -/
theorem terminal_product {stock : ℝ → ℝ} {t k reactants extra : ℝ}
    (hk : 0 < k) (hr : 0 < reactants) (he : 0 ≤ extra)
    (source : HasDerivAt stock (k*reactants+extra) t) :
    ¬ HasDerivAt stock 0 t := by
  intro steady
  linarith [source.unique steady, mul_pos hk hr]

/-- Coherent partition factors are also transitive at every temperature. -/
theorem ratio_cycle {co₂ ethane methane : ℝ} (he : 0 < ethane) :
    co₂ / methane = co₂ / ethane * (ethane / methane) := by
  rw [← mul_div_assoc, div_mul_cancel₀ _ he.ne']

/-- Random independent isotope placements in methane. Per unit all-light
methane, mass 18 comprises 12CH₂D₂ and 13CH₃D. -/
noncomputable def random18 (c d : ℝ) := 6*d^2 + 4*c*d

/-- Exchange 13CH₄ + 12CH₃D to 12CH₄ + 13CH₃D. The first two
inventories count 13C and D, the third counts all methane molecules. -/
theorem clump_conservation (l c d cd x : ℝ) :
    (c-x)+(cd+x) = c+cd ∧ (d-x)+(cd+x) = d+cd ∧
    (l+x)+(c-x)+(d-x)+(cd+x) = l+c+d+cd := by
  constructor
  · ring
  constructor <;> ring

/-- The exchange required for a measured mass-18 ratio, retaining
the change in the light denominator. -/
theorem clump_extent {l r target x : ℝ} (pos : 0 < l+x) (lt : target < 1) :
    (l*r+x)/(l+x) = target ↔ x = l*(target-r)/(1-target) := by
  rw [div_eq_iff pos.ne', eq_div_iff (sub_pos.mpr lt).ne']
  constructor <;> intro h <;> linarith

/-- An intermediate clumping ratio can arise by mixing any two bracketing
positive light stocks. The mixing fraction weights total molecules. -/
theorem two_sources {l₁ l₂ low high seen : ℝ}
    (a : 0 < l₁) (b : 0 < l₂) (lower : low < seen) (upper : seen < high) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      ((1-p)*l₁*low + p*l₂*high)/((1-p)*l₁+p*l₂) = seen := by
  have h₁ := mul_pos a (sub_pos.mpr lower)
  have h₂ := mul_pos b (sub_pos.mpr upper)
  have hp := add_pos h₁ h₂
  let p := l₁*(seen-low)/(l₁*(seen-low)+l₂*(high-seen))
  have lp : 0 < p := div_pos h₁ hp
  have up : p < 1 := (div_lt_one hp).mpr (by linarith)
  refine ⟨p, lp, up, (div_eq_iff (add_pos (mul_pos (sub_pos.mpr up) a) (mul_pos lp b)).ne').mpr ?_⟩
  unfold p
  field_simp [hp.ne']
  ring

/-- Contributions of both rare methane species to the reported
mass-18 anomaly. Both enrichments are relative to random abundance. -/
theorem combined_clumping {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (cd dd : ℝ) :
    1000*((4*c*d*(1+cd/1000) + 6*d^2*(1+dd/1000))/random18 c d - 1) =
      (4*c*d*cd + 6*d^2*dd)/random18 c d := by
  unfold random18
  have pos : 0 < 6*d^2+4*c*d := by positivity
  field_simp [pos.ne']
  ring

/-- Detailed balance of methane dissociation and the methyl branch
of butane cleavage with shared unlabelled/labelled rates, after repairing
the sink species. The branch probability affects molecular ratios. -/
theorem methyl_branch {u₁ u₄ um u₃ h l₁ l₄ lm k₁ k₂ k₃ k₄ p : ℝ}
    (a : 0 < k₁) (b : 0 < k₃) (c : 0 < um)
    (methane : k₁*u₁ = k₂*um*h) (tagged : k₁*l₁ = k₂*lm*h)
    (butane : k₃*u₄ = k₄*um*u₃) (branch : p*k₃*l₄ = k₄*lm*u₃) :
    p*l₄*u₁ = l₁*u₄ := by
  have first : u₁*lm = l₁*um := by
    apply mul_left_cancel₀ a.ne'
    linear_combination lm*methane - um*tagged
  have second : p*l₄*um = u₄*lm := by
    apply mul_left_cancel₀ b.ne'
    linear_combination um*branch - lm*butane
  apply mul_right_cancel₀ c.ne'
  linear_combination u₁*second + u₄*first

/-- In a singly labelled inventory the three remaining light atoms
on a tagged butane matter when counting isotope ratios per atom. -/
theorem atomic_ratio {q₁ q₄ : ℝ} (hm : 0 < q₁) (branch : q₄ = 4*q₁) :
    q₄/((4+3*q₄)*q₁) < 1 := by
  rw [branch]
  apply (div_lt_one (by positivity)).mpr
  nlinarith

end GeoLean.Geochemistry.IsotopeGeochemistry.NaturalGasExchange
