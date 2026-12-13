import Mathlib.Tactic

/-! # Second-order electronic energies at fixed geometries

The projected first-order equation and positive excitation denominators
are physical and basis-set hypotheses. The bounds below do not assume
that two stationary structures are joined by a reaction path. -/
namespace GeoLean.Geochemistry.MolecularKinetics.ElectronicCorrelation

variable {I : Type} [Fintype I]

/-- Projection of the first-order equation onto orthogonal excitations.
A diagonal excitation operator with positive gaps gives negative
second-order energy, with equality allowed for vanishing coupling. -/
theorem projected_energy (d v t : I → ℝ)
    (gap : ∀ i, 0 < d i) (project : ∀ i, d i * t i + v i = 0) :
    (∑ i, v i * t i) = -∑ i, v i ^ 2 / d i ∧ (∑ i, v i * t i) ≤ 0 := by
  have h : (∑ i, v i * t i) = -∑ i, v i ^ 2 / d i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hd := gap i
    field_simp
    nlinarith only [congrArg (fun x => v i * x) (project i)]
  exact ⟨h, by rw [h]; exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (gap i).le)⟩

/-- Exchange of the two virtual indices permutes the sum and leaves its
denominator unchanged. This equates the spin decomposition in the code
with the direct-minus-exchange expression in a closed shell. -/
theorem spin_sum (swap : Equiv.Perm I) (g d : I → ℝ) (symm : ∀ i, d (swap i) = d i) :
    (∑ i, (g i ^ 2 + (g i - g (swap i))^2/2) / d i) =
    ∑ i, g i * (2*g i - g (swap i)) / d i := by
  have h : (∑ i, g (swap i)^2 / d i) = ∑ i, g i ^ 2 / d i := by
    simpa only [symm] using (Equiv.sum_comp swap (fun i => g i^2 / d i))
  have id (i : I) : (g i ^ 2 + (g i - g (swap i))^2/2) / d i =
      g i * (2*g i - g (swap i)) / d i +
        (g (swap i)^2 / d i - g i^2 / d i)/2 := by ring
  simp_rw [id]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, h]
  ring

/-- An inexact amplitude solve at fixed integrals and gaps. -/
theorem amplitude_error (d v t approx err : I → ℝ)
    (gap : ∀ i, 0 < d i) (project : ∀ i, d i * t i + v i = 0)
    (residual : ∀ i, |d i * approx i + v i| ≤ err i) :
    |(∑ i, v i * approx i) - ∑ i, v i * t i| ≤
      ∑ i, |v i| * (err i / d i) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [le_div_iff₀ (gap i), ← abs_of_pos (gap i), ← abs_mul,
    show (approx i - t i)*d i = d i * approx i + v i by linarith [project i]]
  exact residual i

/-- Reference-state errors subtract. A shift common to all geometries
cancels. Independent radii on the two energies add. -/
theorem barrier_error {s a s' a' c es ea : ℝ}
    (saddle : |s'-s-c| ≤ es) (minimum : |a'-a-c| ≤ ea) :
    |(s'-a')-(s-a)| ≤ es+ea := by
  rw [show s'-a'-(s-a) = (s'-s-c)-(a'-a-c) by ring]
  exact (abs_sub _ _).trans (add_le_add saddle minimum)

/-- A separated-fragment reference isolates the two contributions to a
barrier discrepancy without assuming the same adsorption site. -/
theorem adsorption_cycle (s a f S A F : ℝ) :
    (s-a)-(S-A) = ((s-f)-(S-F))-((a-f)-(A-F)) := by ring

end GeoLean.Geochemistry.MolecularKinetics.ElectronicCorrelation
