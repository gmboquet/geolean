import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Exact mechanical-energy accounting for a depth-integrated transport,
source and fixed-depth linear drag split. The transport and source bounds
are supplied by the caller for the selected support. -/
namespace GeoLean.Dynamics.DepthIntegratedMomentumSplit

def AdmissibleMomentum (depth east north : ℝ) : Prop :=
  0 ≤ depth ∧ (depth = 0 → east = 0 ∧ north = 0)

/-- Kinetic energy per plan area and density, with the vacuum value explicit. -/
noncomputable def kineticEnergy (depth east north : ℝ) : ℝ :=
  if depth = 0 then 0 else (east ^ 2 + north ^ 2) / (2 * depth)

/-- The potential energy may be any fixed function of the unchanged depth. -/
noncomputable def mechanicalEnergy (potential depth east north : ℝ) : ℝ :=
  potential + kineticEnergy depth east north

theorem damped_admissible {depth east north : ℝ} (factor : ℝ)
    (h : AdmissibleMomentum depth east north) :
    AdmissibleMomentum depth (east / factor) (north / factor) := by
  refine ⟨h.1, ?_⟩
  intro dry
  obtain ⟨he, hn⟩ := h.2 dry
  simp [he, hn]

theorem kinetic_nonnegative {depth : ℝ} (east north : ℝ) (h : 0 ≤ depth) :
    0 ≤ kineticEnergy depth east north := by
  by_cases dry : depth = 0
  · simp [kineticEnergy, dry]
  · simpa only [kineticEnergy, if_neg dry] using
      div_nonneg (add_nonneg (sq_nonneg east) (sq_nonneg north))
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h)

theorem kinetic_divided_momentum (depth east north factor : ℝ) (hf : factor ≠ 0) :
    kineticEnergy depth (east / factor) (north / factor) =
      kineticEnergy depth east north / factor ^ 2 := by
  by_cases dry : depth = 0
  · simp [kineticEnergy, dry]
  · simp only [kineticEnergy, if_neg dry]
    field_simp [dry, hf] <;> ring

theorem backward_drag_factor {duration coefficient : ℝ} (ht : 0 ≤ duration) (hk : 0 ≤ coefficient) :
    1 ≤ 1 + duration * coefficient := by
  linarith only [mul_nonneg ht hk]

theorem mechanical_damping_loss (potential depth east north factor : ℝ) (hf : factor ≠ 0) :
    mechanicalEnergy potential depth east north -
      mechanicalEnergy potential depth (east / factor) (north / factor) =
        kineticEnergy depth east north * (1 - 1 / factor ^ 2) := by
  unfold mechanicalEnergy
  rw [kinetic_divided_momentum _ _ _ _ hf]
  simp only [div_eq_mul_inv, one_mul]
  ring

theorem mechanical_damping_nonincrease {depth factor : ℝ} (potential east north : ℝ)
    (h : AdmissibleMomentum depth east north) (hf : 1 ≤ factor) :
    mechanicalEnergy potential depth (east / factor) (north / factor) ≤
      mechanicalEnergy potential depth east north := by
  have nonzero : factor ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hf)
  have square_bound : 1 ≤ factor ^ 2 := by
    nlinarith only [hf, sq_nonneg (factor - 1)]
  have square_pos : 0 < factor ^ 2 := lt_of_lt_of_le zero_lt_one square_bound
  have nonnegative := kinetic_nonnegative east north h.1
  have contraction :
      kineticEnergy depth east north / factor ^ 2 ≤ kineticEnergy depth east north :=
    (div_le_iff₀ square_pos).2
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left square_bound nonnegative)
  unfold mechanicalEnergy
  rw [kinetic_divided_momentum _ _ _ _ nonzero]
  exact add_le_add_left contraction potential

/-- The three energy changes telescope even when the source increases energy. -/
theorem split_energy_identity (area opening transported sourced closing outward : ℝ) :
    area * (closing - opening) + outward =
      (area * (transported - opening) + outward) +
      area * (sourced - transported) + area * (closing - sourced) := by
  ring

theorem split_energy_upper_bound
    {area opening transported sourced closing outward transportCap sourceCap dragCap : ℝ}
    (transport : area * (transported - opening) + outward ≤ transportCap)
    (source : area * (sourced - transported) ≤ sourceCap)
    (drag : area * (closing - sourced) ≤ dragCap) :
    area * (closing - opening) + outward ≤ transportCap + sourceCap + dragCap := by
  rw [split_energy_identity area opening transported sourced closing outward]
  exact add_le_add (add_le_add transport source) drag

/-- A certified transport residual and a signed source-stage energy bound
combine with fixed-depth backward-Euler drag for wet and dry cells. -/
theorem backward_drag_split_upper_bound
    {area opening transported outward transportCap sourceCap : ℝ}
    {potential depth east north duration coefficient : ℝ}
    (hArea : 0 ≤ area) (hTime : 0 ≤ duration) (hDrag : 0 ≤ coefficient)
    (hState : AdmissibleMomentum depth east north)
    (transport : area * (transported - opening) + outward ≤ transportCap)
    (source : area * (mechanicalEnergy potential depth east north - transported) ≤ sourceCap) :
    area * (mechanicalEnergy potential depth (east / (1 + duration * coefficient))
      (north / (1 + duration * coefficient)) - opening) + outward ≤ transportCap + sourceCap := by
  have monotone := mechanical_damping_nonincrease potential east north hState
    (backward_drag_factor hTime hDrag)
  have drag := mul_nonpos_of_nonneg_of_nonpos hArea (sub_nonpos.mpr monotone)
  have bound := split_energy_upper_bound transport source drag
  simpa only [add_zero] using bound

end GeoLean.Dynamics.DepthIntegratedMomentumSplit
