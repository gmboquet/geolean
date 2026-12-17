import GeoLean.Dynamics.DepthIntegratedMomentumSplit
import Mathlib.Tactic

/-! Exact secants of the depth-integrated momentum flux in a fixed direction.
The primitive velocity at vacuum is zero. The shallow-water normal pressure
coefficient is gravity for the normal momentum and zero for a tangential
component. -/
namespace GeoLean.Dynamics.VacuumMomentumFluxSecant

open DepthIntegratedMomentumSplit (AdmissibleMomentum)

noncomputable def velocity (depth momentum : ℝ) : ℝ :=
  if depth = 0 then 0 else momentum / depth

noncomputable def midpoint (left right : ℝ) : ℝ := (left + right) / 2

noncomputable def advectiveFlux (depth normalMomentum componentMomentum : ℝ) : ℝ :=
  normalMomentum * velocity depth componentMomentum

noncomputable def momentumFlux (pressure depth normalMomentum componentMomentum : ℝ) : ℝ :=
  advectiveFlux depth normalMomentum componentMomentum + pressure * depth ^ 2 / 2

theorem velocity_zero_at_vacuum (momentum : ℝ) : velocity 0 momentum = 0 := by
  simp [velocity]

theorem flux_zero_at_vacuum (pressure normalMomentum componentMomentum : ℝ) :
    momentumFlux pressure 0 normalMomentum componentMomentum = 0 := by
  simp [momentumFlux, advectiveFlux, velocity]

theorem momentum_eq_depth_mul_velocity {depth momentum : ℝ} (dry : depth = 0 → momentum = 0) :
    momentum = depth * velocity depth momentum := by
  by_cases hz : depth = 0
  · simp [hz, dry hz]
  · simp only [velocity, if_neg hz]
    field_simp [hz] <;> ring

theorem advective_eq_primitive {depth normal component : ℝ}
    (h : AdmissibleMomentum depth normal component) :
    advectiveFlux depth normal component = depth * velocity depth normal * velocity depth component := by
  unfold advectiveFlux
  exact congrArg (fun x : ℝ => x * velocity depth component)
    (momentum_eq_depth_mul_velocity fun hz => (h.2 hz).1)

/-- A product secant with mixed endpoint velocities in its depth coefficient. -/
theorem advective_primitive_secant (hL hR uL uR vL vR : ℝ) :
    hR * uR * vR - hL * uL * vL =
      midpoint uL uR * (hR * vR - hL * vL) +
      midpoint vL vR * (hR * uR - hL * uL) -
      midpoint (uL * vR) (uR * vL) * (hR - hL) := by
  unfold midpoint
  ring

theorem advective_flux_secant {hL hR nL nR qL qR : ℝ}
    (left : AdmissibleMomentum hL nL qL) (right : AdmissibleMomentum hR nR qR) :
    advectiveFlux hR nR qR - advectiveFlux hL nL qL =
      midpoint (velocity hL nL) (velocity hR nR) * (qR - qL) +
      midpoint (velocity hL qL) (velocity hR qR) * (nR - nL) -
      midpoint (velocity hL nL * velocity hR qR) (velocity hR nR * velocity hL qL) * (hR - hL) := by
  have hnl := momentum_eq_depth_mul_velocity (fun hz => (left.2 hz).1)
  have hnr := momentum_eq_depth_mul_velocity (fun hz => (right.2 hz).1)
  have hql := momentum_eq_depth_mul_velocity (fun hz => (left.2 hz).2)
  have hqr := momentum_eq_depth_mul_velocity (fun hz => (right.2 hz).2)
  rw [advective_eq_primitive right, advective_eq_primitive left, advective_primitive_secant]
  simp only [← hnl, ← hnr, ← hql, ← hqr]

private theorem abs_midpoint_le {a b cap : ℝ} (ha : |a| ≤ cap) (hb : |b| ≤ cap) :
    |midpoint a b| ≤ cap := by
  unfold midpoint
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  linarith only [abs_add_le a b, ha, hb]

private theorem abs_product_le {a b capA capB : ℝ} (ha : |a| ≤ capA) (hb : |b| ≤ capB) :
    |a * b| ≤ capA * capB := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem advective_flux_difference_bound {hL hR nL nR qL qR Vn Vj : ℝ}
    (left : AdmissibleMomentum hL nL qL) (right : AdmissibleMomentum hR nR qR)
    (nl : |velocity hL nL| ≤ Vn) (nr : |velocity hR nR| ≤ Vn)
    (ql : |velocity hL qL| ≤ Vj) (qr : |velocity hR qR| ≤ Vj) :
    |advectiveFlux hR nR qR - advectiveFlux hL nL qL| ≤
      Vn * |qR - qL| + Vj * |nR - nL| + Vn * Vj * |hR - hL| := by
  rw [advective_flux_secant left right]
  apply (abs_sub _ _).trans
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact abs_product_le (abs_midpoint_le nl nr) le_rfl
  · exact abs_product_le (abs_midpoint_le ql qr) le_rfl
  · exact abs_product_le (abs_midpoint_le (abs_product_le nl qr) (abs_product_le nr ql)) le_rfl

theorem hydrostatic_pressure_difference (pressure hL hR : ℝ) :
    pressure * hR ^ 2 / 2 - pressure * hL ^ 2 / 2 =
      pressure * midpoint hL hR * (hR - hL) := by
  unfold midpoint
  ring

theorem hydrostatic_pressure_difference_bound {pressure hL hR H : ℝ}
    (hp : 0 ≤ pressure) (hl : 0 ≤ hL) (hr : 0 ≤ hR) (hLmax : hL ≤ H) (hRmax : hR ≤ H) :
    |pressure * hR ^ 2 / 2 - pressure * hL ^ 2 / 2| ≤ pressure * H * |hR - hL| := by
  rw [hydrostatic_pressure_difference]
  have hmean : |midpoint hL hR| ≤ H :=
    abs_midpoint_le (by simpa only [abs_of_nonneg hl] using hLmax)
      (by simpa only [abs_of_nonneg hr] using hRmax)
  exact abs_product_le (abs_product_le (by rw [abs_of_nonneg hp]) hmean) le_rfl

/-- Uniform in the lower depth, including an exactly dry endpoint. -/
theorem momentum_flux_difference_bound {pressure hL hR nL nR qL qR H Vn Vj : ℝ}
    (hp : 0 ≤ pressure)
    (left : AdmissibleMomentum hL nL qL) (right : AdmissibleMomentum hR nR qR)
    (hLmax : hL ≤ H) (hRmax : hR ≤ H)
    (nl : |velocity hL nL| ≤ Vn) (nr : |velocity hR nR| ≤ Vn)
    (ql : |velocity hL qL| ≤ Vj) (qr : |velocity hR qR| ≤ Vj) :
    |momentumFlux pressure hR nR qR - momentumFlux pressure hL nL qL| ≤
      (Vn * Vj + pressure * H) * |hR - hL| + Vj * |nR - nL| + Vn * |qR - qL| := by
  unfold momentumFlux
  rw [show advectiveFlux hR nR qR + pressure * hR ^ 2 / 2 -
        (advectiveFlux hL nL qL + pressure * hL ^ 2 / 2) =
      (advectiveFlux hR nR qR - advectiveFlux hL nL qL) +
        (pressure * hR ^ 2 / 2 - pressure * hL ^ 2 / 2) by ring]
  refine (abs_add_le _ _).trans ((add_le_add
    (advective_flux_difference_bound left right nl nr ql qr)
    (hydrostatic_pressure_difference_bound hp left.1 right.1 hLmax hRmax)).trans_eq ?_)
  ring

end GeoLean.Dynamics.VacuumMomentumFluxSecant
