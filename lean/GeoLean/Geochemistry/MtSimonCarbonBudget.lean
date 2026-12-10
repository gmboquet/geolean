import GeoLean.Continuum.LocalFieldToCellBalance
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Injected-carbon balance for the Mt. Simon conceptual layer

Liu, Lu, Zhu & Xiao (2011), §§3.2–3.2.2 and 5.3, pp. 297, 302–304.
The 10 m homogeneous radial layer ends at 10 km. Densities are tonnes of
injected CO₂-equivalent per bulk m³ in the mobile, residual, dissolved and
mineral pools (indices 0–3). Native inorganic carbon is outside this tracer
inventory. Time is in years. The integrals use the actual cylindrical face
area, both for radial flux and for shell storage per metre of radius.
-/

namespace GeoLean.Geochemistry.MtSimonCarbonBudget

open MeasureTheory Set Filter
open scoped Topology

noncomputable def area (r : ℝ) : ℝ := 2 * Real.pi * r * 10

structure Layer where
  wellRadius : ℝ
  wellPositive : 0 < wellRadius
  wellInside : wellRadius < 10000
  density : Fin 4 → ℝ → ℝ → ℝ
  densityRate : Fin 4 → ℝ → ℝ → ℝ
  flux : Fin 4 → ℝ → ℝ → ℝ
  fluxSlope : Fin 4 → ℝ → ℝ → ℝ
  /-- Transfer from pool i to j per radial metre per year. -/
  transfer : Fin 4 → Fin 4 → ℝ → ℝ → ℝ
  /-- Net outward advective flux, already integrated over the outer face. -/
  advectiveOut : ℝ → ℝ
  dispersion : ℝ → ℝ
  concentrationGradient : ℝ → ℝ

namespace Layer

noncomputable def storage (m : Layer) (t r : ℝ) : ℝ := ∑ i, area r * m.density i t r
noncomputable def storageRate (m : Layer) (t r : ℝ) : ℝ := ∑ i, area r * m.densityRate i t r
noncomputable def faceFlux (m : Layer) (t r : ℝ) : ℝ := ∑ i, area r * m.flux i t r
noncomputable def inventory (m : Layer) (t : ℝ) : ℝ :=
  ∫ r in m.wellRadius..10000, m.storage t r

/-- Regularity sufficient to differentiate the shell integral at an interior
time. The pointwise time derivatives are for the individual phase densities. -/
structure RegularAt (m : Layer) (t : ℝ) where
  radius : ℝ
  positive : 0 < radius
  bound : ℝ → ℝ
  measurable : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable (m.storage s)
    (volume.restrict (Ioc m.wellRadius 10000))
  integrable : IntegrableOn (m.storage t) (Ioc m.wellRadius 10000)
  rateMeasurable : AEStronglyMeasurable (m.storageRate t)
    (volume.restrict (Ioc m.wellRadius 10000))
  dominated : ∀ᵐ r ∂volume.restrict (Ioc m.wellRadius 10000),
    ∀ s ∈ Metric.ball t radius, ‖m.storageRate s r‖ ≤ bound r
  boundIntegrable : IntegrableOn bound (Ioc m.wellRadius 10000)
  phaseDerivative : ∀ᵐ r ∂volume.restrict (Ioc m.wellRadius 10000),
    ∀ s ∈ Metric.ball t radius, ∀ i, HasDerivAt (fun u => m.density i u r) (m.densityRate i s r) s

/-- Per-pool conservation and flux derivatives on one pumping or shut-in
interval. Exchange appears with opposite signs in donor and receiver. The
outer boundary permits advective export even at zero concentration gradient. -/
structure Window (m : Layer) (a b wellRate : ℝ) where
  ordered : a ≤ b
  continuousStock : ContinuousOn m.inventory (Icc a b)
  advectiveIntegrable : IntervalIntegrable m.advectiveOut volume a b
  regular : ∀ t ∈ Ioo a b, RegularAt m t
  slopeIntegrable : ∀ t ∈ Ioo a b, IntervalIntegrable
    (fun r => ∑ i, m.fluxSlope i t r) volume m.wellRadius 10000
  radialDerivative : ∀ t ∈ Ioo a b, ∀ r ∈ uIcc m.wellRadius 10000, ∀ i,
    HasDerivAt (fun x => area x * m.flux i t x) (m.fluxSlope i t r) r
  poolBalance : ∀ t ∈ Ioo a b, ∀ r ∈ uIcc m.wellRadius 10000, ∀ i,
    area r * m.densityRate i t r + m.fluxSlope i t r =
      (∑ j, m.transfer j i t r) - ∑ j, m.transfer i j t r
  inlet : ∀ t ∈ Ioo a b, m.faceFlux t m.wellRadius = wellRate
  outlet : ∀ t ∈ Ioo a b, m.faceFlux t 10000 =
    m.advectiveOut t - area 10000 * m.dispersion t * m.concentrationGradient t
  farGradient : ∀ t ∈ Ioo a b, m.concentrationGradient t = 0

theorem inventory_change {m : Layer} {a b wellRate : ℝ} (w : Window m a b wellRate) :
    m.inventory b - m.inventory a + (∫ t in a..b, m.advectiveOut t) = (b - a) * wellRate := by
  have derivative (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt m.inventory (wellRate - m.advectiveOut t) t := by
    let h := w.regular t ht
    have phaseTime : ∀ᵐ r ∂volume.restrict (Ioc m.wellRadius 10000),
        ∀ s ∈ Metric.ball t h.radius, HasDerivAt (fun u => m.storage u r) (m.storageRate s r) s := by
      filter_upwards [h.phaseDerivative] with r hr
      intro s hs
      exact HasDerivAt.fun_sum fun i _ => (hr s hs i).const_mul (area r)
    obtain ⟨rateIntegrable, stockDeriv⟩ :=
      hasDerivAt_integral_of_dominated_loc_of_deriv_le h.positive h.measurable
        h.integrable h.rateMeasurable h.dominated h.boundIntegrable phaseTime
    have rateInterval : IntervalIntegrable (m.storageRate t) volume m.wellRadius 10000 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le m.wellInside.le).mpr rateIntegrable
    have localEq (r : ℝ) (hr : r ∈ uIcc m.wellRadius 10000) :
        m.storageRate t r + (∑ i, m.fluxSlope i t r) = 0 := by
      unfold storageRate
      rw [← Finset.sum_add_distrib]
      simp_rw [w.poolBalance t ht r hr]
      rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun i j => m.transfer j i t r), sub_self]
    have spatial := GeoLean.Continuum.LocalFieldToCellBalance.interval_balance_of_local_conservation
      m.wellRadius 10000 (m.storageRate t) (m.faceFlux t) (fun r => ∑ i, m.fluxSlope i t r)
      (fun _ => 0) rateInterval (w.slopeIntegrable t ht)
      (fun r hr => HasDerivAt.fun_sum fun i _ => w.radialDerivative t ht r hr i) localEq
    rw [w.outlet t ht, w.farGradient t ht, w.inlet t ht, intervalIntegral.integral_zero] at spatial
    have totalRate : (∫ r in m.wellRadius..10000, m.storageRate t r) = wellRate - m.advectiveOut t := by
      linarith
    rw [← totalRate]
    change HasDerivAt (fun u => m.inventory u) _ _
    simpa only [inventory, intervalIntegral.integral_of_le m.wellInside.le] using stockDeriv
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le w.ordered w.continuousStock
    derivative (IntervalIntegrable.sub intervalIntegrable_const w.advectiveIntegrable)
  rw [intervalIntegral.integral_sub intervalIntegrable_const w.advectiveIntegrable,
    intervalIntegral.integral_const, smul_eq_mul] at ftc
  linarith

/-- The injection and shut-in windows can have a jump in well flux at year
100. This exact nominal uses the paper's printed annual rate for the 10 m
slice. The result retains signed boundary transport through both periods. -/
theorem retained_after_shutin {m : Layer} {year : ℝ}
    (initial : ∀ i r, r ∈ uIcc m.wellRadius 10000 → m.density i 0 r = 0)
    (injection : Window m 0 100 31526) (shutin : Window m 100 year 0) :
    m.inventory year + (∫ t in (0 : ℝ)..100, m.advectiveOut t) +
      (∫ t in (100 : ℝ)..year, m.advectiveOut t) = 3152600 := by
  have emptyStock : m.inventory 0 = 0 := by
    unfold inventory
    calc
      _ = ∫ _r in m.wellRadius..10000, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        simp [storage, initial _ r hr]
      _ = 0 := intervalIntegral.integral_zero
  linarith [inventory_change injection, inventory_change shutin]

#print axioms inventory_change
#print axioms retained_after_shutin

end Layer
end GeoLean.Geochemistry.MtSimonCarbonBudget
