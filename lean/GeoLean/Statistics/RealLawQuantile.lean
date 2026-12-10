import Mathlib.Probability.CDF

/-!
# Interior quantiles of real probability laws

The generalized inverse of a CDF has a threshold characterization
at every interior probability level. Jumps and tied quantiles are allowed.
-/

namespace GeoLean.Statistics.RealLawQuantile

open MeasureTheory ProbabilityTheory Set Filter

noncomputable section

def quantile (F : Measure ℝ) (level : ℝ) : ℝ :=
  sInf {x | level ≤ cdf F x}

theorem quantile_le_iff (F : Measure ℝ) (level : ℝ) (h₀ : 0 < level) (h₁ : level < 1)
    (t : ℝ) : quantile F level ≤ t ↔ level ≤ cdf F t := by
  let upper := {x : ℝ | level ≤ cdf F x}
  have hn : upper.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_order.1 (tendsto_cdf_atTop F)).1 level h₁).exists
    exact ⟨x, hx.le⟩
  have hb : BddBelow upper := by
    obtain ⟨x, hx⟩ := ((tendsto_order.1 (tendsto_cdf_atBot F)).2 level h₀).exists
    refine ⟨x, fun y hy => ?_⟩
    by_contra! h
    exact (not_le_of_gt (lt_of_le_of_lt ((monotone_cdf F) h.le) hx)) hy
  let q := quantile F level
  have hq : q = sInf upper := rfl
  have hmem : level ≤ cdf F q := by
    by_contra! h
    have hnear : ∀ᶠ x in nhdsWithin q (Ici q), cdf F x < level :=
      (tendsto_order.1 ((cdf F).right_continuous q)).2 level h
    obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hnear)
    have hbound : q + δ ≤ q := by
      rw [hq]
      refine le_csInf hn fun x hx => ?_
      by_contra! hlt
      have hqx : q ≤ x := hq ▸ csInf_le hb hx
      have hdist : dist x q < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqx)]
        linarith
      exact (not_le_of_gt (hclose hdist hqx)) hx
    linarith
  exact ⟨fun h => hmem.trans ((monotone_cdf F) h), fun h => csInf_le hb h⟩

theorem quantile_mono_level (F : Measure ℝ) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : b < 1) : quantile F a ≤ quantile F b := by
  apply (quantile_le_iff F a ha (hab.trans_lt hb) _).2
  exact hab.trans ((quantile_le_iff F b (ha.trans_le hab) hb _).1 le_rfl)

end

end GeoLean.Statistics.RealLawQuantile
