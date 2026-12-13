import GeoLean.Geochemistry.IsotopeGeochemistry.SulfurPathwayBounds

/-! # Isotope fractionation, mixing and measurement bounds -/

namespace GeoLean.Geochemistry.IsotopeGeochemistry.FractionationConstraints

/-- A gas parcel with cumulative light-isotope loss K has light fraction f
and heavy fraction g. In a closed system all missing isotope is product. -/
theorem paired_sign {K α R std : ℝ} (extent : 0 < K) (feed : 0 < R)
    (ref : 0 < std) (rate : α ≤ 1) :
    let f := Real.exp (-K)
    let g := Real.exp (-(α*K))
    1000 * (R * (1-g) / (1-f) / std - 1) ≤ 1000 * (R * g / f / std - 1) := by
  intro f g
  have pf : 0 < f := Real.exp_pos _
  have cf : f < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have fg : f ≤ g := Real.exp_le_exp.mpr (by nlinarith)
  have flux : R * (1-g) / (1-f) ≤ R * g / f := by
    apply (div_le_div_iff₀ (sub_pos.mpr cf) pf).mpr
    linarith [mul_le_mul_of_nonneg_left fg feed.le]
  linarith [div_le_div_of_nonneg_right flux ref.le]

/-- Any strictly positive within-run difference excludes a heavy-to-light
rate ratio at or below one, for a closed parcel with positive feed. -/
theorem positive_contrast {K α R std measured : ℝ} (extent : 0 < K) (feed : 0 < R)
    (ref : 0 < std) (data : 0 < measured)
    (model :
      let f := Real.exp (-K)
      let g := Real.exp (-(α*K))
      measured = 1000 * (R * (1-g) / (1-f) / std - 1) -
        1000 * (R * g / f / std - 1)) : 1 < α := by
  by_contra! h
  have bad := paired_sign extent feed ref h
  dsimp at model bad
  linarith

/-- If a low endmember and either high endmember bracket the observed
ratio, both pathways can match it at every allowed pathway weight. -/
theorem mixing_ambiguity {q low high₁ high₂ p : ℝ}
    (l : low < q) (u : q < high₁) (v : q < high₂) :
    ∃ x y : ℝ, (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) ∧
      q = (1-p)*((1-x)*high₁+x*low) + p*((1-y)*high₂+y*low) := by
  have mix (h : ℝ) (hi : q < h) :
      ∃ x : ℝ, (0 < x ∧ x < 1) ∧ (1-x)*h+x*low = q := by
    have pos := sub_pos.mpr (l.trans hi)
    refine ⟨(h-q)/(h-low), ⟨div_pos (sub_pos.mpr hi) pos,
      (div_lt_one pos).mpr (by linarith)⟩, ?_⟩
    field_simp [pos.ne']
    ring
  obtain ⟨x,hx,xq⟩ := mix high₁ u
  obtain ⟨y,hy,yq⟩ := mix high₂ v
  exact ⟨x,y,hx,hy, by rw [xq,yq]; ring⟩

/-- A ratio claimed above an interval enclosure is impossible even if
the assignment of products to reactants is unknown. -/
theorem ratio_cap {reactant product lo hi cap : ℝ}
    (den : 0 < 1000 + lo) (pos : 0 ≤ cap)
    (lower : lo ≤ reactant) (upper : product ≤ hi)
    (gap : 1000 + hi < cap * (1000 + lo)) :
    (1000 + product)/(1000 + reactant) < cap := by
  apply (div_lt_iff₀ (by linarith : 0 < 1000 + reactant)).mpr
  linarith [mul_le_mul_of_nonneg_left lower pos]

end GeoLean.Geochemistry.IsotopeGeochemistry.FractionationConstraints
