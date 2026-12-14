import GeoLean.Geophysics.WellTopPicks

/-! Paired subsequence alignment and logged net sand.
The cost bounds are in thousandths of an API unit, per full path.
Cumulative lengths use a millimetre grid and one fixed sand classification.
-/
namespace GeoLean.Geophysics.WellTopPicks.OrderedContacts

/-- With both seed queries fixed, objective ties between paths to the
same pair do not affect its stability. The feasible path type includes
the boundary and ordering constraints. Query lengths are 21 and 81. -/
theorem pair_stable {Path : Type*} (depth : Path → ℕ × ℕ)
    (upper lower upper' lower' : Path → ℝ) (p q : Path)
    (hu : ∀ i, |upper' i - upper i| ≤ 121)
    (hl : ∀ i, |lower' i - lower i| ≤ 401)
    (gap : ∀ i, depth i ≠ depth p →
      81*upper p + 21*lower p + 36444 < 81*upper i + 21*lower i)
    (opt : ∀ i, 81*upper' q + 21*lower' q ≤ 81*upper' i + 21*lower' i) :
    depth q = depth p := by
  apply sdtw_endpoint_stable depth (fun i => 81*upper i + 21*lower i)
      (fun i => 81*upper' i + 21*lower' i) (fun _ => 18222) p q _ _ opt
  · intro i
    obtain ⟨u₁,u₂⟩ := abs_le.mp (hu i)
    obtain ⟨b₁,b₂⟩ := abs_le.mp (hl i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro i hi
    linarith [gap i hi]

/-- Fig. 10 linear GR response and the inclusive Fig. 11 sand cutoff. -/
theorem sand_iff (gr matrix shale : ℝ) (positive : matrix < shale) :
    (gr - matrix) / (shale - matrix) ≤ 2/5 ↔
    gr ≤ matrix + (2/5)*(shale - matrix) := by
  rw [div_le_iff₀ (by linarith : 0 < shale - matrix)]
  constructor <;> intro h <;> linarith

/-- Each additional millimetre contributes between zero and one millimetre
of sand. This accommodates either classification or fractional occupancy. -/
theorem cumulative_bound (F : ℕ → ℝ) (h : ∀ i, 0 ≤ F (i+1) - F i ∧ F (i+1) - F i ≤ 1)
    (i j : ℕ) : |F j - F i| ≤ |(j : ℝ) - i| := by
  have step : ∀ a b : ℕ, a ≤ b → 0 ≤ F b - F a ∧ F b - F a ≤ (b : ℝ) - a := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      push_cast
      constructor <;> linarith [(h b).1, (h b).2, ih.1, ih.2]
  rcases le_total i j with hij | hji
  · rw [abs_of_nonneg (step i j hij).1]
    exact (step i j hij).2.trans (le_abs_self _)
  · rw [abs_sub_comm (F j), abs_sub_comm (j : ℝ), abs_of_nonneg (step j i hji).1]
    exact (step j i hji).2.trans (le_abs_self _)

/-- Moving both contacts with the log held fixed. This does not bound
errors in the rock classification or changes to the logs themselves. -/
theorem net_shift (F : ℕ → ℝ) (h : ∀ i, 0 ≤ F (i+1) - F i ∧ F (i+1) - F i ≤ 1)
    (u v a b : ℕ) :
    |(F v - F u) - (F b - F a)| ≤ |(u : ℝ) - a| + |(v : ℝ) - b| := by
  obtain ⟨ht₁,ht₂⟩ := abs_le.mp (cumulative_bound F h a u)
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp (cumulative_bound F h b v)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A second error source is missing coverage in either integral. -/
theorem incomplete_net (p t r q x y : ℝ)
    (model : p ≤ x ∧ x ≤ t) (expert : r ≤ y ∧ y ≤ q) :
    max 0 (max (r-t) (p-q)) ≤ |x-y| ∧ |x-y| ≤ max (t-r) (q-p) := by
  constructor
  · refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · linarith [neg_le_abs (x-y), expert.1, model.2]
    · linarith [le_abs_self (x-y), expert.2, model.1]
  · apply abs_le.mpr
    constructor
    · linarith [le_max_right (t-r) (q-p), expert.2, model.1]
    · linarith [le_max_left (t-r) (q-p), expert.1, model.2]


end GeoLean.Geophysics.WellTopPicks.OrderedContacts
