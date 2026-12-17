import Mathlib

/-!
# Oriented transverse impulse balances

All storage and impulse terms have one common fixed surveyed orientation
and compatible time or spatial support. Positive aperture impulse leaves
the control volume. Reflection, subcell physics, and the accuracy of the
supplied input bands are premises of an application.
-/

namespace GeoLean.Numerics.OrientedTransverseBalance

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fixed transverse covector applied to a Cartesian vector. -/
def project (nx ny east north : K) : K :=
  nx * east + ny * north

theorem project_add (nx ny east₀ north₀ east₁ north₁ : K) :
    project nx ny (east₀ + east₁) (north₀ + north₁) =
      project nx ny east₀ north₀ + project nx ny east₁ north₁ := by
  unfold project
  ring

/-- The oriented transport is positive in the surveyed longitudinal
direction at both cut faces. Bank impulse is positive out of the reach. -/
def Balance (opening closing upstream downstream wall source bank : K) : Prop :=
  closing - opening + downstream - upstream = wall + source - bank

/-- Cartesian balances project onto the same fixed surveyed normal. -/
theorem project_balance (nx ny : K) {oe ce ue de we se be openingN cn un dn wn sn bn : K}
    (east : Balance oe ce ue de we se be) (north : Balance openingN cn un dn wn sn bn) :
    Balance (project nx ny oe openingN) (project nx ny ce cn)
      (project nx ny ue un) (project nx ny de dn) (project nx ny we wn)
      (project nx ny se sn) (project nx ny be bn) := by
  unfold Balance at east north ⊢
  unfold project
  linear_combination nx * east + ny * north

/-- Reversing the transverse normal reverses every scalar impulse. The
upstream and downstream faces keep their longitudinal order. -/
theorem reverse_normal {opening closing upstream downstream wall source bank : K}
    (balance : Balance opening closing upstream downstream wall source bank) :
    Balance (-opening) (-closing) (-upstream) (-downstream) (-wall) (-source) (-bank) := by
  unfold Balance at balance ⊢
  linarith

/-- The leftward normal annihilates a purely axial vector. -/
theorem axial_projection_zero (tx ty axial : K) :
    project (-ty) tx (axial * tx) (axial * ty) = 0 := by
  unfold project
  ring

/-- A surveyed unit tangent gives the corresponding unit wall normal. -/
theorem wall_normal_projection (tx ty wall : K) (unitLength : tx ^ 2 + ty ^ 2 = 1) :
    project (-ty) tx (wall * (-ty)) (wall * tx) = wall := by
  calc
    _ = wall * (tx ^ 2 + ty ^ 2) := by unfold project; ring
    _ = wall := by rw [unitLength, mul_one]

/-- A locally dry state represented by depth times its finite velocity has
zero transverse momentum and zero transverse advective flux. -/
theorem dry_advective_terms (nx ny depth eastVelocity northVelocity normalVelocity : K)
    (dry : depth = 0) :
    project nx ny (depth * eastVelocity) (depth * northVelocity) = 0 ∧
      normalVelocity * project nx ny (depth * eastVelocity) (depth * northVelocity) = 0 := by
  simp [dry, project]

/-- Adjacent time slabs cancel their common storage state. -/
theorem join_time {p₀ p₁ p₂ u₀ u₁ d₀ d₁ w₀ w₁ s₀ s₁ b₀ b₁ : K}
    (left : Balance p₀ p₁ u₀ d₀ w₀ s₀ b₀)
    (right : Balance p₁ p₂ u₁ d₁ w₁ s₁ b₁) :
    Balance p₀ p₂ (u₀ + u₁) (d₀ + d₁) (w₀ + w₁) (s₀ + s₁) (b₀ + b₁) := by
  unfold Balance at left right ⊢
  linarith

/-- Adjoining fixed volumes cancel their common oriented through-flow. -/
theorem join_space {o₀ o₁ c₀ c₁ upstream shared downstream w₀ w₁ s₀ s₁ b₀ b₁ : K}
    (left : Balance o₀ c₀ upstream shared w₀ s₀ b₀)
    (right : Balance o₁ c₁ shared downstream w₁ s₁ b₁) :
    Balance (o₀ + o₁) (c₀ + c₁) upstream downstream (w₀ + w₁) (s₀ + s₁) (b₀ + b₁) := by
  unfold Balance at left right ⊢
  linarith

open scoped BigOperators

/-- Sum the balances on adjoining time slabs of a single fixed volume. -/
theorem sum_time (storage upstream downstream wall source bank : ℕ → K) (steps : ℕ)
    (slabs : ∀ i < steps, Balance (storage i) (storage (i + 1))
      (upstream i) (downstream i) (wall i) (source i) (bank i)) :
    Balance (storage 0) (storage steps)
      (∑ i ∈ Finset.range steps, upstream i) (∑ i ∈ Finset.range steps, downstream i)
      (∑ i ∈ Finset.range steps, wall i) (∑ i ∈ Finset.range steps, source i)
      (∑ i ∈ Finset.range steps, bank i) := by
  induction steps with
  | zero => simp [Balance]
  | succ n ih =>
      have earlier := ih (fun i hi => slabs i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have last := slabs n (Nat.lt_succ_self n)
      simpa only [Finset.sum_range_succ] using join_time earlier last

/-- Sum the balances on adjoining volumes with the same fixed normal. -/
theorem sum_space (opening closing throughFlow wall source bank : ℕ → K) (cells : ℕ)
    (volumes : ∀ i < cells, Balance (opening i) (closing i)
      (throughFlow i) (throughFlow (i + 1)) (wall i) (source i) (bank i)) :
    Balance (∑ i ∈ Finset.range cells, opening i) (∑ i ∈ Finset.range cells, closing i)
      (throughFlow 0) (throughFlow cells) (∑ i ∈ Finset.range cells, wall i)
      (∑ i ∈ Finset.range cells, source i) (∑ i ∈ Finset.range cells, bank i) := by
  induction cells with
  | zero => simp [Balance]
  | succ n ih =>
      have earlier := ih (fun i hi => volumes i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have last := volumes n (Nat.lt_succ_self n)
      simpa only [Finset.sum_range_succ] using join_space earlier last

/-- The bank projection is the physical wall impulse plus this signed shift. -/
def shift (opening closing upstream downstream source : K) : K :=
  source + upstream - downstream + opening - closing

theorem balance_iff_translate_wall {opening closing upstream downstream wall source bank : K} :
    Balance opening closing upstream downstream wall source bank ↔
      bank = wall + shift opening closing upstream downstream source := by
  unfold Balance shift
  constructor <;> intro equality <;> linarith

/-- An interval bound for the signed shift, valid even for dependent inputs. -/
theorem shift_enclosed
    {opening closing upstream downstream source ol oh cl ch ul uh dl dh sl sh : K}
    (hOpening : ol ≤ opening ∧ opening ≤ oh)
    (hClosing : cl ≤ closing ∧ closing ≤ ch)
    (hUpstream : ul ≤ upstream ∧ upstream ≤ uh)
    (hDownstream : dl ≤ downstream ∧ downstream ≤ dh)
    (hSource : sl ≤ source ∧ source ≤ sh) :
    shift ol ch ul dh sl ≤ shift opening closing upstream downstream source ∧
      shift opening closing upstream downstream source ≤ shift oh cl uh dl sh := by
  unfold shift
  constructor <;> linarith [hOpening.1, hOpening.2, hClosing.1, hClosing.2,
    hUpstream.1, hUpstream.2, hDownstream.1, hDownstream.2, hSource.1, hSource.2]

/-- The exact bank projection of independent wall and shift bands,
intersected with an independently declared bank band. -/
theorem bank_projection_iff {bank wallLo wallHi shiftLo shiftHi bankLo bankHi : K}
    (wallOrdered : wallLo ≤ wallHi) (shiftOrdered : shiftLo ≤ shiftHi) :
    (∃ wall correction : K, wallLo ≤ wall ∧ wall ≤ wallHi ∧
      shiftLo ≤ correction ∧ correction ≤ shiftHi ∧ bankLo ≤ bank ∧ bank ≤ bankHi ∧
      bank = wall + correction) ↔
      max bankLo (wallLo + shiftLo) ≤ bank ∧ bank ≤ min bankHi (wallHi + shiftHi) := by
  constructor
  · rintro ⟨wall, correction, w₀, w₁, c₀, c₁, b₀, b₁, equal⟩
    exact ⟨max_le b₀ (by linarith), le_min b₁ (by linarith)⟩
  · rintro ⟨lo, hi⟩
    let wall := max wallLo (bank - shiftHi)
    have w₀ : wallLo ≤ wall := le_max_left _ _
    have w₁ : wall ≤ wallHi := max_le wallOrdered (by linarith [le_trans hi (min_le_right _ _)])
    have correctionLo : shiftLo ≤ bank - wall := by
      have sumLo := le_trans (le_max_right bankLo (wallLo + shiftLo)) lo
      have wallLe : wall ≤ bank - shiftLo := max_le (by linarith) (by linarith)
      linarith
    have correctionHi : bank - wall ≤ shiftHi := by
      have bound : bank - shiftHi ≤ wall := le_max_right _ _
      linarith
    exact ⟨wall, bank - wall, w₀, w₁, correctionLo, correctionHi,
      le_trans (le_max_left _ _) lo, le_trans hi (min_le_left _ _), by ring⟩

/-- The physical wall is a distinct projection of the same feasible
relation, obtained by reversing the shift band. -/
theorem wall_projection_iff {wall bankLo bankHi shiftLo shiftHi wallLo wallHi : K}
    (bankOrdered : bankLo ≤ bankHi) (shiftOrdered : shiftLo ≤ shiftHi) :
    (∃ bank correction : K, bankLo ≤ bank ∧ bank ≤ bankHi ∧
      shiftLo ≤ correction ∧ correction ≤ shiftHi ∧ wallLo ≤ wall ∧ wall ≤ wallHi ∧
      bank = wall + correction) ↔
      max wallLo (bankLo - shiftHi) ≤ wall ∧ wall ≤ min wallHi (bankHi - shiftLo) := by
  have reversed := bank_projection_iff (bank := wall) (wallLo := bankLo) (wallHi := bankHi)
    (shiftLo := -shiftHi) (shiftHi := -shiftLo) (bankLo := wallLo) (bankHi := wallHi)
    bankOrdered (neg_le_neg shiftOrdered)
  simp only [← sub_eq_add_neg] at reversed
  constructor
  · rintro ⟨bank, correction, b₀, b₁, c₀, c₁, w₀, w₁, equal⟩
    exact reversed.mp ⟨bank, -correction, b₀, b₁, neg_le_neg c₁, neg_le_neg c₀, w₀, w₁, by linarith⟩
  · intro bounded
    obtain ⟨bank, reverseCorrection, b₀, b₁, c₀, c₁, w₀, w₁, equal⟩ := reversed.mpr bounded
    exact ⟨bank, -reverseCorrection, b₀, b₁, by linarith, by linarith, w₀, w₁, by linarith⟩

end GeoLean.Numerics.OrientedTransverseBalance
