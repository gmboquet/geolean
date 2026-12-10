import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Transforming and aggregating proper scores

Scores are negatively oriented. The expected scores are finite Bochner
integrals on the stated family, so integrability is part of propriety.
Transformations use pushforwards of the forecast and truth measures.
-/

namespace GeoLean.Statistics.ProperScoreComposition

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev Score (X : Type*) [MeasurableSpace X] := Measure X → X → ℝ

structure ProperOn (S : Score X) (family : Set (Measure X)) : Prop where
  integrable : ∀ P ∈ family, ∀ Q ∈ family, Integrable (S P) Q
  optimal : ∀ P ∈ family, ∀ Q ∈ family, (∫ x, S Q x ∂Q) ≤ ∫ x, S P x ∂Q

structure StrictlyProperOn (S : Score X) (family : Set (Measure X)) : Prop extends
    ProperOn S family where
  identifies : ∀ P ∈ family, ∀ Q ∈ family,
    (∫ x, S P x ∂Q) = (∫ x, S Q x ∂Q) → P = Q

def transformed (T : X → Y) (S : Score Y) : Score X :=
  fun P x => S (P.map T) (T x)

theorem expected_transformed (T : X → Y) (hT : Measurable T) (S : Score Y)
    (P Q : Measure X) (h : Integrable (S (P.map T)) (Q.map T)) :
    (∫ x, transformed T S P x ∂Q) = ∫ y, S (P.map T) y ∂Q.map T :=
  (integral_map hT.aemeasurable h.aestronglyMeasurable).symm

theorem proper_transformed (T : X → Y) (hT : Measurable T) (S : Score Y)
    (family : Set (Measure X)) (h : ProperOn S ((fun P => P.map T) '' family)) :
    ProperOn (transformed T S) family where
  integrable P hP Q hQ :=
    Integrable.comp_measurable (h.integrable _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩) hT
  optimal P hP Q hQ := by
    have hPmap : P.map T ∈ (fun P : Measure X => P.map T) '' family := ⟨P, hP, rfl⟩
    have hQmap : Q.map T ∈ (fun P : Measure X => P.map T) '' family := ⟨Q, hQ, rfl⟩
    rw [expected_transformed T hT S Q Q (h.integrable _ hQmap _ hQmap),
      expected_transformed T hT S P Q (h.integrable _ hPmap _ hQmap)]
    exact h.optimal _ hPmap _ hQmap

/-- Strictness is preserved when the pushforward identifies all measures in
the admitted forecast family. This also covers measurable embeddings. -/
theorem strictly_proper_transformed (T : X → Y) (hT : Measurable T) (S : Score Y)
    (family : Set (Measure X)) (h : StrictlyProperOn S ((fun P => P.map T) '' family))
    (identifies : Set.InjOn (fun P : Measure X => P.map T) family) :
    StrictlyProperOn (transformed T S) family := by
  refine ⟨proper_transformed T hT S family h.toProperOn, ?_⟩
  intro P hP Q hQ hEq
  have hPmap : P.map T ∈ (fun P : Measure X => P.map T) '' family := ⟨P, hP, rfl⟩
  have hQmap : Q.map T ∈ (fun P : Measure X => P.map T) '' family := ⟨Q, hQ, rfl⟩
  rw [expected_transformed T hT S P Q (h.integrable _ hPmap _ hQmap),
    expected_transformed T hT S Q Q (h.integrable _ hQmap _ hQmap)] at hEq
  exact identifies hP hQ (h.identifies _ hPmap _ hQmap hEq)

variable {J : Type*} [Fintype J]

def aggregate (S : J → Score X) (weight : J → ℝ) : Score X :=
  fun P x => ∑ j, weight j * S j P x

theorem expected_aggregate (S : J → Score X) (weight : J → ℝ) (P Q : Measure X)
    (h : ∀ j, Integrable (S j P) Q) :
    (∫ x, aggregate S weight P x ∂Q) = ∑ j, weight j * ∫ x, S j P x ∂Q := by
  unfold aggregate
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · exact fun j _ => (h j).const_mul (weight j)

theorem proper_aggregate (S : J → Score X) (weight : J → ℝ)
    (family : Set (Measure X)) (hS : ∀ j, ProperOn (S j) family)
    (hw : ∀ j, 0 ≤ weight j) :
    ProperOn (aggregate S weight) family where
  integrable P hP Q hQ :=
    integrable_finset_sum _ fun j _ => ((hS j).integrable P hP Q hQ).const_mul (weight j)
  optimal P hP Q hQ := by
    rw [expected_aggregate S weight Q Q (fun j => (hS j).integrable Q hQ Q hQ),
      expected_aggregate S weight P Q (fun j => (hS j).integrable P hP Q hQ)]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      ((hS j).optimal P hP Q hQ) (hw j)

/-- Equality for the aggregate holds exactly when every positively weighted
component ties. Zero-weight terms impose no conditions on the forecast. -/
theorem aggregate_tie_iff (S : J → Score X) (weight : J → ℝ)
    (family : Set (Measure X)) (hS : ∀ j, ProperOn (S j) family)
    (hw : ∀ j, 0 ≤ weight j) (P Q : Measure X) (hP : P ∈ family) (hQ : Q ∈ family) :
    (∫ x, aggregate S weight P x ∂Q) = (∫ x, aggregate S weight Q x ∂Q) ↔
      ∀ j, 0 < weight j → (∫ x, S j P x ∂Q) = (∫ x, S j Q x ∂Q) := by
  rw [expected_aggregate S weight P Q (fun j => (hS j).integrable P hP Q hQ),
    expected_aggregate S weight Q Q (fun j => (hS j).integrable Q hQ Q hQ),
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (sub_nonneg.2 ((hS j).optimal P hP Q hQ)))]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, sub_eq_zero]
  constructor
  · intro h j hj
    exact (h j).resolve_left hj.ne'
  · intro h j
    rcases (hw j).eq_or_lt with hj | hj
    · exact Or.inl hj.symm
    · exact Or.inr (h j hj)

theorem strictly_proper_aggregate (S : J → Score X) (weight : J → ℝ)
    (family : Set (Measure X)) (hS : ∀ j, ProperOn (S j) family)
    (hw : ∀ j, 0 ≤ weight j) (j : J) (hj : 0 < weight j) (hs : StrictlyProperOn (S j) family) :
    StrictlyProperOn (aggregate S weight) family := by
  refine ⟨proper_aggregate S weight family hS hw, ?_⟩
  intro P hP Q hQ hEq
  exact hs.identifies P hP Q hQ ((aggregate_tie_iff S weight family hS hw P Q hP hQ).1 hEq j hj)

end

end GeoLean.Statistics.ProperScoreComposition
