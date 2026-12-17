import GeoLean.Continuum.OrientedMeshConservation

/-! Soundness of an original-edge cut certificate for signed bounded
circulation. The cut is a finite set of nodes. An exterior vertex can be
placed outside the set, without needing a balance premise there. -/
namespace GeoLean.Numerics.BoundedCirculationCut

open GeoLean.Continuum.OrientedMeshConservation
open scoped BigOperators

variable {Cell Edge : Type} [Fintype Cell] [Fintype Edge] [DecidableEq Cell]

def inwardEdges (mesh : Mesh Cell Edge) (cut : Finset Cell) : Finset Edge :=
  Finset.univ.filter (fun e => mesh.tail e ∉ cut ∧ mesh.head e ∈ cut)

def outwardEdges (mesh : Mesh Cell Edge) (cut : Finset Cell) : Finset Edge :=
  Finset.univ.filter (fun e => mesh.tail e ∈ cut ∧ mesh.head e ∉ cut)

private theorem incoming_over_cut (mesh : Mesh Cell Edge) (cut : Finset Cell) (flux : Edge → ℚ) :
    (∑ c ∈ cut, incoming mesh flux c) =
      ∑ e : Edge, if mesh.head e ∈ cut then flux e else 0 := by
  simp only [incoming]
  rw [Finset.sum_comm]
  simp

private theorem outgoing_over_cut (mesh : Mesh Cell Edge) (cut : Finset Cell) (flux : Edge → ℚ) :
    (∑ c ∈ cut, outgoing mesh flux c) =
      ∑ e : Edge, if mesh.tail e ∈ cut then flux e else 0 := by
  simp only [outgoing]
  rw [Finset.sum_comm]
  simp

/-- Edges internal or external to the selected cut contribute zero to its
net incidence. Parallel edges keep their individual identities. -/
theorem cut_net_incidence (mesh : Mesh Cell Edge) (cut : Finset Cell) (flux : Edge → ℚ) :
    (∑ c ∈ cut, (incoming mesh flux c - outgoing mesh flux c)) =
      (∑ e ∈ inwardEdges mesh cut, flux e) - (∑ e ∈ outwardEdges mesh cut, flux e) := by
  rw [Finset.sum_sub_distrib, incoming_over_cut, outgoing_over_cut]
  simp only [inwardEdges, outwardEdges, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases tailInside : mesh.tail e ∈ cut <;> by_cases headInside : mesh.head e ∈ cut <;>
    simp [tailInside, headInside]

theorem conserved_cut_crossing_sums
    (mesh : Mesh Cell Edge) (cut : Finset Cell) (flux : Edge → ℚ)
    (conserved : ∀ c ∈ cut, incoming mesh flux c = outgoing mesh flux c) :
    (∑ e ∈ inwardEdges mesh cut, flux e) = ∑ e ∈ outwardEdges mesh cut, flux e := by
  have zero : (∑ c ∈ cut, (incoming mesh flux c - outgoing mesh flux c)) = 0 :=
    Finset.sum_eq_zero (fun c hc => sub_eq_zero.mpr (conserved c hc))
  exact sub_eq_zero.mp ((cut_net_incidence mesh cut flux).symm.trans zero)

/-- Disjoint inward and outward interval sums contradict every witness that
satisfies the original edge bounds and conserves flux on the cut. The edge
values and lower endpoints may be negative. -/
theorem disjoint_cut_no_circulation
    (mesh : Mesh Cell Edge) (cut : Finset Cell) (lower upper : Edge → ℚ)
    (disjoint :
      (∑ e ∈ inwardEdges mesh cut, upper e) < (∑ e ∈ outwardEdges mesh cut, lower e) ∨
      (∑ e ∈ outwardEdges mesh cut, upper e) < (∑ e ∈ inwardEdges mesh cut, lower e)) :
    ¬ ∃ flux : Edge → ℚ, (∀ e, lower e ≤ flux e ∧ flux e ≤ upper e) ∧
      (∀ c ∈ cut, incoming mesh flux c = outgoing mesh flux c) := by
  rintro ⟨flux, box, conserved⟩
  have equal := conserved_cut_crossing_sums mesh cut flux conserved
  rcases disjoint with bad | bad
  · have lo : (∑ e ∈ outwardEdges mesh cut, lower e) ≤ ∑ e ∈ outwardEdges mesh cut, flux e :=
      Finset.sum_le_sum (fun e _ => (box e).1)
    have hi : (∑ e ∈ inwardEdges mesh cut, flux e) ≤ ∑ e ∈ inwardEdges mesh cut, upper e :=
      Finset.sum_le_sum (fun e _ => (box e).2)
    exact (not_lt_of_ge (lo.trans (equal.symm.trans_le hi))) bad
  · have lo : (∑ e ∈ inwardEdges mesh cut, lower e) ≤ ∑ e ∈ inwardEdges mesh cut, flux e :=
      Finset.sum_le_sum (fun e _ => (box e).1)
    have hi : (∑ e ∈ outwardEdges mesh cut, flux e) ≤ ∑ e ∈ outwardEdges mesh cut, upper e :=
      Finset.sum_le_sum (fun e _ => (box e).2)
    exact (not_lt_of_ge (lo.trans (equal.trans_le hi))) bad

/-- The two signed gap formulas emitted by the original-cut checker. -/
theorem positive_original_cut_gap_no_circulation
    (mesh : Mesh Cell Edge) (cut : Finset Cell) (lower upper : Edge → ℚ)
    (gap :
      0 < (∑ e ∈ inwardEdges mesh cut, lower e) - (∑ e ∈ outwardEdges mesh cut, upper e) ∨
      0 < (∑ e ∈ outwardEdges mesh cut, lower e) - (∑ e ∈ inwardEdges mesh cut, upper e)) :
    ¬ ∃ flux : Edge → ℚ, (∀ e, lower e ≤ flux e ∧ flux e ≤ upper e) ∧
      (∀ c ∈ cut, incoming mesh flux c = outgoing mesh flux c) :=
  disjoint_cut_no_circulation mesh cut lower upper
    (gap.elim (fun h => Or.inr (sub_pos.mp h)) (fun h => Or.inl (sub_pos.mp h)))

end GeoLean.Numerics.BoundedCirculationCut
