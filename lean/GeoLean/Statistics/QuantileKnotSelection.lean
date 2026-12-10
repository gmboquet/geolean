import GeoLean.Statistics.PiecewiseLinearCDF
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Quantile orders and selection of distinct interpolation knots

The predecessor rule is partial when the available probability grid
starts above a request. Equal returned values are grouped by retaining
their lowest requested probability.
-/

namespace GeoLean.Statistics.QuantileKnotSelection

open MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable section

def predecessor (available : Finset ℝ) (request : ℝ) : Option ℝ := by
  classical
  let candidates := available.filter (· ≤ request)
  exact if h : candidates.Nonempty then some (candidates.max' h) else none

theorem predecessor_eq_some_iff (available : Finset ℝ) (request level : ℝ) :
    predecessor available request = some level ↔
      level ∈ available ∧ level ≤ request ∧ ∀ x ∈ available, x ≤ request → x ≤ level := by
  classical
  unfold predecessor
  dsimp only
  split_ifs with h
  · constructor
    · intro he
      obtain rfl := Option.some.inj he
      have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
      exact ⟨hm.1, hm.2, fun x hx hxr => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hx, hxr⟩)⟩
    · rintro ⟨hs, hr, hh⟩
      congr 1
      exact le_antisymm (Finset.max'_le _ _ _ fun x hx => hh x (Finset.mem_filter.mp hx).1
        (Finset.mem_filter.mp hx).2) (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hs, hr⟩))
  · constructor
    · simp
    · rintro ⟨hs, hr, _⟩
      exact (h ⟨level, Finset.mem_filter.mpr ⟨hs, hr⟩⟩).elim

theorem predecessor_eq_none_iff (available : Finset ℝ) (request : ℝ) :
    predecessor available request = none ↔ ∀ x ∈ available, request < x := by
  classical
  unfold predecessor
  dsimp only
  split_ifs with h
  · obtain ⟨q, hq⟩ := h
    simp only [false_iff]
    intro hall
    exact (not_lt_of_ge (Finset.mem_filter.mp hq).2) (hall q (Finset.mem_filter.mp hq).1)
  · refine ⟨fun _ x hx => ?_, fun _ => rfl⟩
    exact lt_of_not_ge fun hl => h ⟨x, Finset.mem_filter.mpr ⟨hx, hl⟩⟩

theorem predecessor_mono (available : Finset ℝ) {p q a b : ℝ} (hpq : p ≤ q)
    (ha : predecessor available p = some a) (hb : predecessor available q = some b) : a ≤ b := by
  obtain ⟨ha', hpa, _⟩ := (predecessor_eq_some_iff _ _ _).1 ha
  exact (predecessor_eq_some_iff _ _ _).1 hb |>.2.2 a ha' (hpa.trans hpq)

private def matchingRequests (requests : Finset ℝ) (returned : ℝ → ℝ) (value : ℝ) : Finset ℝ :=
  requests.filter (fun p => returned p = value)

private theorem matching_nonempty (requests : Finset ℝ) (returned : ℝ → ℝ)
    (value : ↥(requests.image returned)) : (matchingRequests requests returned value).Nonempty := by
  obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp value.property
  exact ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩⟩

def lowestRequest (requests : Finset ℝ) (returned : ℝ → ℝ)
    (value : ↥(requests.image returned)) : ℝ :=
  (matchingRequests requests returned value).min' (matching_nonempty requests returned value)

theorem lowest_request_spec (requests : Finset ℝ) (returned : ℝ → ℝ)
    (value : ↥(requests.image returned)) :
    lowestRequest requests returned value ∈ requests ∧
      returned (lowestRequest requests returned value) = (value : ℝ) ∧
      ∀ p ∈ requests, returned p = (value : ℝ) → lowestRequest requests returned value ≤ p := by
  have hm := Finset.mem_filter.mp (Finset.min'_mem (matchingRequests requests returned value)
    (matching_nonempty requests returned value))
  exact ⟨hm.1, hm.2, fun p hp heq => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hp, heq⟩)⟩

theorem lowest_request_strict (requests : Finset ℝ) (returned : ℝ → ℝ)
    (hmono : MonotoneOn returned (requests : Set ℝ))
    {a b : ↥(requests.image returned)} (hab : a < b) :
    lowestRequest requests returned a < lowestRequest requests returned b := by
  obtain ⟨ha, ha', _⟩ := lowest_request_spec requests returned a
  obtain ⟨hb, hb', _⟩ := lowest_request_spec requests returned b
  by_contra! h
  exact not_le_of_gt hab (by simpa only [hb', ha'] using hmono hb ha h)

def recoveredKnots (requests : Finset ℝ) (returned : ℝ → ℝ) : List PiecewiseLinearCDF.Knot :=
  ((requests.image returned).attach.sort (fun x y : ↥(requests.image returned) => x ≤ y)).map fun z =>
    (z.val, lowestRequest requests returned z)

theorem recovered_knots_valid (requests : Finset ℝ) (returned : ℝ → ℝ)
    (hne : requests.Nonempty) (hlevels : ∀ p ∈ requests, 0 ≤ p ∧ p ≤ 1)
    (hmono : MonotoneOn returned (requests : Set ℝ)) :
    ∃ a rest, recoveredKnots requests returned = a :: rest ∧ PiecewiseLinearCDF.Valid a rest := by
  have hne' : recoveredKnots requests returned ≠ [] := by
    obtain ⟨p, hp⟩ := hne
    let q : ↥(requests.image returned) := ⟨returned p, Finset.mem_image_of_mem returned hp⟩
    have hq : q ∈ (requests.image returned).attach.sort (· ≤ ·) := (Finset.mem_sort _).2 (by simp)
    have hz : (q.val, lowestRequest requests returned q) ∈ recoveredKnots requests returned :=
      List.mem_map.mpr ⟨q, hq, rfl⟩
    intro hempty
    rw [hempty] at hz
    exact List.not_mem_nil hz
  obtain ⟨a, rest, hal⟩ := List.ne_nil_iff_exists_cons.mp hne'
  refine ⟨a, rest, hal, ⟨?_, ?_⟩⟩
  · rw [← hal, recoveredKnots, List.pairwise_map]
    exact (Finset.sort_sorted_lt ((requests.image returned).attach)).imp
      (fun hab => ⟨hab, (lowest_request_strict requests returned hmono hab).le⟩)
  · intro z hz
    rw [← hal, recoveredKnots] at hz
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
    exact hlevels _ (lowest_request_spec requests returned q).1

theorem no_predecessor_uniform_probability (n : ℕ) (request : ℝ) (h₀ : 0 ≤ request) :
    (Measure.pi (fun _ : Fin n => volume.restrict (Icc (0 : ℝ) 1)))
      {orders : Fin n → ℝ | ∀ i, request < orders i} =
        (ENNReal.ofReal (1 - request)) ^ n := by
  have he : {orders : Fin n → ℝ | ∀ i, request < orders i} = Set.pi univ (fun _ => Ioi request) := by
    ext x
    simp
  rw [he, Measure.pi_pi]
  have hset : Ioi request ∩ Icc 0 1 = Ioc request 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h₀.trans h.1.le, h.2⟩⟩
  simp [Measure.restrict_apply measurableSet_Ioi, hset, Real.volume_Ioc]

end

end GeoLean.Statistics.QuantileKnotSelection
