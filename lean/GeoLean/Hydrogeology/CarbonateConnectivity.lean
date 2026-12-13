import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Logic.Relation

/-! # Connectivity of dolomite cells under porosity and anhydrite bounds -/

namespace GeoLean.Geochemistry.XiaoCarbonateDomains

/-- IPTC 11199, p. 7, Fig. 12. The criterion is specified *within dolomite*.
Porosity and anhydrite inputs are fractions on the same convention as the
paper. Face adjacency encodes the chosen model grid. -/
def sweetEdge {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite : Cell → ℚ) (i j : Cell) : Prop :=
  adj i j ∧ (dolomite i ∧ 0.15 < porosity i ∧ anhydrite i < 0.05) ∧
    (dolomite j ∧ 0.15 < porosity j ∧ anhydrite j < 0.05)

/-- A path present at the conservative endpoints of cellwise enclosures
survives every interval-admissible porosity and anhydrite field. Connectivity
requires actual face-adjacent paths, including their endpoint cells. -/
theorem dolomite_path_from_enclosures {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite porosityLower anhydriteUpper : Cell → ℚ)
    (pBound : ∀ c, porosityLower c ≤ porosity c)
    (aBound : ∀ c, anhydrite c ≤ anhydriteUpper c) {start finish : Cell}
    (path : Relation.TransGen (sweetEdge adj dolomite porosityLower anhydriteUpper)
      start finish) :
    Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  apply Relation.TransGen.mono _ path
  intro i j h
  rcases h with ⟨adjacent, ⟨di, pi, ai⟩, dj, pj, aj⟩
  exact ⟨adjacent, ⟨di, lt_of_lt_of_le pi (pBound i), lt_of_le_of_lt (aBound i) ai⟩,
    dj, lt_of_lt_of_le pj (pBound j), lt_of_le_of_lt (aBound j) aj⟩

/-- Similarly a failed path search even with optimistic bounds rules out the
connection. An unresolved path between the two bounds requires narrower
cellwise estimates or direct data. -/
theorem dolomite_disconnection_from_enclosures {Cell : Type*} (adj : Cell → Cell → Prop)
    (dolomite : Cell → Prop) (porosity anhydrite porosityUpper anhydriteLower : Cell → ℚ)
    (pBound : ∀ c, porosity c ≤ porosityUpper c)
    (aBound : ∀ c, anhydriteLower c ≤ anhydrite c) {start finish : Cell}
    (cut : ¬ Relation.TransGen (sweetEdge adj dolomite porosityUpper anhydriteLower)
      start finish) :
    ¬ Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  intro path
  exact cut (dolomite_path_from_enclosures adj dolomite porosityUpper anhydriteLower
    porosity anhydrite pBound aBound path)

#print axioms dolomite_path_from_enclosures
#print axioms dolomite_disconnection_from_enclosures

end GeoLean.Geochemistry.XiaoCarbonateDomains

namespace GeoLean.Hydrogeology.CarbonateConnectivity

open GeoLean.Geochemistry.XiaoCarbonateDomains

abbrev Grid := Fin 25 × Fin 25 × Fin 50

/-- Every face step changes the horizontal cell index by at most one.
A full slab at the strict 15% porosity cutoff separates the corners,
even if all other cells are highly porous dolomite. -/
theorem slab_disconnects (adj : Grid → Grid → Prop)
    (forward : ∀ i j, adj i j → j.1.val ≤ i.1.val + 1)
    (dolomite : Grid → Prop) (porosity anhydrite : Grid → ℚ)
    (barrier : ∀ i : Grid, i.1.val = 12 → porosity i ≤ 0.15)
    {start finish : Grid} (west : start.1.val < 12) (east : 12 < finish.1.val) :
    ¬ Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) start finish := by
  have stays (i j : Grid) (h : i.1.val < 12)
      (edge : sweetEdge adj dolomite porosity anhydrite i j) : j.1.val < 12 := by
    have near := forward i j edge.1
    have avoid : j.1.val ≠ 12 := fun he => (not_lt.mpr (barrier j he)) edge.2.2.2.1
    omega
  intro path
  have left : finish.1.val < 12 := by
    clear east
    induction path with
    | single edge => exact stays _ _ west edge
    | tail _ edge ih => exact stays _ _ ih edge
  omega

/-- Conversely, a single face-adjacent row satisfying both strict
thresholds witnesses connectivity across all 25 columns. -/
theorem open_row (adj : Grid → Grid → Prop)
    (dolomite : Grid → Prop) (porosity anhydrite : Grid → ℚ)
    (row : Fin 25 → Grid) (column : ∀ x, (row x).1 = x)
    (link : ∀ i j : Fin 25, j.val = i.val+1 → adj (row i) (row j))
    (good : ∀ i, dolomite (row i) ∧ 0.15 < porosity (row i) ∧ anhydrite (row i) < 0.05) :
    (row 0).1 = 0 ∧ (row 24).1 = 24 ∧
    Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) (row 0) (row 24) := by
  have path (n : ℕ) (hn : n+1 < 25) :
      Relation.TransGen (sweetEdge adj dolomite porosity anhydrite) (row 0) (row ⟨n+1,hn⟩) := by
    induction n with
    | zero => exact .single ⟨link _ _ rfl, good _, good _⟩
    | succ n ih =>
      exact .tail (ih (by omega)) ⟨link _ _ rfl, good _, good _⟩
  exact ⟨column _, column _, path 23 (by decide)⟩

end GeoLean.Hydrogeology.CarbonateConnectivity

namespace GeoLean.Hydrogeology.CarbonateConnectivity

open Relation GeoLean.Geochemistry.XiaoCarbonateDomains

abbrev Section := Fin 25 × Fin 50

/-- Face neighbours on the 200 m × 200 m × 2 m interpretation of Fig. 12C.
A corner contact is insufficient. -/
def near {n : ℕ} (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

def face (a b : Grid) : Prop :=
  (near a.1 b.1 ∧ a.2 = b.2) ∨
  (a.1 = b.1 ∧ near a.2.1 b.2.1 ∧ a.2.2 = b.2.2) ∨
  (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ near a.2.2 b.2.2)

/-- Binary realization of an arbitrary mask within dolomite, at zero anhydrite. -/
noncomputable def testPhi (good : Grid → Prop) (c : Grid) : ℚ := by
  classical
  exact if good c then 0.16 else 0.15

def passage (good : Grid → Prop) :=
  sweetEdge face (fun _ => True) (testPhi good) (fun _ => 0)

theorem strict_cell_pair (good : Grid → Prop) (a b : Grid) :
    passage good a b ↔ face a b ∧ good a ∧ good b := by
  classical
  by_cases ha : good a <;> by_cases hb : good b <;>
    norm_num [passage, sweetEdge, testPhi, ha, hb]

private theorem axis_path {n : ℕ} (p : Fin (n+1) → Grid) {good : Grid → Prop}
    (step : ∀ i j, near i j → passage good (p i) (p j)) (a b : Fin (n+1)) :
    ReflTransGen (passage good) (p a) (p b) := by
  have back (i : Fin (n+1)) : ReflTransGen (passage good) (p i) (p 0) := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact .head (step _ _ (.inr rfl)) ih
  have forth (i : Fin (n+1)) : ReflTransGen (passage good) (p 0) (p i) := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact .tail ih (step _ _ (.inl rfl))
  exact (back a).trans (forth b)

/-- A full plane can join arbitrary entrance and exit positions by face steps. -/
theorem section_path (good : Grid → Prop) (x : Fin 25)
    (full : ∀ yz, good (x, yz)) (a b : Section) :
    ReflTransGen (passage good) (x, a) (x, b) := by
  have alongY := axis_path (n := 24) (good := good) (fun y => (x, y, a.2))
    (fun _ _ h => (strict_cell_pair ..).mpr
      ⟨.inr (.inl ⟨rfl, h, rfl⟩), full _, full _⟩) a.1 b.1
  have alongZ := axis_path (n := 49) (good := good) (fun z => (x, b.1, z))
    (fun _ _ h => (strict_cell_pair ..).mpr
      ⟨.inr (.inr ⟨rfl, rfl, h⟩), full _, full _⟩) a.2 b.2
  exact alongY.trans alongZ

/-- Even exact high-permeability sections do not identify a crossing. Require
one marked cell per measured section, at least one hidden layer between
measurements and one hidden interior layer. No alignment of marks is needed.
Both completions agree on *all* measured cells and have the same terminals. -/
theorem section_ambiguity (measured : Fin 25 → Prop) (mask : Grid → Prop)
    (marks : ∀ x, measured x → ∃ yz, mask (x, yz))
    (gaps : ∀ i j : Fin 25, i.val + 1 = j.val → ¬ measured i ∨ ¬ measured j)
    (k : Fin 25) (interior : 0 < k.val ∧ k.val < 24) (hidden : ¬ measured k) :
    ∃ (on off : Grid → Prop) (s t : Section),
      (∀ c : Grid, measured c.1 → (on c ↔ mask c) ∧ (off c ↔ mask c)) ∧
      TransGen (passage on) (0, s) (24, t) ∧
      ¬ TransGen (passage off) (0, s) (24, t) := by
  classical
  let on : Grid → Prop := fun c => measured c.1 → mask c
  let off : Grid → Prop := fun c => c.1 ≠ k ∧ on c
  have nonempty (x : Fin 25) : ∃ yz, on (x, yz) := by
    by_cases hx : measured x
    · obtain ⟨y, hy⟩ := marks x hx
      exact ⟨y, fun _ => hy⟩
    · exact ⟨(0, 0), fun h => (hx h).elim⟩
  choose gate hgate using nonempty
  refine ⟨on, off, gate 0, gate 24, ?_, ?_, ?_⟩
  · intro c h
    have ne : c.1 ≠ k := by rintro eq; exact hidden (eq ▸ h)
    simp [off, on, h, ne]
  · have step (i j : Fin 25) (h : i.val + 1 = j.val) :
        TransGen (passage on) (i, gate i) (j, gate j) := by
      rcases gaps i j h with hi | hj
      · have full : ∀ yz, on (i, yz) := fun _ hh => (hi hh).elim
        exact TransGen.trans_right (section_path on i full (gate i) (gate j))
          (.single ((strict_cell_pair ..).mpr
            ⟨.inl ⟨.inl h, rfl⟩, full _, hgate _⟩))
      · have full : ∀ yz, on (j, yz) := fun _ hh => (hj hh).elim
        exact TransGen.trans_left (.single ((strict_cell_pair on (i, gate i) (j, gate i)).mpr
            ⟨.inl ⟨.inl h, rfl⟩, hgate _, full _⟩))
          (section_path on j full (gate i) (gate j))
    have path (n : ℕ) (hn : n+1 < 25) :
        TransGen (passage on) (0, gate 0) (⟨n+1, hn⟩, gate ⟨n+1, hn⟩) := by
      induction n with
      | zero => exact step 0 1 rfl
      | succ n ih => exact (ih (by omega)).trans (step _ _ rfl)
    exact path 23 (by decide)
  · have stays (a b : Grid) (ha : a.1.val < k.val) (edge : passage off a b) :
        b.1.val < k.val := by
      obtain ⟨adj, _, hb⟩ := (strict_cell_pair ..).mp edge
      have ne : b.1 ≠ k := hb.1
      rcases adj with ⟨hh | hh, _⟩ | ⟨hh, _⟩ | ⟨hh, _⟩ <;> omega
    have left {a b : Grid} (p : TransGen (passage off) a b) (ha : a.1.val < k.val) :
        b.1.val < k.val := by
      induction p with
      | single edge => exact stays _ _ ha edge
      | tail _ edge ih => exact stays _ _ ih edge
    intro path
    exact (not_lt_of_ge interior.2.le) (left path interior.1)

end GeoLean.Hydrogeology.CarbonateConnectivity

namespace GeoLean.Hydrogeology.CarbonateConnectivity

/-- For unit pressure drop, summing flux times drop once per oriented face
gives the work at the terminals. The weak balance is conservation tested
against an arbitrary field including both terminals. -/
theorem network_power {E V : Type*} (edges : Finset E) (a b : E → V)
    (g : E → ℚ) (p : V → ℚ) (s t : V) (flux : ℚ)
    (ps : p s = 1) (pt : p t = 0)
    (balance : ∀ v : V → ℚ, ∑ e ∈ edges, g e * (p (a e) - p (b e)) *
      (v (a e) - v (b e)) = flux * (v s - v t)) :
    ∑ e ∈ edges, g e * (p (a e) - p (b e))^2 = flux := by
  simpa [ps, pt, pow_two, mul_assoc] using balance p

/-- The same weak law bounds the unit-drop flux by the energy of *any*
trial potential with those terminal values. A binary trial potential
costs the sum of conductances across its cut. -/
theorem trial_cut_bound {E V : Type*} (edges : Finset E) (a b : E → V)
    (g : E → ℚ) (hg : ∀ e ∈ edges, 0 ≤ g e) (p u : V → ℚ) (s t : V) (flux : ℚ)
    (ps : p s = 1) (pt : p t = 0) (us : u s = 1) (ut : u t = 0)
    (balance : ∀ v : V → ℚ, ∑ e ∈ edges, g e * (p (a e) - p (b e)) *
      (v (a e) - v (b e)) = flux * (v s - v t)) :
    flux ≤ ∑ e ∈ edges, g e * (u (a e) - u (b e))^2 := by
  have hu := balance u
  rw [us, ut, sub_zero, mul_one] at hu
  have hp := network_power edges a b g p s t flux ps pt balance
  calc
    flux = 2 * flux - flux := by ring
    _ = _ := congrArg₂ (· - ·) (congrArg (2 * ·) hu.symm) hp.symm
    _ ≤ _ := by
      dsimp only
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro e he
      nlinarith only [mul_nonneg (hg e he)
        (sq_nonneg ((p (a e) - p (b e)) - (u (a e) - u (b e))))]

/-- A simple path contributes at least the reciprocal of its series resistance
to the unit-drop energy. The signed drops telescope even when the individual
edge orientations disagree with the pressure gradient. -/
theorem path_resistance_bound {E : Type*} (path : Finset E) (g drop : E → ℚ)
    (pos : ∀ e ∈ path, 0 < g e) (unit : ∑ e ∈ path, drop e = 1)
    (res : ℚ) (total : ∑ e ∈ path, 1 / g e = res) (hr : 0 < res) :
    1 / res ≤ ∑ e ∈ path, g e * (drop e)^2 := by
  calc
    1 / res = 2 / res * (∑ e ∈ path, drop e) -
        (1 / res)^2 * (∑ e ∈ path, 1 / g e) := by
      rw [unit, total]
      field_simp
      ring
    _ ≤ _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro e he
      have ge := pos e he
      have nonneg := div_nonneg (sq_nonneg (g e * drop e - 1 / res)) ge.le
      apply sub_nonneg.mp
      convert nonneg using 1
      field_simp
      ring

/-- A closed, unforced cell with positive pressure storage keeps its pressure. -/
theorem isolated_pressure (C p q : ℚ) (cap : 0 < C) (closed : C * (q - p) = 0) :
    q = p := sub_eq_zero.mp ((mul_eq_zero.mp closed).resolve_left cap.ne')

/-- Pressure is signed so the forcing is upward. Backward Euler applied
to a cell with fixed external head, conductance and storage preserves
the sign of the response while decreasing the increments. -/
theorem pressure_relaxation (C h p q r target : ℚ) (cap : 0 < C)
    (link : 0 < h) (initial : p < target)
    (one : C * (q - p) = h * (target - q))
    (two : C * (r - q) = h * (target - r)) :
    p < q ∧ q < r ∧ r - q < q - p := by
  have hs := add_pos cap link
  have up (x y : ℚ) (hx : x < target) (step : C * (y - x) = h * (target - y)) :
      x < y ∧ y < target := by
    constructor
    · apply (mul_lt_mul_iff_right₀ hs).mp
      nlinarith only [step, mul_lt_mul_of_pos_left hx link]
    · apply (mul_lt_mul_iff_right₀ hs).mp
      nlinarith only [step, mul_lt_mul_of_pos_left hx cap]
  obtain ⟨pq, qt⟩ := up p q initial one
  have qr := (up q r qt two).1
  refine ⟨pq, qr, (mul_lt_mul_iff_right₀ cap).mp ?_⟩
  rw [one, two]
  exact mul_lt_mul_of_pos_left (by linarith) link

/-- A positive lower bound for measured second difference after accounting
for ordinate errors rules out any exact concave triple inside the boxes. -/
theorem acceleration_excludes (p q r a b c err : ℚ)
    (pa : a - err ≤ p) (qb : q ≤ b + err) (rc : c - err ≤ r)
    (excess : 4 * err < a + c - 2 * b) (concave : r - q ≤ q - p) : False := by
  linarith

end GeoLean.Hydrogeology.CarbonateConnectivity

namespace GeoLean.Hydrogeology.CarbonateConnectivity

export GeoLean.Geochemistry.XiaoCarbonateDomains
  (sweetEdge)
alias dolomite_path_from_enclosures :=
  GeoLean.Geochemistry.XiaoCarbonateDomains.dolomite_path_from_enclosures
alias dolomite_disconnection_from_enclosures :=
  GeoLean.Geochemistry.XiaoCarbonateDomains.dolomite_disconnection_from_enclosures

end GeoLean.Hydrogeology.CarbonateConnectivity
