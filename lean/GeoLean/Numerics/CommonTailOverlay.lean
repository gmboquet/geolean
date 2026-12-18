import GeoLean.Numerics.SignedGeometricTail
import Mathlib.Tactic

/-!
# Common edge overlay for exact signed tail comparisons

Two partitions can interpolate on different physical meshes. Insert every
edge of both meshes on the common physical support, including endpoints.
Each open overlay interval lies in one native interval of each mesh.
Continuous affine restrictions of both reconstructions therefore give
exact extrema of their signed difference at the overlay edges.

An analogous argument checks a signed weak-balance identity at all cuts
once each term is affine on its native mesh and the identities hold at the
union of the edges. The results concern exact reconstructions. They require
separate evidence for a common space, acquisition time, or physical limit.
-/

namespace GeoLean.Numerics.CommonTailOverlay

open Set
open scoped BigOperators
open ConservativeTailDifference (affine_edge_bounds)
open SignedGeometricTail (signed_threshold_enclosure signed_threshold_enclosure_at_domain_end)

/-- A declared pair of consecutive edges. The enclosing physical interval
is closed so that the exact reconstruction includes its checked endpoints. -/
def Consecutive (edges : Finset ℝ) (left right : ℝ) : Prop :=
  left ∈ edges ∧ right ∈ edges ∧ left < right ∧
    ∀ point ∈ edges, left < point → point < right → False

/-- Affine reconstruction on a physical interval, described using its
left endpoint and an interval-local slope. A dry gap has slope zero. -/
def AffineOnInterval (value : ℝ → ℝ) (left right : ℝ) : Prop :=
  ∃ slope : ℝ, ∀ x ∈ Icc left right, value x = value left + slope * (x - left)

/-- The checked native reconstructions are affine on each native cell. -/
def AffineOnMesh (edges : Finset ℝ) (value : ℝ → ℝ) : Prop :=
  ∀ ⦃left right⦄, Consecutive edges left right → AffineOnInterval value left right

/-- A cut absent from the edge roster is strictly between its two nearest
edges, found as the largest left edge and the smallest right edge. -/
theorem consecutive_edges_of_nonedge {edges : Finset ℝ} {west east cut : ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (inside : cut ∈ Icc west east) (notEdge : cut ∉ edges) :
    ∃ left right, Consecutive edges left right ∧ cut ∈ Ioo left right := by
  classical
  let before := edges.filter (fun point => point ≤ cut)
  let after := edges.filter (fun point => cut ≤ point)
  have beforeNonempty : before.Nonempty := ⟨west, Finset.mem_filter.mpr ⟨westEdge, inside.1⟩⟩
  have afterNonempty : after.Nonempty := ⟨east, Finset.mem_filter.mpr ⟨eastEdge, inside.2⟩⟩
  let left := before.max' beforeNonempty
  let right := after.min' afterNonempty
  have leftIn : left ∈ before := Finset.max'_mem before beforeNonempty
  have rightIn : right ∈ after := Finset.min'_mem after afterNonempty
  have l := Finset.mem_filter.mp leftIn
  have r := Finset.mem_filter.mp rightIn
  have leftBefore : left < cut :=
    lt_of_le_of_ne l.2 (fun same => notEdge (same ▸ l.1))
  have beforeRight : cut < right :=
    lt_of_le_of_ne r.2 (fun same => notEdge (same.symm ▸ r.1))
  refine ⟨left, right, ⟨l.1, r.1, leftBefore.trans beforeRight, ?_⟩, ⟨leftBefore, beforeRight⟩⟩
  intro point member afterLeft beforeRight'
  rcases le_total point cut with early | late
  · exact (not_le_of_gt afterLeft) (Finset.le_max' before point (Finset.mem_filter.mpr ⟨member, early⟩))
  · exact (not_le_of_gt beforeRight') (Finset.min'_le after point (Finset.mem_filter.mpr ⟨member, late⟩))

/-- Restrict an affine native cell to an overlay subinterval. The same
slope holds even when the new endpoints lie in the native cell interior. -/
theorem affineOnInterval_restrict {value : ℝ → ℝ} {nativeLeft nativeRight left right : ℝ}
    (law : AffineOnInterval value nativeLeft nativeRight)
    (leftInside : nativeLeft ≤ left) (ordered : left ≤ right) (rightInside : right ≤ nativeRight) :
    AffineOnInterval value left right := by
  obtain ⟨slope, original⟩ := law
  refine ⟨slope, fun x hx => ?_⟩
  rw [original x ⟨leftInside.trans hx.1, hx.2.trans rightInside⟩,
    original left ⟨leftInside, ordered.trans rightInside⟩]
  ring

/-- Whenever all native edges have been included in the overlay, a
consecutive overlay interval is contained in a native interval. The
midpoint identifies that cell, and adjacency keeps both endpoints in it. -/
theorem native_interval_contains_overlay_interval {native overlay : Finset ℝ}
    {west east left right : ℝ} (included : native ⊆ overlay)
    (westEdge : west ∈ native) (eastEdge : east ∈ native)
    (overlayInside : ∀ x ∈ overlay, x ∈ Icc west east)
    (overlayCell : Consecutive overlay left right) :
    ∃ nativeLeft nativeRight, Consecutive native nativeLeft nativeRight ∧
      nativeLeft ≤ left ∧ right ≤ nativeRight := by
  rcases overlayCell with ⟨leftEdge, rightEdge, ordered, noEdge⟩
  let middle := (left + right) / 2
  have leftBefore : left < middle := by dsimp only [middle]; linarith
  have beforeRight : middle < right := by dsimp only [middle]; linarith
  have inside : middle ∈ Icc west east :=
    ⟨(overlayInside left leftEdge).1.trans leftBefore.le,
      beforeRight.le.trans (overlayInside right rightEdge).2⟩
  have notNative : middle ∉ native :=
    fun member => noEdge middle (included member) leftBefore beforeRight
  obtain ⟨nativeLeft, nativeRight, nativeCell, bracket⟩ :=
    consecutive_edges_of_nonedge westEdge eastEdge inside notNative
  refine ⟨nativeLeft, nativeRight, nativeCell, ?_, ?_⟩
  · exact le_of_not_gt
      (fun early => noEdge nativeLeft (included nativeCell.1) early (bracket.1.trans beforeRight))
  · exact le_of_not_gt
      (fun late => noEdge nativeRight (included nativeCell.2.1) (leftBefore.trans bracket.2) late)

theorem affineOnMesh_refine {native overlay : Finset ℝ} {value : ℝ → ℝ} {west east : ℝ}
    (included : native ⊆ overlay) (westEdge : west ∈ native) (eastEdge : east ∈ native)
    (overlayInside : ∀ x ∈ overlay, x ∈ Icc west east)
    (nativeLaw : AffineOnMesh native value) : AffineOnMesh overlay value := by
  intro left right cell
  obtain ⟨nativeLeft, nativeRight, nativeCell, leftInside, rightInside⟩ :=
    native_interval_contains_overlay_interval included westEdge eastEdge overlayInside cell
  exact affineOnInterval_restrict (nativeLaw nativeCell) leftInside cell.2.2.1.le rightInside

theorem affineOnMesh_sub {edges : Finset ℝ} {a b : ℝ → ℝ}
    (aLaw : AffineOnMesh edges a) (bLaw : AffineOnMesh edges b) :
    AffineOnMesh edges (fun x => a x - b x) := by
  intro left right cell
  obtain ⟨sa, lawA⟩ := aLaw cell
  obtain ⟨sb, lawB⟩ := bLaw cell
  refine ⟨sa - sb, fun x hx => ?_⟩
  change a x - b x = a left - b left + (sa - sb) * (x - left)
  rw [lawA x hx, lawB x hx]
  ring

theorem affineOnMesh_sum {Term : Type*} {edges : Finset ℝ} (terms : Finset Term)
    (value : Term → ℝ → ℝ)
    (affine : ∀ term ∈ terms, AffineOnMesh edges (value term)) :
    AffineOnMesh edges (fun x => ∑ term ∈ terms, value term x) := by
  classical
  intro left right cell
  have localLaws : ∀ term : terms,
      ∃ slope : ℝ, ∀ x ∈ Icc left right,
        value term x = value term left + slope * (x - left) :=
    fun term => affine term term.property cell
  choose slope laws using localLaws
  refine ⟨∑ term ∈ terms.attach, slope term, fun x hx => ?_⟩
  have pointwise : ∀ term ∈ terms.attach,
      value term x = value term left + slope term * (x - left) :=
    fun term _ => laws term x hx
  change (∑ term ∈ terms, value term x) =
    (∑ term ∈ terms, value term left) + (∑ term ∈ terms.attach, slope term) * (x - left)
  rw [← Finset.sum_attach terms (fun term => value term x), Finset.sum_congr rfl pointwise,
    Finset.sum_add_distrib, Finset.sum_attach terms (fun term => value term left), Finset.sum_mul]

/-- A piecewise constant line density gives the exact native tail law in
its cell, with slope minus the cell density. The same affine representation
describes any signed cumulative balance operand. -/
theorem affineOnInterval_of_suffix_balance {tail : ℝ → ℝ} {left right density : ℝ}
    (ordered : left ≤ right)
    (cellLaw : ∀ x ∈ Icc left right, tail x = tail right + (right - x) * density) :
    AffineOnInterval tail left right := by
  refine ⟨-density, fun x hx => ?_⟩
  rw [cellLaw x hx, cellLaw left ⟨le_rfl, ordered⟩]
  ring

/-- Signed differences on independently admitted meshes become affine on
the actual union without projecting either field into the other's cells. -/
theorem affine_difference_on_overlay {coarseEdges fineEdges : Finset ℝ}
    {west east : ℝ} {coarse fine : ℝ → ℝ}
    (coarseWest : west ∈ coarseEdges) (coarseEast : east ∈ coarseEdges)
    (fineWest : west ∈ fineEdges) (fineEast : east ∈ fineEdges)
    (inside : ∀ x ∈ coarseEdges ∪ fineEdges, x ∈ Icc west east)
    (coarseLaw : AffineOnMesh coarseEdges coarse) (fineLaw : AffineOnMesh fineEdges fine) :
    AffineOnMesh (coarseEdges ∪ fineEdges) (fun x => fine x - coarse x) := by
  classical
  have coarseIncluded : coarseEdges ⊆ coarseEdges ∪ fineEdges :=
    fun _ member => Finset.mem_union.mpr (Or.inl member)
  have fineIncluded : fineEdges ⊆ coarseEdges ∪ fineEdges :=
    fun _ member => Finset.mem_union.mpr (Or.inr member)
  exact affineOnMesh_sub (affineOnMesh_refine fineIncluded fineWest fineEast inside fineLaw)
    (affineOnMesh_refine coarseIncluded coarseWest coarseEast inside coarseLaw)

/-- An exact interpolation is bounded by the two signed endpoint values. -/
theorem affineOnInterval_between_endpoints {value : ℝ → ℝ} {left right cut : ℝ}
    (ordered : left < right) (law : AffineOnInterval value left right) (inside : cut ∈ Icc left right) :
    min (value left) (value right) ≤ value cut ∧ value cut ≤ max (value left) (value right) := by
  obtain ⟨slope, interpolate⟩ := law
  let θ := (cut - left) / (right - left)
  have widthPositive : 0 < right - left := sub_pos.mpr ordered
  have weightPositive : 0 ≤ θ := div_nonneg (sub_nonneg.mpr inside.1) widthPositive.le
  have weightBound : θ ≤ 1 := (div_le_iff₀ widthPositive).2 (by linarith only [inside.2])
  have representation : value cut = (1 - θ) * value left + θ * value right := by
    rw [interpolate cut inside, interpolate right ⟨ordered.le, le_rfl⟩]
    dsimp only [θ]
    field_simp [widthPositive.ne'] <;> ring
  rw [representation]
  exact affine_edge_bounds weightPositive weightBound

/-- A signed interval validated on the edge roster applies to every cut
in the common physical domain, including cuts inside differently sized cells. -/
theorem bounds_from_overlay_edges {edges : Finset ℝ} {west east lower upper : ℝ}
    {value : ℝ → ℝ} (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (affine : AffineOnMesh edges value)
    (edgeBounds : ∀ cut ∈ edges, lower ≤ value cut ∧ value cut ≤ upper) :
    ∀ cut ∈ Icc west east, lower ≤ value cut ∧ value cut ≤ upper := by
  classical
  intro cut inside
  by_cases member : cut ∈ edges
  · exact edgeBounds cut member
  · obtain ⟨left, right, interval, bracket⟩ :=
      consecutive_edges_of_nonedge westEdge eastEdge inside member
    have bounded := affineOnInterval_between_endpoints interval.2.2.1
      (affine interval) ⟨bracket.1.le, bracket.2.le⟩
    have lo := edgeBounds left interval.1
    have hi := edgeBounds right interval.2.1
    exact ⟨(le_min lo.1 hi.1).trans bounded.1, bounded.2.trans (max_le lo.2 hi.2)⟩

/-- Edge extrema are attained on the common physical domain. Together with
the all-cut signed enclosure this makes the edge bounds sharp. -/
theorem sharp_overlay_extrema {edges : Finset ℝ} {west east : ℝ} {value : ℝ → ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (edgesInside : ∀ cut ∈ edges, cut ∈ Icc west east) (affine : AffineOnMesh edges value) :
    ∃ lo hi, lo ∈ edges ∧ hi ∈ edges ∧
      IsLeast (value '' Icc west east) (value lo) ∧ IsGreatest (value '' Icc west east) (value hi) := by
  classical
  let values := edges.image value
  have nonempty : values.Nonempty := ⟨value west, Finset.mem_image.mpr ⟨west, westEdge, rfl⟩⟩
  obtain ⟨lo, loEdge, loValue⟩ := Finset.mem_image.mp (Finset.min'_mem values nonempty)
  obtain ⟨hi, hiEdge, hiValue⟩ := Finset.mem_image.mp (Finset.max'_mem values nonempty)
  have allCuts : ∀ cut ∈ Icc west east, value lo ≤ value cut ∧ value cut ≤ value hi := by
    apply bounds_from_overlay_edges westEdge eastEdge affine
    intro cut member
    have inside : value cut ∈ values := Finset.mem_image.mpr ⟨cut, member, rfl⟩
    rw [loValue, hiValue]
    exact ⟨Finset.min'_le values _ inside, Finset.le_max' values _ inside⟩
  refine ⟨lo, hi, loEdge, hiEdge, ⟨⟨lo, edgesInside lo loEdge, rfl⟩, ?_⟩,
    ⟨⟨hi, edgesInside hi hiEdge, rfl⟩, ?_⟩⟩
  · rintro result ⟨cut, inside, rfl⟩
    exact (allCuts cut inside).1
  · rintro result ⟨cut, inside, rfl⟩
    exact (allCuts cut inside).2

/-- The sharp uniform absolute error is the larger of the negative
signed minimum and the signed maximum. At least one checked edge attains it. -/
theorem sharp_uniform_overlay_error {edges : Finset ℝ} {west east : ℝ} {value : ℝ → ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (edgesInside : ∀ cut ∈ edges, cut ∈ Icc west east) (affine : AffineOnMesh edges value) :
    ∃ lo hi, lo ∈ edges ∧ hi ∈ edges ∧
      (∀ cut ∈ Icc west east, |value cut| ≤ max (-value lo) (value hi)) ∧
      (|value lo| = max (-value lo) (value hi) ∨ |value hi| = max (-value lo) (value hi)) := by
  obtain ⟨lo, hi, loEdge, hiEdge, least, greatest⟩ :=
    sharp_overlay_extrema westEdge eastEdge edgesInside affine
  have bound : ∀ cut ∈ Icc west east, |value cut| ≤ max (-value lo) (value hi) := by
    intro cut member
    have lower := least.2 (show value cut ∈ value '' Icc west east from ⟨cut, member, rfl⟩)
    have upper := greatest.2 (show value cut ∈ value '' Icc west east from ⟨cut, member, rfl⟩)
    have loBound : -(max (-value lo) (value hi)) ≤ value lo := by
      simpa only [neg_neg] using neg_le_neg (le_max_left (-value lo) (value hi))
    exact abs_le.mpr ⟨loBound.trans lower, upper.trans (le_max_right _ _)⟩
  refine ⟨lo, hi, loEdge, hiEdge, bound, ?_⟩
  rcases le_total (-value lo) (value hi) with positive | negative
  · exact Or.inr (le_antisymm (bound hi (edgesInside hi hiEdge))
      (by rw [max_eq_right positive]; exact le_abs_self _))
  · exact Or.inl (le_antisymm (bound lo (edgesInside lo loEdge))
      (by rw [max_eq_left negative]; exact neg_le_abs _))

/-- Sharp signed and absolute information for comparisons on two
nonmatching meshes is determined by their common edge overlay. -/
theorem sharp_nonmatching_tail_comparison {coarseEdges fineEdges : Finset ℝ}
    {west east : ℝ} {coarse fine : ℝ → ℝ}
    (coarseWest : west ∈ coarseEdges) (coarseEast : east ∈ coarseEdges)
    (fineWest : west ∈ fineEdges) (fineEast : east ∈ fineEdges)
    (inside : ∀ x ∈ coarseEdges ∪ fineEdges, x ∈ Icc west east)
    (coarseLaw : AffineOnMesh coarseEdges coarse) (fineLaw : AffineOnMesh fineEdges fine) :
    let difference := fun x => fine x - coarse x
    ∃ lo hi, lo ∈ coarseEdges ∪ fineEdges ∧ hi ∈ coarseEdges ∪ fineEdges ∧
      IsLeast (difference '' Icc west east) (difference lo) ∧
      IsGreatest (difference '' Icc west east) (difference hi) := by
  exact sharp_overlay_extrema (Finset.mem_union.mpr (Or.inl coarseWest))
    (Finset.mem_union.mpr (Or.inl coarseEast)) inside
    (affine_difference_on_overlay coarseWest coarseEast fineWest fineEast inside coarseLaw fineLaw)

/-- An exact signed weak-balance equality checked at the overlay edges
is valid at all cuts when every operand is affine on the overlay. -/
theorem weak_balance_from_overlay_edges {Term : Type*} {edges : Finset ℝ} {west east : ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (terms : Finset Term) (operand : Term → ℝ → ℝ) (difference : ℝ → ℝ)
    (differenceAffine : AffineOnMesh edges difference)
    (operandAffine : ∀ term ∈ terms, AffineOnMesh edges (operand term))
    (edgeBalance : ∀ cut ∈ edges, difference cut = ∑ term ∈ terms, operand term cut) :
    ∀ cut ∈ Icc west east, difference cut = ∑ term ∈ terms, operand term cut := by
  let residual := fun cut => difference cut - ∑ term ∈ terms, operand term cut
  have residualAffine : AffineOnMesh edges residual :=
    affineOnMesh_sub differenceAffine (affineOnMesh_sum terms operand operandAffine)
  have zeroEdges : ∀ cut ∈ edges, (0 : ℝ) ≤ residual cut ∧ residual cut ≤ 0 := by
    intro cut member
    have hz : residual cut = 0 := sub_eq_zero.mpr (edgeBalance cut member)
    rw [hz]
    exact ⟨le_rfl, le_rfl⟩
  intro cut inside
  have bounds := bounds_from_overlay_edges westEdge eastEdge residualAffine zeroEdges cut inside
  exact sub_eq_zero.mp (le_antisymm bounds.2 bounds.1)

/-- First-sublevel enclosure from the signed fine-minus-coarse edge
bounds. The upper and lower shifts use different signed endpoints. -/
theorem threshold_enclosure_from_overlay_edges {edges : Finset ℝ} {west east : ℝ}
    {coarse fine : ℝ → ℝ} {lower upper level earliest latest crossing : ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (differenceAffine : AffineOnMesh edges (fun cut => fine cut - coarse cut))
    (edgeBounds : ∀ cut ∈ edges, lower ≤ fine cut - coarse cut ∧ fine cut - coarse cut ≤ upper)
    (leftLeast : IsLeast { cut ∈ Icc west east | coarse cut ≤ level - lower } earliest)
    (rightLeast : IsLeast { cut ∈ Icc west east | coarse cut ≤ level - upper } latest)
    (fineLeast : IsLeast { cut ∈ Icc west east | fine cut ≤ level } crossing) :
    earliest ≤ crossing ∧ crossing ≤ latest :=
  signed_threshold_enclosure (bounds_from_overlay_edges westEdge eastEdge differenceAffine edgeBounds)
    leftLeast rightLeast fineLeast

/-- If the shifted upper threshold lies below zero, take the physical
right boundary. This remains valid with a dry plateau before that edge. -/
theorem threshold_overlay_enclosure_at_east_edge {edges : Finset ℝ} {west east : ℝ}
    {coarse fine : ℝ → ℝ} {lower level earliest crossing : ℝ}
    (westEdge : west ∈ edges) (eastEdge : east ∈ edges)
    (differenceAffine : AffineOnMesh edges (fun cut => fine cut - coarse cut))
    (edgeBounds : ∀ cut ∈ edges, lower ≤ fine cut - coarse cut)
    (leftLeast : IsLeast { cut ∈ Icc west east | coarse cut ≤ level - lower } earliest)
    (fineLeast : IsLeast { cut ∈ Icc west east | fine cut ≤ level } crossing) :
    earliest ≤ crossing ∧ crossing ≤ east := by
  classical
  have edgeNonempty : (edges.image (fun cut => fine cut - coarse cut)).Nonempty :=
    ⟨fine west - coarse west, Finset.mem_image.mpr ⟨west, westEdge, rfl⟩⟩
  let upper := (edges.image (fun cut => fine cut - coarse cut)).max' edgeNonempty
  have boundedEdges : ∀ cut ∈ edges, lower ≤ fine cut - coarse cut ∧ fine cut - coarse cut ≤ upper := by
    intro cut member
    have inImage : fine cut - coarse cut ∈ edges.image (fun x => fine x - coarse x) :=
      Finset.mem_image.mpr ⟨cut, member, rfl⟩
    exact ⟨edgeBounds cut member, Finset.le_max' _ _ inImage⟩
  exact signed_threshold_enclosure_at_domain_end
    (fun cut member => (bounds_from_overlay_edges westEdge eastEdge differenceAffine boundedEdges cut member).1)
    leftLeast fineLeast (fun _ member => member.2)

end GeoLean.Numerics.CommonTailOverlay
