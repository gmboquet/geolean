import GeoLean.RiverFormation.R03.MigrationGate

/-! Conservative survey gates in an already selected rational station/transverse chart. -/
namespace GeoLean.RiverFormation.R03.SurveyCorridor

open MigrationGate (Point interpolate)

/-- Both realized projected coordinates may vary independently within the same radius. -/
def WithinVertexError (radius : ℚ) (nominal actual : Point) : Prop :=
  |actual.1 - nominal.1| ≤ radius ∧ |actual.2 - nominal.2| ≤ radius

/-- The fixed station and transverse coordinates are the dot and cross products with the direction. -/
def project (origin direction point : Point) : Point :=
  (direction.1 * (point.1 - origin.1) + direction.2 * (point.2 - origin.2),
   direction.1 * (point.2 - origin.2) - direction.2 * (point.1 - origin.1))

def projectedMargin (direction : Point) (radius : ℚ) : ℚ :=
  (|direction.1| + |direction.2|) * radius

private theorem linear_margin {u v x y radius : ℚ} (hx : |x| ≤ radius) (hy : |y| ≤ radius) :
    |u * x + v * y| ≤ (|u| + |v|) * radius := by
  calc
    |u * x + v * y| ≤ |u * x| + |v * y| := abs_add_le _ _
    _ = |u| * |x| + |v| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |u| * radius + |v| * radius :=
      add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg u)) (mul_le_mul_of_nonneg_left hy (abs_nonneg v))
    _ = (|u| + |v|) * radius := by ring

/-- A pointwise Cartesian coordinate bound gives the same conservative margin in dot and cross coordinates. -/
theorem project_vertex_error (origin direction : Point) {radius : ℚ} {nominal actual : Point}
    (error : WithinVertexError radius nominal actual) :
    WithinVertexError (projectedMargin direction radius) (project origin direction nominal)
      (project origin direction actual) := by
  have dot : (project origin direction actual).1 - (project origin direction nominal).1 =
      direction.1 * (actual.1 - nominal.1) + direction.2 * (actual.2 - nominal.2) := by
    simp only [project]
    ring
  have cross : (project origin direction actual).2 - (project origin direction nominal).2 =
      direction.1 * (actual.2 - nominal.2) + (-direction.2) * (actual.1 - nominal.1) := by
    simp only [project]
    ring
  constructor
  · rw [dot]
    exact linear_margin error.1 error.2
  · rw [cross]
    simpa only [projectedMargin, abs_neg] using
      (linear_margin (u := direction.1) (v := -direction.2) error.2 error.1)

/-- The hull of two nominal coordinates, enlarged on both sides by the vertex radius. -/
def expandedHull (radius a b : ℚ) : ℚ × ℚ :=
  (min a b - radius, max a b + radius)

def InBand (bounds : ℚ × ℚ) (x : ℚ) : Prop := bounds.1 ≤ x ∧ x ≤ bounds.2

def OffBand (bounds : ℚ × ℚ) (x : ℚ) : Prop := x < bounds.1 ∨ bounds.2 < x

private theorem coordinate_segment {lower upper u a b : ℚ}
    (hu : 0 ≤ u ∧ u ≤ 1) (ha : lower ≤ a ∧ a ≤ upper) (hb : lower ≤ b ∧ b ≤ upper) :
    lower ≤ a + u * (b - a) ∧ a + u * (b - a) ≤ upper := by
  have hweight : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left ha.1 hweight, mul_le_mul_of_nonneg_left hb.1 hu.1]
  · nlinarith only [mul_le_mul_of_nonneg_left ha.2 hweight, mul_le_mul_of_nonneg_left hb.2 hu.1]

private theorem coordinate_enclosure {radius a b actualA actualB u : ℚ}
    (ha : |actualA - a| ≤ radius) (hb : |actualB - b| ≤ radius) (hu : 0 ≤ u ∧ u ≤ 1) :
    InBand (expandedHull radius a b) (actualA + u * (actualB - actualA)) := by
  have aa := abs_le.mp ha
  have bb := abs_le.mp hb
  apply coordinate_segment hu
  · dsimp [expandedHull]
    exact ⟨by linarith [min_le_left a b, aa.1], by linarith [le_max_left a b, aa.2]⟩
  · dsimp [expandedHull]
    exact ⟨by linarith [min_le_right a b, bb.1], by linarith [le_max_right a b, bb.2]⟩

/-- Every realization of a selected segment lies inside the two expanded endpoint hulls. -/
theorem segment_hulls {radius u : ℚ} {a b actualA actualB : Point}
    (left : WithinVertexError radius a actualA) (right : WithinVertexError radius b actualB)
    (parameter : 0 ≤ u ∧ u ≤ 1) :
    InBand (expandedHull radius a.1 b.1) (interpolate actualA actualB u).1 ∧
      InBand (expandedHull radius a.2 b.2) (interpolate actualA actualB u).2 := by
  exact ⟨coordinate_enclosure left.1 right.1 parameter, coordinate_enclosure left.2 right.2 parameter⟩

/-- A box separated from the station or the closed transverse strip excludes a gate intersection. -/
theorem excluded_gate_intersection {radius station width : ℚ} {a b actualA actualB : Point}
    (left : WithinVertexError radius a actualA) (right : WithinVertexError radius b actualB)
    (misses : OffBand (expandedHull radius a.1 b.1) station ∨
      (expandedHull radius a.2 b.2).2 < -width ∨ width < (expandedHull radius a.2 b.2).1) :
    ¬ ∃ u : ℚ, (0 ≤ u ∧ u ≤ 1) ∧ (interpolate actualA actualB u).1 = station ∧
      InBand (-width, width) (interpolate actualA actualB u).2 := by
  rintro ⟨u, parameter, hit, strip⟩
  obtain ⟨along, across⟩ := segment_hulls left right parameter
  rw [hit] at along
  rcases misses with (before | after) | (below | above)
  · exact (not_lt_of_ge along.1) before
  · exact (not_lt_of_ge along.2) after
  · exact (not_lt_of_ge (strip.1.trans across.2)) below
  · exact (not_lt_of_ge (across.1.trans strip.2)) above

/-- Membership in an actual consecutive edge of a single finite ordered survey polyline. -/
inductive PolylinePoint : List Point → Point → Prop where
  | segment {a b : Point} {rest : List Point} {u : ℚ} (parameter : 0 ≤ u ∧ u ≤ 1) :
      PolylinePoint (a :: b :: rest) (interpolate a b u)
  | later {a p : Point} {rest : List Point} : PolylinePoint rest p → PolylinePoint (a :: rest) p

def InStripInterior (width : ℚ) (p : Point) : Prop := -width < p.2 ∧ p.2 < width

private theorem strip_vertex {radius width : ℚ} {nominal actual : Point}
    (error : WithinVertexError radius nominal actual) (margin : |nominal.2| + radius < width) :
    InStripInterior width actual := by
  have bounds := abs_le.mp error.2
  exact ⟨by linarith [neg_abs_le nominal.2, bounds.1], by linarith [le_abs_self nominal.2, bounds.2]⟩

private theorem strip_middle {radius width : ℚ} {nominal actual : List Point}
    (aligned : List.Forall₂ (WithinVertexError radius) nominal actual)
    (clear : ∀ p ∈ nominal, |p.2| + radius < width) : ∀ p ∈ actual, InStripInterior width p := by
  induction aligned with
  | nil => simp
  | cons error _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact strip_vertex error (clear _ (by simp))
    · exact ih (fun v hv => clear v (List.mem_cons_of_mem _ hv)) p tail

/-- Every point on the path stays within the transverse strip when all vertices are interior. -/
theorem polyline_strip {width : ℚ} {points : List Point} {p : Point}
    (path : PolylinePoint points p) (vertices : ∀ q ∈ points, InStripInterior width q) :
    InStripInterior width p := by
  induction path with
  | @segment a b rest u parameter =>
    have ha := vertices a (by simp)
    have hb := vertices b (by simp)
    have interior := coordinate_segment parameter
      (show min a.2 b.2 ≤ a.2 ∧ a.2 ≤ max a.2 b.2 from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show min a.2 b.2 ≤ b.2 ∧ b.2 ≤ max a.2 b.2 from ⟨min_le_right _ _, le_max_right _ _⟩)
    dsimp [InStripInterior, interpolate]
    exact ⟨(lt_min ha.1 hb.1).trans_le interior.1, interior.2.trans_lt (max_lt ha.2 hb.2)⟩
  | later _ ih => exact ih (fun q hq => vertices q (List.mem_cons_of_mem _ hq))

private theorem segment_station {station : ℚ} {a b : Point} (left : a.1 ≤ station) (right : station ≤ b.1) :
    ∃ u : ℚ, (0 ≤ u ∧ u ≤ 1) ∧ (interpolate a b u).1 = station := by
  by_cases equal : a.1 = b.1
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [interpolate]; linarith⟩
  · have slope : 0 < b.1 - a.1 := by linarith [lt_of_le_of_ne (left.trans right) equal]
    let u := (station - a.1) / (b.1 - a.1)
    refine ⟨u, ⟨div_nonneg (sub_nonneg.mpr left) slope.le, ?_⟩, ?_⟩
    · exact (div_le_iff₀ slope).mpr (by linarith)
    · dsimp [interpolate, u]
      rw [div_mul_cancel₀ _ slope.ne']
      ring

/-- Construct an exact rational intersection on a consecutive edge, allowing station backtracking. -/
theorem polyline_station {station : ℚ} {first last : Point} (middle : List Point)
    (left : first.1 ≤ station) (right : station ≤ last.1) :
    ∃ p, PolylinePoint (first :: (middle ++ [last])) p ∧ p.1 = station := by
  induction middle generalizing first with
  | nil =>
    obtain ⟨u, parameter, hit⟩ := segment_station left right
    exact ⟨interpolate first last u, PolylinePoint.segment parameter, hit⟩
  | cons next rest ih =>
    by_cases reached : station ≤ next.1
    · obtain ⟨u, parameter, hit⟩ := segment_station left reached
      exact ⟨interpolate first next u, PolylinePoint.segment parameter, hit⟩
    · obtain ⟨p, trace, hit⟩ := ih (le_of_not_ge reached)
      exact ⟨p, PolylinePoint.later trace, hit⟩

/-- Two points occur in this order, either on one segment or on successive segments of one line. -/
inductive PolylineOrder : List Point → Point → Point → Prop where
  | onEdge {a b : Point} {rest : List Point} {u v : ℚ}
      (first : 0 ≤ u ∧ u ≤ 1) (second : 0 ≤ v ∧ v ≤ 1) (ordered : u ≤ v) :
      PolylineOrder (a :: b :: rest) (interpolate a b u) (interpolate a b v)
  | onLaterEdge {a b q : Point} {rest : List Point} {u : ℚ}
      (first : 0 ≤ u ∧ u ≤ 1) (second : PolylinePoint (b :: rest) q) :
      PolylineOrder (a :: b :: rest) (interpolate a b u) q
  | later {a p q : Point} {rest : List Point} : PolylineOrder rest p q → PolylineOrder (a :: rest) p q

theorem PolylineOrder.members {points : List Point} {p q : Point} (trace : PolylineOrder points p q) :
    PolylinePoint points p ∧ PolylinePoint points q := by
  induction trace with
  | onEdge first second _ => exact ⟨.segment first, .segment second⟩
  | onLaterEdge first second => exact ⟨.segment first, .later second⟩
  | later _ ih => exact ⟨.later ih.1, .later ih.2⟩

private theorem ordered_segment_stations {lower upper : ℚ} {a b : Point} {rest : List Point}
    (left : a.1 ≤ lower) (order : lower < upper) (right : upper ≤ b.1) :
    ∃ p q, PolylineOrder (a :: b :: rest) p q ∧ p.1 = lower ∧ q.1 = upper := by
  obtain ⟨u, hu, pu⟩ := segment_station left (order.le.trans right)
  obtain ⟨v, hv, qv⟩ := segment_station (left.trans order.le) right
  have slope : 0 < b.1 - a.1 := by linarith
  have monotone : u ≤ v := by
    by_contra! backwards
    simp only [interpolate] at pu qv
    linarith [mul_lt_mul_of_pos_right backwards slope]
  exact ⟨interpolate a b u, interpolate a b v, .onEdge hu hv monotone, pu, qv⟩

/-- The start-side gate can be encountered before the far-side gate on the same traversal. -/
theorem polyline_ordered_stations {lower upper : ℚ} {first last : Point} (middle : List Point)
    (left : first.1 ≤ lower) (order : lower < upper) (right : upper ≤ last.1) :
    ∃ p q, PolylineOrder (first :: (middle ++ [last])) p q ∧ p.1 = lower ∧ q.1 = upper := by
  induction middle generalizing first with
  | nil => exact ordered_segment_stations left order right
  | cons next rest ih =>
    by_cases far : upper ≤ next.1
    · exact ordered_segment_stations left order far
    by_cases near : lower ≤ next.1
    · obtain ⟨u, parameter, hit⟩ := segment_station left near
      obtain ⟨q, trace, secondHit⟩ := polyline_station (first := next) (last := last) rest (le_of_not_ge far) right
      exact ⟨interpolate first next u, q, .onLaterEdge parameter trace, hit, secondHit⟩
    · obtain ⟨p, q, trace, firstHit, secondHit⟩ := ih (le_of_not_ge near)
      exact ⟨p, q, .later trace, firstHit, secondHit⟩

/-- The same realized polyline lies in the strip and meets both fixed finite gates in order. -/
theorem robust_same_polyline_crosses_gates {radius width length : ℚ}
    {first last actualFirst actualLast : Point} {middle actualMiddle : List Point}
    (startError : WithinVertexError radius first actualFirst)
    (endError : WithinVertexError radius last actualLast)
    (aligned : List.Forall₂ (WithinVertexError radius) middle actualMiddle)
    (positiveLength : 0 < length) (before : first.1 + radius < 0) (after : length < last.1 - radius)
    (transverse : ∀ p ∈ first :: (middle ++ [last]), |p.2| + radius < width) :
    let path := actualFirst :: (actualMiddle ++ [actualLast])
    (∀ p, PolylinePoint path p → InStripInterior width p) ∧
      (∃ p q, PolylineOrder path p q ∧ p.1 = 0 ∧ q.1 = length ∧
        InBand (-width, width) p.2 ∧ InBand (-width, width) q.2) := by
  dsimp only
  have left : actualFirst.1 < 0 := by linarith [(abs_le.mp startError.1).2]
  have right : length < actualLast.1 := by linarith [(abs_le.mp endError.1).1]
  have inside : ∀ p ∈ actualFirst :: (actualMiddle ++ [actualLast]), InStripInterior width p := by
    intro p member
    rcases List.mem_cons.mp member with rfl | rest
    · exact strip_vertex startError (transverse _ (by simp))
    · rcases List.mem_append.mp rest with interior | endpoint
      · exact strip_middle aligned (fun q hq => transverse q (by simp [hq])) p interior
      · have eq := List.mem_singleton.mp endpoint
        subst p
        exact strip_vertex endError (transverse _ (by simp))
  obtain ⟨p, q, trace, firstHit, secondHit⟩ := polyline_ordered_stations
    (first := actualFirst) (last := actualLast) actualMiddle left.le positiveLength right.le
  have firstBounds := polyline_strip trace.members.1 inside
  have secondBounds := polyline_strip trace.members.2 inside
  exact ⟨fun p h => polyline_strip h inside, p, q, trace, firstHit, secondHit,
    ⟨firstBounds.1.le, firstBounds.2.le⟩, ⟨secondBounds.1.le, secondBounds.2.le⟩⟩

end GeoLean.RiverFormation.R03.SurveyCorridor
