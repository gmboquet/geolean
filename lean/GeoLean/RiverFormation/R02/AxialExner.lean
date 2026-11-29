import GeoLean.RiverFormation.R02.AxialRemap
import Mathlib.Data.Real.Basic

/-! One signed Exner balance over an instantaneous axial remesh and a common flux window. -/

namespace GeoLean.RiverFormation.R02.AxialExner

open AxialRemap

noncomputable section

structure Band where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper
  deriving DecidableEq

def Band.contains (band : Band) (value : ℝ) : Prop := (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def Band.point (point : ℚ) : Band := ⟨point, point, le_rfl⟩

def Band.add (left right : Band) : Band :=
  ⟨left.lower + right.lower, left.upper + right.upper, add_le_add left.ordered right.ordered⟩

def Band.sub (left right : Band) : Band :=
  ⟨left.lower - right.upper, left.upper - right.lower, sub_le_sub left.ordered right.ordered⟩

theorem Band.point_contains (point : ℚ) : (Band.point point).contains (point : ℝ) := ⟨le_rfl, le_rfl⟩

theorem Band.add_contains {left right : Band} {a b : ℝ}
    (first : left.contains a) (second : right.contains b) : (left.add right).contains (a + b) := by
  simpa only [Band.contains, Band.add, Rat.cast_add] using
    And.intro (add_le_add first.1 second.1) (add_le_add first.2 second.2)

theorem Band.sub_contains {left right : Band} {a b : ℝ}
    (first : left.contains a) (second : right.contains b) : (left.sub right).contains (a - b) := by
  simpa only [Band.contains, Band.sub, Rat.cast_sub] using
    And.intro (sub_le_sub first.1 second.2) (sub_le_sub first.2 second.1)

inductive Decision where
  | within | outside | unresolved
  deriving DecidableEq, Repr

def Band.decision (band : Band) (tolerance : ℚ) : Decision :=
  if -tolerance ≤ band.lower ∧ band.upper ≤ tolerance then .within
  else if band.upper < -tolerance ∨ tolerance < band.lower then .outside
  else .unresolved

theorem Band.within_sound {band : Band} {tolerance : ℚ} {value : ℝ} (contained : band.contains value)
    (verdict : band.decision tolerance = .within) : |value| ≤ (tolerance : ℝ) := by
  unfold Band.decision at verdict
  split at verdict
  · rename_i window
    have lower : -(tolerance : ℝ) ≤ (band.lower : ℝ) := by exact_mod_cast window.1
    have upper : (band.upper : ℝ) ≤ (tolerance : ℝ) := by exact_mod_cast window.2
    exact abs_le.mpr ⟨lower.trans contained.1, contained.2.trans upper⟩
  · split at verdict <;> contradiction

theorem Band.outside_sound {band : Band} {tolerance : ℚ} {value : ℝ} (contained : band.contains value)
    (verdict : band.decision tolerance = .outside) : (tolerance : ℝ) < |value| := by
  unfold Band.decision at verdict
  split at verdict
  · contradiction
  · split at verdict
    · rename_i separated
      rcases separated with below | above
      · have lower : (band.upper : ℝ) < -(tolerance : ℝ) := by exact_mod_cast below
        have beyond := neg_lt_neg (contained.2.trans_lt lower)
        exact (neg_neg (tolerance : ℝ) ▸ beyond).trans_le (neg_le_abs value)
      · have upper : (tolerance : ℝ) < (band.lower : ℝ) := by exact_mod_cast above
        exact (upper.trans_le contained.1).trans_le (le_abs_self value)
    · contradiction

structure Balance where
  opening : ℚ
  closing : ℚ
  net : Band
  residual : Band
  tolerance : ℚ
  decision : Decision
  deriving DecidableEq

def balance (opening closing : ℚ) (upstream downstream source : Band) (tolerance : ℚ) : Balance :=
  let net := (upstream.sub downstream).add source
  let residual := (Band.point (closing - opening)).sub net
  ⟨opening, closing, net, residual, tolerance, residual.decision tolerance⟩

def signedResidual (opening closing upstream downstream source : ℝ) : ℝ :=
  closing - opening - (upstream - downstream + source)

theorem balance_contains {opening closing tolerance : ℚ} {upstream downstream source : Band}
    {actualUp actualDown actualSource : ℝ} (up : upstream.contains actualUp)
    (down : downstream.contains actualDown) (bed : source.contains actualSource) :
    (balance opening closing upstream downstream source tolerance).residual.contains
      (signedResidual opening closing actualUp actualDown actualSource) := by
  simpa only [balance, signedResidual, Rat.cast_sub] using
    Band.sub_contains (Band.point_contains (closing - opening)) (Band.add_contains (Band.sub_contains up down) bed)

variable {grains : ℕ}

structure Face (grains : ℕ) where
  position : ℚ
  amount : Fin grains → Band

/-- Each interior face is one indexed object shared by both neighboring balances. -/
inductive FluxPath (grains : ℕ) : List (BedCell grains) → Face grains → Face grains → Type
  | finish (face : Face grains) : FluxPath grains [] face face
  | step (cell : BedCell grains) {rest : List (BedCell grains)} {upstream downstream last : Face grains}
      (source : Fin grains → Band) (startAt : upstream.position = cell.span.lower)
      (endAt : downstream.position = cell.span.upper) (tail : FluxPath grains rest downstream last) :
      FluxPath grains (cell :: rest) upstream last

/-- Accept exactly one aligned face sequence and one named source for every receiving cell. -/
def FluxPath.check : (cells : List (BedCell grains)) → (first : Face grains) →
    List (Face grains) → List (String × (Fin grains → Band)) →
    Option ((last : Face grains) × FluxPath grains cells first last)
  | [], first, [], [] => some ⟨first, .finish first⟩
  | cell :: rest, first, next :: faces, (name, source) :: sources =>
    if aligned : first.position = cell.span.lower ∧ next.position = cell.span.upper ∧ name = cell.id then do
      let ⟨last, path⟩ ← check rest next faces sources
      return ⟨last, .step cell source aligned.1 aligned.2.1 path⟩
    else none
  | _, _, _, _ => none

structure Event {chart : Chart grains} (opening closing : Inventory chart) where
  first : Face grains
  last : Face grains
  flux : FluxPath grains closing.cells first last
  timeOrdered : opening.time < closing.time
  firstPosition : first.position = chart.reach.lower
  lastPosition : last.position = chart.reach.upper
  tolerance : Fin grains → ℚ
  toleranceNonnegative : ∀ grain, 0 ≤ tolerance grain

def FluxPath.sourceSum : {cells : List (BedCell grains)} → {first last : Face grains} →
    FluxPath grains cells first last → Fin grains → Band
  | _, _, _, .finish _, _ => .point 0
  | _, _, _, .step _ source _ _ tail, grain => (source grain).add (tail.sourceSum grain)

def FluxPath.faceAmounts (faceValue : ℚ → Fin grains → ℝ) :
    {cells : List (BedCell grains)} → {first last : Face grains} → FluxPath grains cells first last → Prop
  | _, _, _, .finish face => ∀ grain, (face.amount grain).contains (faceValue face.position grain)
  | _, _, _, @FluxPath.step _ _ _ upstream _ _ _ _ _ tail =>
    (∀ grain, (upstream.amount grain).contains (faceValue upstream.position grain)) ∧ tail.faceAmounts faceValue

def FluxPath.bedAmounts (bedValue : String → Fin grains → ℝ) :
    {cells : List (BedCell grains)} → {first last : Face grains} → FluxPath grains cells first last → Prop
  | _, _, _, .finish _ => True
  | _, _, _, .step cell source _ _ tail =>
    (∀ grain, (source grain).contains (bedValue cell.id grain)) ∧ tail.bedAmounts bedValue

theorem FluxPath.first_contains {cells : List (BedCell grains)} {first last : Face grains}
    {path : FluxPath grains cells first last} {faceValue : ℚ → Fin grains → ℝ}
    (realized : path.faceAmounts faceValue) (grain : Fin grains) :
    (first.amount grain).contains (faceValue first.position grain) := by
  cases path with
  | finish => exact realized grain
  | step => exact realized.1 grain

theorem FluxPath.last_contains {cells : List (BedCell grains)} {first last : Face grains}
    {path : FluxPath grains cells first last} {faceValue : ℚ → Fin grains → ℝ}
    (realized : path.faceAmounts faceValue) (grain : Fin grains) :
    (last.amount grain).contains (faceValue last.position grain) := by
  induction path with
  | finish => exact realized grain
  | step _ _ _ _ _ ih => exact ih realized.2

theorem FluxPath.sourceSum_contains {cells : List (BedCell grains)} {first last : Face grains}
    {path : FluxPath grains cells first last} {bedValue : String → Fin grains → ℝ}
    (realized : path.bedAmounts bedValue) (grain : Fin grains) :
    (path.sourceSum grain).contains (cells.map fun cell => bedValue cell.id grain).sum := by
  induction path with
  | finish => simpa [FluxPath.sourceSum] using Band.point_contains 0
  | step _ _ _ _ _ ih => exact Band.add_contains (realized.1 grain) (ih realized.2)

def FluxPath.cellsFor (chart : Chart grains) (opening : Inventory chart) (grain : Fin grains) (tolerance : ℚ) :
    {cells : List (BedCell grains)} → {first last : Face grains} → FluxPath grains cells first last → List (String × Balance)
  | _, _, _, .finish _ => []
  | _, _, _, @FluxPath.step _ cell _ upstream downstream _ source _ _ tail =>
    (cell.id, balance (opening.remapped chart cell.span grain) (cell.mass chart grain)
      (upstream.amount grain) (downstream.amount grain) (source grain) tolerance) ::
    cellsFor chart opening grain tolerance tail

def FluxPath.realResiduals (chart : Chart grains) (opening : Inventory chart)
    (grain : Fin grains) (faceValue : ℚ → Fin grains → ℝ) (bedValue : String → Fin grains → ℝ) :
    {cells : List (BedCell grains)} → {first last : Face grains} → FluxPath grains cells first last → List ℝ
  | _, _, _, .finish _ => []
  | _, _, _, @FluxPath.step _ cell _ upstream downstream _ _ _ _ tail =>
    signedResidual (opening.remapped chart cell.span grain) (cell.mass chart grain)
      (faceValue upstream.position grain) (faceValue downstream.position grain) (bedValue cell.id grain) ::
    realResiduals chart opening grain faceValue bedValue tail

theorem FluxPath.locally_enclosed (chart : Chart grains) (opening : Inventory chart) (grain : Fin grains)
    (tolerance : ℚ) {cells : List (BedCell grains)} {first last : Face grains} (path : FluxPath grains cells first last)
    {faceValue : ℚ → Fin grains → ℝ} {bedValue : String → Fin grains → ℝ}
    (faces : path.faceAmounts faceValue) (sources : path.bedAmounts bedValue) :
    List.Forall₂ (fun row value => row.2.residual.contains value)
      (path.cellsFor chart opening grain tolerance) (path.realResiduals chart opening grain faceValue bedValue) := by
  induction path with
  | finish => exact .nil
  | step _ _ _ _ _ ih =>
    exact .cons (balance_contains (faces.1 grain) (FluxPath.first_contains faces.2 grain) (sources.1 grain))
      (ih faces.2 sources.2)

private theorem FluxPath.telescope (chart : Chart grains) (opening : Inventory chart) (grain : Fin grains)
    {cells : List (BedCell grains)} {first last : Face grains} (path : FluxPath grains cells first last)
    (faceValue : ℚ → Fin grains → ℝ) (bedValue : String → Fin grains → ℝ) :
    (path.realResiduals chart opening grain faceValue bedValue).sum =
      signedResidual ((cells.map fun cell => (opening.remapped chart cell.span grain : ℝ)).sum)
        ((cells.map fun cell => (cell.mass chart grain : ℝ)).sum)
        (faceValue first.position grain) (faceValue last.position grain)
        ((cells.map fun cell => bedValue cell.id grain).sum) := by
  induction path with
  | finish => simp [FluxPath.realResiduals, signedResidual]
  | step _ _ _ _ _ ih =>
    simp only [FluxPath.realResiduals, List.sum_cons, List.map_cons, ih, signedResidual]
    ring

def Event.reachBalance {chart : Chart grains} {opening closing : Inventory chart} (event : Event opening closing)
    (grain : Fin grains) : Balance :=
  balance (opening.total chart grain) (closing.total chart grain) (event.first.amount grain)
    (event.last.amount grain) (event.flux.sourceSum grain) (event.tolerance grain)

def Event.cellBalances {chart : Chart grains} {opening closing : Inventory chart} (event : Event opening closing)
    (grain : Fin grains) : List (String × Balance) :=
  event.flux.cellsFor chart opening grain (event.tolerance grain)

def Event.decision {chart : Chart grains} {opening closing : Inventory chart} (event : Event opening closing) : Decision :=
  let assessed := (List.finRange grains).flatMap fun grain =>
    (event.reachBalance grain).decision :: (event.cellBalances grain).map fun row => row.2.decision
  if assessed.any (fun result => decide (result = .outside)) then .outside
  else if !assessed.isEmpty && assessed.all (fun result => decide (result = .within)) then .within
  else .unresolved

private theorem cast_sum {α : Type} (rows : List α) (value : α → ℚ) :
    (((rows.map value).sum : ℚ) : ℝ) = (rows.map fun row => (value row : ℝ)).sum := by
  induction rows with
  | nil => simp
  | cons _ _ ih => simp [Rat.cast_add, ih]

/-- The signed row residuals sum to the reach residual using the two measured boundary faces. -/
theorem Event.reach_identity {chart : Chart grains} {opening closing : Inventory chart} (event : Event opening closing)
    (grain : Fin grains) (faceValue : ℚ → Fin grains → ℝ) (bedValue : String → Fin grains → ℝ) :
    (event.flux.realResiduals chart opening grain faceValue bedValue).sum =
      signedResidual (opening.total chart grain) (closing.total chart grain)
        (faceValue event.first.position grain) (faceValue event.last.position grain)
        ((closing.cells.map fun cell => bedValue cell.id grain).sum) := by
  rw [event.flux.telescope chart opening grain faceValue bedValue, ← cast_sum, ← cast_sum,
    opening.remap_conserves chart closing grain]
  rfl

theorem Event.reach_enclosed {chart : Chart grains} {opening closing : Inventory chart} (event : Event opening closing)
    (grain : Fin grains) {faceValue : ℚ → Fin grains → ℝ} {bedValue : String → Fin grains → ℝ}
    (faces : event.flux.faceAmounts faceValue) (sources : event.flux.bedAmounts bedValue) :
    (event.reachBalance grain).residual.contains (event.flux.realResiduals chart opening grain faceValue bedValue).sum := by
  rw [event.reach_identity grain faceValue bedValue]
  exact balance_contains (event.flux.first_contains faces grain) (event.flux.last_contains faces grain)
    (event.flux.sourceSum_contains sources grain)

end

end GeoLean.RiverFormation.R02.AxialExner
