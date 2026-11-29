import GeoLean.General.ScientificTypes

/-! Conditional volume arithmetic for prescribed surface oil-rate stages.
The original calibrated bin means, surface basis and active-control premises
belong to the selected study. The enclosures below impose no response model. -/
namespace GeoLean.Oil.R03.WellControlVolumes

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Band.Contains (band : Band) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def Band.add (left right : Band) : Band := ⟨left.lower + right.lower, left.upper + right.upper⟩
def Band.sub (left right : Band) : Band := ⟨left.lower - right.upper, left.upper - right.lower⟩
def Band.scale (x : Band) (factor : ℚ) : Band := ⟨factor * x.lower, factor * x.upper⟩
def Band.over (x : Band) (divisor : ℚ) : Band := ⟨x.lower / divisor, x.upper / divisor⟩
def Band.point (value : ℚ) : Band := ⟨value, value⟩

theorem Band.add_contains {left right : Band} {a b : ℝ}
    (ha : left.Contains a) (hb : right.Contains b) : (left.add right).Contains (a + b) := by
  simpa only [Band.Contains, Band.add, Rat.cast_add] using
    And.intro (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2)

theorem Band.sub_contains {left right : Band} {a b : ℝ}
    (ha : left.Contains a) (hb : right.Contains b) : (left.sub right).Contains (a - b) := by
  simpa only [Band.Contains, Band.sub, Rat.cast_sub] using
    And.intro (sub_le_sub ha.1 hb.2) (sub_le_sub ha.2 hb.1)

theorem Band.scale_contains {band : Band} {actual : ℝ} {factor : ℚ}
    (inside : band.Contains actual) (sign : 0 ≤ factor) : (band.scale factor).Contains ((factor : ℝ) * actual) := by
  have positive : (0 : ℝ) ≤ factor := by exact_mod_cast sign
  simpa only [Band.Contains, Band.scale, Rat.cast_mul] using
    And.intro (mul_le_mul_of_nonneg_left inside.1 positive) (mul_le_mul_of_nonneg_left inside.2 positive)

theorem Band.over_contains {band : Band} {actual : ℝ} {divisor : ℚ}
    (inside : band.Contains actual) (sign : 0 < divisor) : (band.over divisor).Contains (actual / (divisor : ℝ)) := by
  have positive : (0 : ℝ) ≤ divisor := by exact_mod_cast sign.le
  simpa only [Band.Contains, Band.over, Rat.cast_div] using
    And.intro (div_le_div_of_nonneg_right inside.1 positive) (div_le_div_of_nonneg_right inside.2 positive)

structure Window where
  start : ℚ
  finish : ℚ
  positive : start < finish
  deriving DecidableEq, Repr

def Window.duration (window : Window) : ℚ := window.finish - window.start

theorem Window.duration_positive (window : Window) : 0 < window.duration :=
  sub_pos.mpr window.positive

def covers (start finish : ℚ) : List Window → Bool
  | [] => start == finish
  | window :: rest => decide (window.start = start ∧ window.finish ≤ finish) && covers window.finish finish rest

theorem covers_duration {start finish : ℚ} {windows : List Window}
    (complete : covers start finish windows = true) :
    (windows.map Window.duration).sum = finish - start := by
  induction windows generalizing start with
  | nil =>
    have same : start = finish := beq_iff_eq.mp complete
    simp [same]
  | cons window rest ih =>
    have current : (window.start = start ∧ window.finish ≤ finish) ∧ covers window.finish finish rest = true := by
      simpa only [covers, Bool.and_eq_true, decide_eq_true_eq] using complete
    simp only [List.map_cons, List.sum_cons, Window.duration, current.1.1, ih current.2]
    ring

abbrev PhaseBands := List (String × Band)

def phaseBand (bands : PhaseBands) (phase : String) : Band :=
  (bands.lookup phase).getD (Band.point 0)

structure Bin where
  window : Window
  rates : PhaseBands
  deriving DecidableEq

def phaseVolume (phase : String) : List Bin → Band
  | [] => Band.point 0
  | bin :: rest => ((phaseBand bin.rates phase).scale bin.window.duration).add (phaseVolume phase rest)

def actualPhaseVolume (means : Bin → ℝ) (bins : List Bin) : ℝ :=
  (bins.map fun bin => (bin.window.duration : ℝ) * means bin).sum

/-- The original positive durations weight each conditional bin-mean enclosure. -/
theorem phase_volume_enclosed (phase : String) (bins : List Bin) (means : Bin → ℝ)
    (inside : ∀ bin ∈ bins, (phaseBand bin.rates phase).Contains (means bin)) :
    (phaseVolume phase bins).Contains (actualPhaseVolume means bins) := by
  induction bins with
  | nil => simp [phaseVolume, actualPhaseVolume, Band.point, Band.Contains]
  | cons bin rest ih =>
    have head := Band.scale_contains (inside bin List.mem_cons_self) bin.window.duration_positive.le
    have tail := ih (fun row member => inside row (List.mem_cons_of_mem _ member))
    exact Band.add_contains head tail

def volumeBands (phases : List String) (bins : List Bin) : PhaseBands :=
  phases.map fun phase => (phase, phaseVolume phase bins)

private theorem phaseBand_map {phases : List String} {phase : String} (found : phase ∈ phases) (f : String → Band) :
    phaseBand (phases.map (fun id => (id, f id))) phase = f phase := by
  induction phases with
  | nil => simp at found
  | cons first rest ih =>
    simp only [List.mem_cons] at found
    by_cases same : phase = first
    · subst first
      simp [phaseBand]
    · have available := found.resolve_left same
      have tail := ih available
      have different : (phase == first) = false :=
        Bool.eq_false_iff.mpr (fun matched => same (beq_iff_eq.mp matched))
      simpa [phaseBand, List.lookup, different] using tail

theorem phase_band_volume {phases : List String} {phase : String} (found : phase ∈ phases) (bins : List Bin) :
    phaseBand (volumeBands phases bins) phase = phaseVolume phase bins :=
  phaseBand_map found (fun id => phaseVolume id bins)

inductive Decision where
  | within
  | outside
  | unresolved
  deriving DecidableEq, Repr

def decideTolerance (residual : Band) (tolerance : ℚ) : Decision :=
  if -tolerance ≤ residual.lower ∧ residual.lower ≤ residual.upper ∧ residual.upper ≤ tolerance then .within
  else if residual.upper < -tolerance ∨ tolerance < residual.lower then .outside
  else .unresolved

theorem within_tolerance_sound {residual : Band} {tolerance : ℚ} {actual : ℝ}
    (assessment : decideTolerance residual tolerance = .within) (inside : residual.Contains actual) :
    |actual| ≤ (tolerance : ℝ) := by
  unfold decideTolerance at assessment
  split at assessment
  · rename_i accepted
    have lower : -(tolerance : ℝ) ≤ (residual.lower : ℝ) := by exact_mod_cast accepted.1
    have upper : (residual.upper : ℝ) ≤ tolerance := by exact_mod_cast accepted.2.2
    exact abs_le.mpr ⟨lower.trans inside.1, inside.2.trans upper⟩
  · split at assessment <;> contradiction

def combineDecisions (decisions : List Decision) : Decision :=
  if decisions.contains .outside then .outside
  else if !decisions.isEmpty && decisions.all (· == .within) then .within
  else .unresolved

structure Branches (α : Type) where
  baseline : α
  changed : α
  deriving DecidableEq

inductive Branch where
  | baseline
  | changed
  deriving DecidableEq

structure ScheduledStage where
  name : String
  window : Window
  targets : Branches ℚ
  deriving DecidableEq

structure BranchReport where
  target : ℚ
  meanOilRate : Band
  residual : Band
  tolerance : ℚ
  production : PhaseBands
  decision : Decision
  deriving DecidableEq

def projectBranch (phases : List String) (oil : String) (stage : Window) (bins : List Bin)
    (target tolerance : ℚ) : BranchReport :=
  let production := volumeBands phases bins
  let mean := (phaseBand production oil).over stage.duration
  let residual := mean.sub (Band.point target)
  ⟨target, mean, residual, tolerance, production, decideTolerance residual tolerance⟩

/-- The stage average is formed using the exact positive registered duration. -/
theorem stage_oil_residual_enclosed {phases : List String} {oil : String} (known : oil ∈ phases)
    (stage : Window) (bins : List Bin) (target tolerance : ℚ) (means : Bin → ℝ)
    (validMeans : ∀ bin ∈ bins, (phaseBand bin.rates oil).Contains (means bin)) :
    let row := projectBranch phases oil stage bins target tolerance
    let actualMean := actualPhaseVolume means bins / (stage.duration : ℝ)
    row.meanOilRate.Contains actualMean ∧ row.residual.Contains (actualMean - (target : ℝ)) := by
  have volume := phase_volume_enclosed oil bins means validMeans
  have avg := Band.over_contains volume stage.duration_positive
  have targetInside : (Band.point target).Contains (target : ℝ) := ⟨le_rfl, le_rfl⟩
  simpa only [projectBranch, phase_band_volume known] using
    And.intro avg (Band.sub_contains avg targetInside)

def effectBands (phases : List String) (baseline changed : PhaseBands) : PhaseBands :=
  phases.map fun phase => (phase, (phaseBand changed phase).sub (phaseBand baseline phase))

theorem phase_effect_enclosed {phases : List String} {phase : String} (known : phase ∈ phases)
    (baseline changed : List Bin) (baselineMeans changedMeans : Bin → ℝ)
    (inBaseline : ∀ bin ∈ baseline, (phaseBand bin.rates phase).Contains (baselineMeans bin))
    (inChanged : ∀ bin ∈ changed, (phaseBand bin.rates phase).Contains (changedMeans bin)) :
    (phaseBand (effectBands phases (volumeBands phases baseline) (volumeBands phases changed)) phase).Contains
      (actualPhaseVolume changedMeans changed - actualPhaseVolume baselineMeans baseline) := by
  unfold effectBands
  rw [phaseBand_map known, phase_band_volume known, phase_band_volume known]
  exact Band.sub_contains
    (phase_volume_enclosed phase changed changedMeans inChanged)
    (phase_volume_enclosed phase baseline baselineMeans inBaseline)

#print axioms covers_duration
#print axioms within_tolerance_sound
#print axioms phase_volume_enclosed
#print axioms stage_oil_residual_enclosed
#print axioms phase_effect_enclosed

end GeoLean.Oil.R03.WellControlVolumes
