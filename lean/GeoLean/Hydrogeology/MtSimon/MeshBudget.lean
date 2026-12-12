import GeoLean.Geochemistry.ReactiveTransport.ComponentBalance
import GeoLean.Hydrogeology.MtSimon.CarbonBudget

/-! Liu, Lu, Zhu & Xiao (2011), Mt. Simon model, §§3.2 and 5.3. Store
injected-carbon amounts on one CO₂-equivalent basis in the mobile,
residual, dissolved and mineral pools. Cell volumes and face areas are
already included. Input and export are fluxes in amount/time, including
signed advective transport at the outer boundary. Shut-in sets injection
to zero. Zero dispersive gradient alone leaves the advective outlet open. -/

namespace GeoLean.Geochemistry.InjectedCarbonMeshBudget

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Geochemistry.ReactiveReservoirBalance
open Finset

variable {Cell Edge Reaction : Type} [Fintype Cell] [Fintype Edge] [Fintype Reaction]
  [DecidableEq Cell]

/-- Four pools on a fixed oriented mesh. One intercell flux per pool and
face is shared by the two neighboring cells. Each column of the reaction
and phase-transfer ledger conserves the tracked carbon. -/
structure Run (Cell Edge Reaction : Type) [Fintype Reaction] where
  mesh : Mesh Cell Edge
  stepYears : ℕ → ℚ
  positiveStep : ∀ n, 0 < stepYears n
  amount : ℕ → Cell → Fin 4 → ℚ
  faceRate : ℕ → Fin 4 → Edge → ℚ
  inlet : ℕ → Cell → Fin 4 → ℚ
  outlet : ℕ → Cell → Fin 4 → ℚ
  stoich : Reaction → Fin 4 → ℚ
  balanced : ∀ j, ∑ i, stoich j i = 0
  reactionRate : ℕ → Cell → Reaction → ℚ

namespace Run

variable (m : Run Cell Edge Reaction)

def total (v : Cell → Fin 4 → ℚ) : ℚ := ∑ i, ∑ c, v c i

def expected (n : ℕ) (c : Cell) (i : Fin 4) : ℚ :=
  afterStep m.mesh (m.faceRate n i) (fun x => m.amount n x i)
    (fun x => ∑ j, m.stoich j i * m.reactionRate n x j)
    (fun x => m.inlet n x i) (fun x => m.outlet n x i) (m.stepYears n) c

/-- Amount residual from the actual recorded update. A residual reported
as a rate must be multiplied by the step duration before binding here. -/
def defect (n : ℕ) (c : Cell) (i : Fin 4) : ℚ :=
  m.amount (n + 1) c i - m.expected n c i

def netInput (n : ℕ) : ℚ :=
  m.stepYears n * (total (m.inlet n) - total (m.outlet n))

theorem step_identity (n : ℕ) :
    total (m.amount (n + 1)) =
    total (m.amount n) + m.netInput n + total (m.defect n) := by
  have exactStep : total (m.expected n) = total (m.amount n) + m.netInput n := by
    simpa [total, netInput] using global_component_balance m.mesh (fun _ : Fin 4 => (1 : ℚ))
      m.stoich (m.reactionRate n) (m.faceRate n) (m.amount n) (m.expected n)
      (m.inlet n) (m.outlet n) (m.stepYears n) (by simpa using m.balanced)
      (fun _ _ => rfl)
  rw [← exactStep]
  unfold total defect
  simp only [sum_sub_distrib]
  ring

/-- Exact finite-time identity starting from the zero injected tracer IC
in every cell and pool (native formation carbon is excluded). -/
theorem finite_budget (horizon : ℕ) (empty : ∀ c i, m.amount 0 c i = 0) :
    total (m.amount horizon) - ∑ n ∈ range horizon, m.netInput n =
        ∑ n ∈ range horizon, total (m.defect n) := by
  induction horizon with
  | zero => simp [total, empty]
  | succ n ih =>
    rw [m.step_identity, sum_range_succ, sum_range_succ]
    linarith

/-- Local absolute residual bounds imply a finite-horizon discrepancy
bound on *total retained carbon* relative to cumulative net input. -/
theorem finite_discrepancy (horizon : ℕ) (empty : ∀ c i, m.amount 0 c i = 0)
    (tolerance : ℕ → Cell → Fin 4 → ℚ)
    (measured : ∀ n < horizon, ∀ c i, |m.defect n c i| ≤ tolerance n c i) :
    |total (m.amount horizon) - ∑ n ∈ range horizon, m.netInput n| ≤
        ∑ n ∈ range horizon, total (tolerance n) := by
  rw [m.finite_budget horizon empty]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
  unfold total
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => measured n (mem_range.mp hn) c i)

/-- In the paper's homogeneous 10 m slice, pump the printed 31,526 tonnes
per year for 100 years, then shut in. With a time grid split at shut-in,
this bounds the discrepancy between retained plus exported tracer and
the nominal injected amount for any number of subsequent time steps. -/
theorem mt_simon_shutin_discrepancy (pump shut : ℕ)
    (empty : ∀ c i, m.amount 0 c i = 0)
    (years : ∑ n ∈ range pump, m.stepYears n = 100)
    (pumping : ∀ n < pump, total (m.inlet n) = 31526)
    (closed : ∀ k < shut, total (m.inlet (pump + k)) = 0)
    (tolerance : ℕ → Cell → Fin 4 → ℚ)
    (measured : ∀ n < pump + shut, ∀ c i, |m.defect n c i| ≤ tolerance n c i) :
    |total (m.amount (pump + shut)) +
      (∑ n ∈ range (pump + shut), m.stepYears n * total (m.outlet n)) - 3152600| ≤
        ∑ n ∈ range (pump + shut), total (tolerance n) := by
  have injected : ∑ n ∈ range (pump + shut), m.stepYears n * total (m.inlet n) = 3152600 := by
    rw [sum_range_add]
    have on : (∑ n ∈ range pump, m.stepYears n * total (m.inlet n)) =
        ∑ n ∈ range pump, m.stepYears n * 31526 := by
      apply sum_congr rfl
      intro n hn
      rw [pumping n (mem_range.mp hn)]
    have off : (∑ k ∈ range shut, m.stepYears (pump + k) * total (m.inlet (pump + k))) = 0 := by
      apply sum_eq_zero
      intro k hk
      rw [closed k (mem_range.mp hk), mul_zero]
    rw [on, off, ← sum_mul, years]
    norm_num
  have bound := m.finite_discrepancy (pump + shut) empty tolerance measured
  simp only [netInput, mul_sub, sum_sub_distrib, injected] at bound
  convert bound using 2
  ring

/-- Compare a rational mesh budget (for example
`mt_simon_shutin_discrepancy`) with a real-valued continuum budget at the
same physical time. The discrepancy of the time-integrated outlet fluxes
must also be enclosed. Local algebraic residuals alone cannot control it. -/
theorem retained_error_against_continuum {retained exported residualLimit : ℚ}
    {referenceMass referenceExport fluxError : ℝ}
    (meshBudget : |retained + exported - 3152600| ≤ residualLimit)
    (continuumBudget : referenceMass + referenceExport = 3152600)
    (outletEnclosure : |(exported : ℝ) - referenceExport| ≤ fluxError) :
    |(retained : ℝ) - referenceMass| ≤ (residualLimit : ℝ) + fluxError := by
  have realBudget : |(retained : ℝ) + exported - 3152600| ≤ (residualLimit : ℝ) := by
    exact_mod_cast meshBudget
  obtain ⟨loBudget, hiBudget⟩ := abs_le.mp realBudget
  obtain ⟨loFlux, hiFlux⟩ := abs_le.mp outletEnclosure
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def elapsed (n : ℕ) : ℝ := ((∑ k ∈ range n, m.stepYears k : ℚ) : ℝ)

noncomputable def fieldExport (field : MtSimonCarbonBudget.Layer) (t : ℝ) : ℝ :=
  (∫ u in (0 : ℝ)..100, field.advectiveOut u) + ∫ u in (100 : ℝ)..t, field.advectiveOut u

/-- Comparison at the same terminal time, starting with local continuum laws and
recorded mesh updates. The measured outlet enclosure must use the same external
faces, spatial support, units and injected label as the field flux integral. -/
theorem retained_mass_from_field_and_mesh (field : MtSimonCarbonBudget.Layer) (pump shut : ℕ)
    (initialField : ∀ i r, r ∈ Set.uIcc field.wellRadius 10000 → field.density i 0 r = 0)
    (injection : field.Window 0 100 31526) (shutin : field.Window 100 (m.elapsed (pump + shut)) 0)
    (initialMesh : ∀ c i, m.amount 0 c i = 0)
    (years : ∑ n ∈ range pump, m.stepYears n = 100)
    (pumping : ∀ n < pump, total (m.inlet n) = 31526)
    (closed : ∀ k < shut, total (m.inlet (pump + k)) = 0)
    (tolerance : ℕ → Cell → Fin 4 → ℚ)
    (measured : ∀ n < pump + shut, ∀ c i, |m.defect n c i| ≤ tolerance n c i)
    (fluxError : ℝ)
    (outlet : |((∑ n ∈ range (pump + shut), m.stepYears n * total (m.outlet n) : ℚ) : ℝ) -
        fieldExport field (m.elapsed (pump + shut))| ≤ fluxError) :
    |(total (m.amount (pump + shut)) : ℝ) - field.inventory (m.elapsed (pump + shut))| ≤
        ((∑ n ∈ range (pump + shut), total (tolerance n) : ℚ) : ℝ) + fluxError := by
  apply retained_error_against_continuum
    (m.mt_simon_shutin_discrepancy pump shut initialMesh years pumping closed tolerance measured) _ outlet
  simpa only [fieldExport, ← add_assoc] using
    MtSimonCarbonBudget.Layer.retained_after_shutin initialField injection shutin

/-- Retained mass in a set of whole mesh cells. Cells straddling a radius
need a conservative geometric inclusion rule or separate subcell enclosures. -/
def regional (region : Finset Cell) (n : ℕ) : ℚ := ∑ i, ∑ c ∈ region, m.amount n c i

/-- An independent bound on outside mass, together with its nonnegativity,
turns the time-integrated budget into an enclosure for mass inside a chosen
radius. This is an amount bound, not a bound on the farthest nonzero cell. -/
theorem regional_discrepancy (horizon : ℕ) (empty : ∀ c i, m.amount 0 c i = 0)
    (tolerance : ℕ → Cell → Fin 4 → ℚ)
    (measured : ∀ n < horizon, ∀ c i, |m.defect n c i| ≤ tolerance n c i)
    (region : Finset Cell) (outsideLimit : ℚ)
    (nonnegative : ∀ c i, 0 ≤ m.amount horizon c i)
    (tailBound : m.regional (univ \ region) horizon ≤ outsideLimit) :
    |m.regional region horizon - ∑ n ∈ range horizon, m.netInput n| ≤
        (∑ n ∈ range horizon, total (tolerance n)) + outsideLimit := by
  have split : m.regional region horizon + m.regional (univ \ region) horizon =
      total (m.amount horizon) := by
    unfold regional total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [add_comm, sum_sdiff (subset_univ region)]
  have tailNonneg : 0 ≤ m.regional (univ \ region) horizon :=
    sum_nonneg fun i _ => sum_nonneg fun c _ => nonnegative c i
  obtain ⟨lo, hi⟩ := abs_le.mp (m.finite_discrepancy horizon empty tolerance measured)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype Edge] in
/-- For a detector threshold in *extensive carbon amount per cell*,
a certified outside total strictly below that threshold rules out any
above-threshold cell outside the region. Converting from a gas saturation
threshold additionally needs cell pore volume, gas density and composition. -/
theorem threshold_cells_inside (horizon : ℕ) (region : Finset Cell) (threshold : ℚ)
    (nonnegative : ∀ c i, 0 ≤ m.amount horizon c i)
    (tailSmall : m.regional (univ \ region) horizon < threshold) {c : Cell}
    (detected : threshold ≤ ∑ i, m.amount horizon c i) : c ∈ region := by
  by_contra outside
  have hc : c ∈ univ \ region := mem_sdiff.mpr ⟨mem_univ _, outside⟩
  have h : (∑ i, m.amount horizon c i) ≤ m.regional (univ \ region) horizon :=
    sum_le_sum fun i _ => single_le_sum (fun x _ => nonnegative x i) hc
  linarith

end Run

#print axioms Run.step_identity
#print axioms Run.finite_budget
#print axioms Run.finite_discrepancy
#print axioms Run.mt_simon_shutin_discrepancy
#print axioms Run.retained_error_against_continuum
#print axioms Run.retained_mass_from_field_and_mesh
#print axioms Run.regional_discrepancy
#print axioms Run.threshold_cells_inside

end GeoLean.Geochemistry.InjectedCarbonMeshBudget

namespace GeoLean.Geochemistry.InjectedCarbonMeshBudget.Run

variable {Cell Edge Reaction : Type} [Fintype Cell] [Fintype Reaction] [DecidableEq Cell]
  (m : GeoLean.Geochemistry.InjectedCarbonMeshBudget.Run Cell Edge Reaction)

/-- A saturation contour requires a lower bound on mass per unit gas
saturation at the resolved cell. It combines bulk volume, porosity, gas
density and the fraction of the gas attributable to the injected label.
Allow an absolute saturation observation error before thresholding. -/
theorem gas_contour_inside (n : ℕ) (inside : Finset Cell) (lower cutoff error : ℚ)
    (nonnegative : ∀ c i, 0 ≤ m.amount n c i)
    (tail : m.regional (Finset.univ \ inside) n < lower*(cutoff-error))
    (positive : 0 ≤ lower) (valid : error ≤ cutoff)
    (c : Cell) (factor saturation observed : ℚ)
    (conversion : lower ≤ factor)
    (phase : m.amount n c 0 = factor*saturation)
    (measured : |observed - saturation| ≤ error) (seen : cutoff ≤ observed) : c ∈ inside := by
  have sat : cutoff-error ≤ saturation := by linarith [(abs_le.mp measured).2]
  apply m.threshold_cells_inside n inside _ nonnegative tail
  calc
    lower*(cutoff-error) ≤ factor*saturation :=
      mul_le_mul conversion sat (by linarith) (positive.trans conversion)
    _ = m.amount n c 0 := phase.symm
    _ ≤ ∑ i, m.amount n c i := Finset.single_le_sum
      (fun i _ => nonnegative c i) (Finset.mem_univ _)

/-- A spatially uniform cylindrical approximation with fixed retained
mass per area, zero initial label and no export. If the two printed
central radii are treated as exact, no single positive constant can
satisfy both injection balances. -/
theorem constant_storage_test (massPerRadiusSquared : ℚ)
    (ten : massPerRadiusSquared * 700^2 = 31526 * 10)
    (hundred : massPerRadiusSquared * 2200^2 = 31526 * 100) : False := by
  linarith

end GeoLean.Geochemistry.InjectedCarbonMeshBudget.Run

namespace GeoLean.Geochemistry.InjectedCarbonMeshBudget.Run

/-- Table 1 read literally with the water saturation in the denominator.
On the entire interval above the pole, including the initial condition,
the printed Corey relative permeability is negative. -/
theorem literal_corey_negative (s : ℚ) (above : 0.35 < s) :
    let u := (s - 0.3) / (s - 0.3 - 0.05)
    (1-u)^2 * (1-u^2) < 0 := by
  intro u
  have h : 1 < u := (lt_div_iff₀ (by linarith : 0 < s - 0.3 - 0.05)).mpr (by linarith)
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)) (by nlinarith)

/-- Fig. A1. Use mol and kilograms of solvent. Nonnegative export and
storage outside the observed annulus can only increase the required other
input. All source terms include pre-existing tracer or boundary supply. -/
theorem bromide_deficit (annulus injected other storedOutside exported : ℚ)
    (balance : annulus + storedOutside + exported = injected + other)
    (s : 0 ≤ storedOutside) (e : 0 ≤ exported)
    (plateau : 3.14 * 10 * (1700^2-100^2) * 0.10 * 0.8 * 800 * 0.0008 ≤ annulus)
    (schedule : injected ≤ 0.5 * 366 * 86400 * 100 * 0.0011) :
    2890886.4 ≤ other := by
  linarith

/-- Day 95 at one radius. A single pressure change in MPa used for both
depths cannot have error below half the separation on both measurements. -/
theorem pressure_transfer_floor (p upper lower separation : ℚ)
    (measured : separation ≤ upper - lower) :
    separation / 2 ≤ max |p - upper| |p - lower| := by
  by_contra! bad
  obtain ⟨a,b⟩ := max_lt_iff.mp bad
  linarith [(abs_lt.mp a).1, (abs_lt.mp b).2]

end GeoLean.Geochemistry.InjectedCarbonMeshBudget.Run
