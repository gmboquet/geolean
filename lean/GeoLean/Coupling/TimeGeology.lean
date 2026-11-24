import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

/-! The exact dated transfer of one fitted geological history cell into a
present receiver. The typed inputs encode a selected affine chronology and
separately selected modern extrapolation law. The model keeps both dates and
every material quantity on the same calibration/deposition coordinate. -/
namespace GeoLean.Coupling.TimeGeology

abbrev Point := ℚ × ℚ
abbrev Field := Point →ᵃ[ℚ] ℚ
abbrev Materials := ℚ × ℚ × ℚ
abbrev Snapshot := Point × (ℚ × ℚ) × (ℚ × ℚ) × Materials × Materials

set_option synthInstance.maxSize 256 in
private def snapshotDecidableEq : DecidableEq Snapshot := inferInstance

/-- Opening amount and dated historical and modern rates for one quantity. -/
structure QuantityLaw where
  opening : ℚ
  historicalRate : ℚ
  modernRate : ℚ

def QuantityLaw.historical (law : QuantityLaw) (duration : Field) : Field :=
  AffineMap.const ℚ Point law.opening + law.historicalRate • duration

def QuantityLaw.present (law : QuantityLaw) (duration continuation : Field) : Field :=
  law.historical duration + law.modernRate • continuation

/-- With law, older age, and reference fixed, changing only the younger BP1950
date changes the modern amount by the rate difference times the signed change.
This holds separately for burial, retained carbon, and dry sediment. -/
theorem QuantityLaw.modern_change (law : QuantityLaw)
    (older younger changed : Field) (reference : ℚ) (point : Point) :
    law.present (older - changed) (changed - AffineMap.const ℚ Point reference) point -
        law.present (older - younger) (younger - AffineMap.const ℚ Point reference) point =
      (law.modernRate - law.historicalRate) * (changed point - younger point) := by
  simp [QuantityLaw.present, QuantityLaw.historical]
  ring

structure Model where
  older : Field
  younger : Field
  referenceAge : ℚ
  burial : QuantityLaw
  carbon : QuantityLaw
  drySediment : QuantityLaw

def Model.duration (model : Model) : Field := model.older - model.younger

def Model.continuation (model : Model) : Field :=
  model.younger - AffineMap.const ℚ Point model.referenceAge

def Model.inherited (model : Model) : Point →ᵃ[ℚ] Materials :=
  (model.burial.historical model.duration).prod
    ((model.carbon.historical model.duration).prod (model.drySediment.historical model.duration))

def Model.present (model : Model) : Point →ᵃ[ℚ] Materials :=
  (model.burial.present model.duration model.continuation).prod
    ((model.carbon.present model.duration model.continuation).prod
      (model.drySediment.present model.duration model.continuation))

/-- The receiver retains both independent coordinates and all dependent fields
in the same image. Coordinates of distinct histories or cells cannot be mixed
by this operation. -/
def Model.project (model : Model) : Point →ᵃ[ℚ] Snapshot :=
  (AffineMap.id ℚ Point).prod ((model.older.prod model.younger).prod
    ((model.duration.prod model.continuation).prod (model.inherited.prod model.present)))

def Model.nonnegativeFields (model : Model) : List Field :=
  [model.duration, model.continuation,
    model.burial.historical model.duration, model.carbon.historical model.duration,
    model.drySediment.historical model.duration,
    model.burial.present model.duration model.continuation,
    model.carbon.present model.duration model.continuation,
    model.drySediment.present model.duration model.continuation]

/-- The reported vertex order, every exact output and the complete dated
support must be retained. The reference is at or after 1950 CE. -/
def accepts (model : Model) (vertices : List Point) (reported : List Snapshot) : Bool :=
  !vertices.isEmpty && decide (model.referenceAge ≤ 0) &&
    vertices.all (fun point => model.nonnegativeFields.all (fun field => decide (0 ≤ field point))) &&
    (@instDecidableEqList Snapshot snapshotDecidableEq reported (vertices.map model.project)).decide

/-- The joint receiver cell is exactly the affine image of the source hull.
In particular its members have one common source coordinate. -/
theorem support_exact (model : Model) (vertices : List Point) :
    model.project '' convexHull ℚ {point | point ∈ vertices} =
      convexHull ℚ {snapshot | snapshot ∈ vertices.map model.project} := by
  rw [AffineMap.image_convexHull]
  congr 1
  ext snapshot
  simp [eq_comm]

/-- A checked receipt retains the exact ordered projected vertices, establishes
the joint convex support, and lifts every tested vertex sign to the full cell.
The result is conditional on the selected typed source and law. -/
theorem accepted_support {model : Model} {vertices : List Point} {reported : List Snapshot}
    (accepted : accepts model vertices reported = true) :
    vertices ≠ [] ∧ model.referenceAge ≤ 0 ∧
      reported = vertices.map model.project ∧
      (∀ snapshot ∈ convexHull ℚ {snapshot | snapshot ∈ reported},
        ∃ point ∈ convexHull ℚ {point | point ∈ vertices}, model.project point = snapshot) ∧
      (∀ point ∈ convexHull ℚ {point | point ∈ vertices},
        ∀ field ∈ model.nonnegativeFields, 0 ≤ field point) := by
  simp only [accepts, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at accepted
  obtain ⟨⟨⟨nonempty, reference⟩, nonnegative⟩, exactVertices⟩ := accepted
  refine ⟨nonempty, reference, exactVertices, ?_, ?_⟩
  · intro snapshot membership
    rw [exactVertices, ← support_exact] at membership
    exact membership
  · intro point membership field selected
    have subset : {point | point ∈ vertices} ⊆ field ⁻¹' Set.Ici 0 :=
      fun _ vertex => nonnegative _ vertex _ selected
    exact convexHull_min subset ((convex_Ici (𝕜 := ℚ) (0 : ℚ)).affine_preimage field) membership

end GeoLean.Coupling.TimeGeology
