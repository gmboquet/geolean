import GeoLean.RecordedRun

open scoped BigOperators

namespace GeoLeanExamples.RecordedRun

def entry : GeoLean.RecordedRun.Entry := ⟨0,false,0,0,false,0,0⟩
def blocks (_ : Fin 1) : GeoLean.RecordedRun.Block := ⟨1,entry⟩

lemma count : (∑ i : Fin 1, (blocks i).count) = 1 := by decide +kernel
lemma valid : ∀ i : Fin 1, GeoLean.RecordedRun.Valid 1 0 1 0 (blocks i).entry := by
  intro i
  simp [GeoLean.RecordedRun.Valid,blocks,entry,GeoLean.Bernoulli.output]

noncomputable def trace : GeoLean.Procedure.Trace 1 1 ((0:ℚ):ℝ) :=
  GeoLean.RecordedRun.trace blocks count 1 0 1 0 valid
noncomputable def data : Fin 1 → Bool := GeoLean.RecordedRun.observed blocks count

/-- A correct arithmetic report can still miss a fixed model mean. -/
lemma endpoints : GeoLean.Procedure.intervalLower trace 0 (1/10) data = -(1/10:ℝ) ∧
    GeoLean.Procedure.intervalUpper trace 1 (1/10) data = (1/10:ℝ) := by
  have h := GeoLean.RecordedRun.report_interval blocks count 1 0 1 0 (1/10) valid
  constructor
  · simpa [blocks,entry,trace,data] using h.1
  · simpa [blocks,entry,trace,data] using h.2

end GeoLeanExamples.RecordedRun
