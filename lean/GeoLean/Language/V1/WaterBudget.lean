import GeoLean.Language.V1.CompilerPipeline

/-! Exact, fixed-support water volume accounting over the canonical two-stage
language fragment. Source admission and compiler agreement are checkable with
the submitted bytes. Physical support and measurement custody are supplied
by the consumer for a field application. -/

namespace GeoLean.Language.V1.WaterBudget

open CompilerNative CompilerLinked CompilerCalls CompilerPipeline

def cubicMetre : CompilerNative.Unit := .power .metre .unsigned (ascii "3")

structure Reading where
  digits : Bytes
  unit : CompilerNative.Unit

def Reading.volume (reading : Reading) : Rat :=
  literalValue reading.digits * reading.unit.scale

structure Budget where
  opening : Reading
  inflow : Reading
  outflow : Reading

def Budget.closing (budget : Budget) : Rat :=
  budget.opening.volume + budget.inflow.volume - budget.outflow.volume

def Budget.Valid (budget : Budget) : Prop :=
  budget.opening.unit.dimension = cubicMetre.dimension ∧
  budget.inflow.unit.dimension = cubicMetre.dimension ∧
  budget.outflow.unit.dimension = cubicMetre.dimension ∧
  0 ≤ budget.opening.volume ∧ 0 ≤ budget.inflow.volume ∧ 0 ≤ budget.outflow.volume ∧
  0 ≤ budget.closing

instance (budget : Budget) : Decidable budget.Valid := by
  unfold Budget.Valid
  infer_instance

private def readingArg (reading : Reading) : Arg :=
  ⟨none, .quantity reading.digits reading.unit⟩

private def volumeFunction (name left right : String) (arithmetic : BinaryOp) : Fn :=
  let annotation : SourceAnnotation := .concrete (.quantity cubicMetre)
  ⟨ascii name, none, [⟨ascii left, annotation⟩, ⟨ascii right, annotation⟩], annotation, [],
    .binary arithmetic (.name (ascii left)) (.name (ascii right))⟩

/-- The first source function adds inflow. The second consumes the preceding
available volume and subtracts the outflow. -/
def program (sourceDigest : Bytes) (budget : Budget) : PipelineFile :=
  ⟨⟨ascii "earth.water_budget", ascii "1", sourceDigest⟩, [],
    [volumeFunction "add_inflow" "opening" "inflow" .add,
     volumeFunction "remove_outflow" "available" "outflow" .sub],
    [⟨ascii "available", ⟨ascii "add_inflow", [readingArg budget.opening, readingArg budget.inflow]⟩⟩,
     ⟨ascii "result", ⟨ascii "remove_outflow", [⟨none, .name (ascii "available")⟩, readingArg budget.outflow]⟩⟩]⟩

private def compiled (limits : Limits) (prepared : Prepared) : Outcome :=
  fromIR limits prepared.functions (prepared.stages.map Stage.lower)

def HasBalance (limits : Limits) (prepared : Prepared) (budget : Budget) : Prop :=
  let source := fromSource limits prepared
  source = compiled limits prepared ∧ source.status = .success ∧
    source.value = some (.quantity budget.closing cubicMetre.dimension)

instance (limits : Limits) (prepared : Prepared) (budget : Budget) :
    Decidable (HasBalance limits prepared budget) := by
  unfold HasBalance
  infer_instance

structure Checked (original sourceDigest : Bytes) (limits : Limits) (budget : Budget) where
  prepared : Prepared
  originalSource : (program sourceDigest budget).bytes = original
  typed : prepare [program sourceDigest budget] = some prepared
  validBudget : budget.Valid
  checkedBalance : HasBalance limits prepared budget

inductive Refusal where
  | originalSource
  | compilation
  | invalidBudget
  | balance
  deriving DecidableEq, Repr

def replay (original sourceDigest : Bytes) (limits : Limits) (budget : Budget) :
    Except Refusal (Checked original sourceDigest limits budget) := do
  let file := program sourceDigest budget
  let .isTrue exactSource := inferInstanceAs (Decidable (file.bytes = original)) | throw .originalSource
  let some ⟨prepared, typed⟩ := (prepare [file]).attach | throw .compilation
  let .isTrue validBudget := inferInstanceAs (Decidable budget.Valid) | throw .invalidBudget
  let .isTrue checkedBalance := inferInstanceAs (Decidable (HasBalance limits prepared budget)) | throw .balance
  return ⟨prepared, exactSource, typed, validBudget, checkedBalance⟩

theorem Checked.original_compiled_balance {original sourceDigest limits budget}
    (checked : Checked original sourceDigest limits budget) :
    (program sourceDigest budget).bytes = original ∧
    prepare [program sourceDigest budget] = some checked.prepared ∧
    budget.Valid ∧
    fromSource limits checked.prepared =
      fromIR limits checked.prepared.functions (checked.prepared.stages.map Stage.lower) ∧
    (fromSource limits checked.prepared).status = .success ∧
    (fromSource limits checked.prepared).value = some
      (.quantity (budget.opening.volume + budget.inflow.volume - budget.outflow.volume) cubicMetre.dimension) :=
  ⟨checked.originalSource, checked.typed, checked.validBudget, checked.checkedBalance⟩

#print axioms Checked.original_compiled_balance

end GeoLean.Language.V1.WaterBudget
