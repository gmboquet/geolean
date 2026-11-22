import GeoLean.Scientific.UnitFEMMean
import GeoLean.Scientific.UnitScaleSource
import GeoLean.Scientific.TypedFEMSource

namespace GeoLean.Scientific.UnitFEMMeanSource
open GeoLean.Wire GeoLean.Wire.Fields

def bounds? (bits : Nat) (value : Value) : Option UnitFEMMean.Bounds := do
  let f ← object? ["lower","upper"] value
  some ⟨← rational? (min bits 256) (← field? f "lower"),← rational? (min bits 256) (← field? f "upper")⟩

def claim? (bits d : Nat) (value : Value) : Option UnitFEMMean.Claim := do
  let f ← object? ["format","base","units","energy_scale","output_scale","energy_radius","output_radius","total_radius"] value
  literal? "scicert-fem-unit-mean-claim/0.1" (← field? f "format")
  some ⟨← TypedFEMSource.mean? bits d (← field? f "base"),
    ← TypedFEMSource.exponents? bits (← field? f "units"),
    ← bounds? bits (← field? f "energy_scale"),← bounds? bits (← field? f "output_scale"),
    ← rational? bits (← field? f "energy_radius"),← rational? bits (← field? f "output_radius"),
    ← rational? bits (← field? f "total_radius")⟩

set_option maxHeartbeats 1500000 in
/-- Both scale branches use the original units paired with the exact typed base claim. -/
theorem claim_units_source {bits rank input result} (accepted : claim? bits rank input = some result) :
    ∃ fields originalBase originalUnits,
      object? ["format", "base", "units", "energy_scale", "output_scale", "energy_radius",
        "output_radius", "total_radius"] input = some fields ∧
      field? fields "base" = some originalBase ∧
      TypedFEMSource.mean? bits rank originalBase = some result.base ∧
      field? fields "units" = some originalUnits ∧
      DimensionSource.ExactExponents bits originalUnits result.units ∧
      result.energy.bases = result.units ∧ result.output.bases = result.units := by
  unfold claim? at accepted
  obtain ⟨fields, readFields, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨originalBase, readBase, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨base, checkedBase, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨originalUnits, readUnits, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨units, checkedUnits, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, produced⟩ := Option.bind_eq_some_iff.mp remaining
  cases produced
  exact ⟨fields, originalBase, originalUnits, readFields, readBase, checkedBase, readUnits,
    DimensionSource.exponents_exact.mp checkedUnits, rfl, rfl⟩


def dimension? (value : Value) : Option Nat := do
  let f ← object? ["format","base","units","energy_scale","output_scale","energy_radius","output_radius","total_radius"] value
  TypedFEMSource.meanDimension? (← field? f "base")

#print axioms claim_units_source

end GeoLean.Scientific.UnitFEMMeanSource
