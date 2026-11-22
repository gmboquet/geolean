import GeoLean.Analysis

/-! Exact first-order scalar upwind transport on an equal-width periodic stencil. -/
namespace GeoLean.FEM.FiniteVolumeTransport
open scoped BigOperators

structure Parameters where
  width : ℚ
  start : ℚ
  finish : ℚ
  velocity : ℚ
  deriving DecidableEq

def Parameters.duration (parameters : Parameters) : ℚ := parameters.finish - parameters.start

def Parameters.courant (parameters : Parameters) : ℚ :=
  parameters.duration * parameters.velocity / parameters.width

def Parameters.Valid (parameters : Parameters) : Prop :=
  0 < parameters.width ∧ parameters.start < parameters.finish ∧ 0 ≤ parameters.velocity ∧
    parameters.courant ≤ 1

instance (parameters : Parameters) : Decidable parameters.Valid := by
  unfold Parameters.Valid
  infer_instance

theorem Parameters.courant_nonnegative {parameters : Parameters} (valid : parameters.Valid) :
    0 ≤ parameters.courant :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr valid.2.1.le) valid.2.2.1) valid.1.le

def Parameters.outgoing {Cell : Type*} (parameters : Parameters) (field : Cell → ℚ) (cell : Cell) : ℚ :=
  parameters.velocity * field cell

def Parameters.advance {Cell : Type*} (parameters : Parameters) (upstream : Equiv.Perm Cell)
    (field : Cell → ℚ) (cell : Cell) : ℚ :=
  (1 - parameters.courant) * field cell + parameters.courant * field (upstream cell)

theorem Parameters.local_flux_balance {Cell : Type*} {parameters : Parameters} (valid : parameters.Valid)
    (upstream : Equiv.Perm Cell) (field : Cell → ℚ) (cell : Cell) :
    parameters.width * (parameters.advance upstream field cell - field cell) =
      parameters.duration * (parameters.outgoing field (upstream cell) - parameters.outgoing field cell) := by
  unfold advance courant outgoing
  field_simp [valid.1.ne']
  ring

theorem Parameters.advance_nonnegative {Cell : Type*} {parameters : Parameters} (valid : parameters.Valid)
    (upstream : Equiv.Perm Cell) (field : Cell → ℚ) (nonnegative : ∀ cell, 0 ≤ field cell) (cell : Cell) :
    0 ≤ parameters.advance upstream field cell :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr valid.2.2.2) (nonnegative cell))
    (mul_nonneg (parameters.courant_nonnegative valid) (nonnegative (upstream cell)))

#print axioms Parameters.courant_nonnegative
#print axioms Parameters.local_flux_balance
#print axioms Parameters.advance_nonnegative

end GeoLean.FEM.FiniteVolumeTransport
