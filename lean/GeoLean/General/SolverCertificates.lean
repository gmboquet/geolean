import GeoLean.MatrixBounds

/-! Source-indexed solver certificates use the original operator.  A residualUpper
is useful only together with a stabilityLower witness; all other error channels
remain explicit in the certificate rather than disappearing into a convergence
flag. -/
namespace GeoLean.General

open scoped BigOperators

inductive ErrorChannel where
  | data | algebraic | roundoff | quadrature | geometry | boundary | reconstruction
  deriving DecidableEq

inductive ChannelStatus where
  | bound (radius : ℝ) (nonnegative : 0 ≤ radius)
  | unresolved

structure SolverCertificate (ι : Type*) [Fintype ι] [DecidableEq ι] where
  operator : ι → ι → ℝ
  rhs : ι → ℝ
  candidate : ι → ℝ
  stabilityLower : ℝ
  residualUpper : ℝ
  stabilityLower_positive : 0 < stabilityLower
  residualUpper_nonnegative : 0 ≤ residualUpper
  symmetric : ∀ i j, operator i j = operator j i
  dominant : ∀ i, stabilityLower + ∑ j, |GeoLean.MatrixBounds.off operator i j| ≤ operator i i
  residualUpper_witness : GeoLean.MatrixBounds.squareNorm
    (fun i ↦ rhs i - GeoLean.MatrixBounds.applyMatrix operator candidate i) ≤ residualUpper ^ 2
  channels : ErrorChannel → ChannelStatus

/-- The coordinate bound is derived for every solution of the original system;
the producer's candidate and preconditioner play no semantic role. -/
theorem coordinate_enclosure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) (solution : ι → ℝ)
    (exact : GeoLean.MatrixBounds.applyMatrix certificate.operator solution = certificate.rhs)
    (coordinate : ι) :
    |solution coordinate - certificate.candidate coordinate| ≤
      certificate.residualUpper / certificate.stabilityLower :=
  GeoLean.MatrixBounds.coordinate_error certificate.operator certificate.stabilityLower
    certificate.residualUpper certificate.stabilityLower_positive
    certificate.residualUpper_nonnegative certificate.symmetric certificate.dominant
    solution certificate.candidate certificate.rhs exact certificate.residualUpper_witness coordinate

/-- Existence and uniqueness are obtained from the same original-operator
stabilityLower witness, not from an accepted solver status. -/
theorem unique_original_solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) :
    ∃! solution, GeoLean.MatrixBounds.applyMatrix certificate.operator solution = certificate.rhs :=
  GeoLean.MatrixBounds.unique_solution certificate.operator certificate.stabilityLower
    certificate.stabilityLower_positive certificate.symmetric certificate.dominant certificate.rhs

def channelsResolved {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) : Prop :=
  ∀ channel, ∃ radius proof, certificate.channels channel = .bound radius proof

theorem unresolved_channel_prevents_total_resolution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (certificate : SolverCertificate ι) (channel : ErrorChannel)
    (open_channel : certificate.channels channel = .unresolved) :
    ¬ channelsResolved certificate := by
  intro resolved
  obtain ⟨radius, proof, bound⟩ := resolved channel
  rw [open_channel] at bound
  contradiction

/-- A channel contributes a radius only when its actual signed difference is covered. -/
inductive SolverErrorEvidence (difference : ℝ) where
  | bounded (radius : ℝ) (covers : |difference| ≤ radius)
  | exactZero (zero : difference = 0)
  | unresolved

def SolverErrorEvidence.allowance {difference : ℝ} :
    SolverErrorEvidence difference → Option {radius : ℝ // |difference| ≤ radius}
  | .bounded radius covers => some ⟨radius, covers⟩
  | .exactZero zero => some ⟨0, by simp [zero]⟩
  | .unresolved => none

theorem SolverErrorEvidence.allowance_missing_iff {difference : ℝ}
    (evidence : SolverErrorEvidence difference) :
    evidence.allowance = none ↔ evidence = .unresolved := by
  cases evidence <;> simp [allowance]

theorem SolverErrorEvidence.zeroAllowance_sound {difference : ℝ}
    (allowance : {radius : ℝ // |difference| ≤ radius}) (isZero : allowance.val = 0) :
    difference = 0 := by
  have covered := allowance.property
  rw [isZero] at covered
  exact abs_eq_zero.mp (le_antisymm covered (abs_nonneg difference))

#print axioms coordinate_enclosure
#print axioms unique_original_solution
#print axioms unresolved_channel_prevents_total_resolution
#print axioms SolverErrorEvidence.allowance_missing_iff
#print axioms SolverErrorEvidence.zeroAllowance_sound

end GeoLean.General
