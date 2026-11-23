import GeoLean.UQ.PartitionedDualIntegrable
import GeoLean.UQ.ForwardExecution

/-! Transport a global continuous bound to the actual physical output of a
selected model on the same draw. The separate radii are application premises. -/
namespace GeoLean.UQ.FamilyHistoryTransport

open GeoLean.UQ.PartitionedDualDomain (Parameters)
open GeoLean.UQ.PartitionedDualBound (Profile objective)
open GeoLean.UQ.PartitionedDualIntegrable (AllMomentLawsUpper all_moment_laws objective_integrable)
open GeoLean.UQ.RobustSource (affineReal)
open MeasureTheory
open scoped BigOperators

structure Budget where
  forcing : ℚ
  boundary : ℚ
  discrepancy : ℚ
  coupling : ℚ
  solver : ℚ
  approximation : ℚ
  deriving DecidableEq

def Budget.radii (budget : Budget) : Fin 6 → ℚ :=
  ![budget.forcing, budget.boundary, budget.discrepancy, budget.coupling, budget.solver, budget.approximation]

def Budget.total (budget : Budget) : ℚ := ∑ stage : Fin 6, budget.radii stage

def Budget.upper (budget : Budget) (profile : Profile) : ℚ := profile.dualUpper + budget.total

def Budget.Valid (budget : Budget) (profile : Profile) : Prop :=
  (∀ stage : Fin 6, 0 ≤ budget.radii stage) ∧ budget.approximation = profile.numericalRadius

instance (budget : Budget) (profile : Profile) : Decidable (budget.Valid profile) := by
  unfold Budget.Valid
  infer_instance

theorem Budget.total_uses_each_radius_once (budget : Budget) :
    budget.total = budget.forcing + budget.boundary + budget.discrepancy +
      budget.coupling + budget.solver + budget.approximation := by
  simp [Budget.total, Budget.radii, Fin.sum_univ_six]

theorem Budget.upper_uses_model_radius_once {budget : Budget} {profile : Profile} (valid : budget.Valid profile) :
    budget.upper profile = profile.reportedUpper + budget.forcing + budget.boundary + budget.discrepancy +
      budget.coupling + budget.solver := by
  rw [Budget.upper, Budget.total_uses_each_radius_once, valid.2, Profile.reportedUpper]
  ring

structure Path (profile : Profile) (budget : Budget) (law : Measure (Parameters profile.partition))
    (trace : Fin 7 → Parameters profile.partition → ℝ) : Prop where
  exact_reference : trace 0 = objective profile.partition
  final_integrable : Integrable (trace 6) law
  increments : ∀ᵐ point ∂law,
    ∀ stage : Fin 6, |trace stage.succ point - trace stage.castSucc point| ≤ (budget.radii stage : ℝ)

theorem Path.actual_error {profile : Profile} {budget : Budget} {law : Measure (Parameters profile.partition)}
    {trace : Fin 7 → Parameters profile.partition → ℝ} (witnessed : Path profile budget law trace) :
    ∀ᵐ point ∂law, |trace 6 point - objective profile.partition point| ≤ (budget.total : ℝ) := by
  filter_upwards [witnessed.increments] with point localBounds
  have exact := ForwardExecution.six_increment_error budget.radii (fun stage => trace stage point) localBounds
  simpa only [witnessed.exact_reference, Budget.total, Rat.cast_sum] using exact

theorem Path.physical_expectation {profile : Profile} {budget : Budget}
    {law : Measure (Parameters profile.partition)} [IsProbabilityMeasure law]
    {trace : Fin 7 → Parameters profile.partition → ℝ} (witnessed : Path profile budget law trace)
    (bound : AllMomentLawsUpper profile (profile.dualUpper : ℝ))
    (moment : (∫ point, affineReal profile.moment point.val ∂law) = (profile.target : ℝ)) :
    (∫ point, trace 6 point ∂law) ≤ (budget.upper profile : ℝ) := by
  have reference := objective_integrable profile.partition law
  have error : Integrable (fun _ : Parameters profile.partition => (budget.total : ℝ)) law := integrable_const _
  have pointwise : trace 6 ≤ᵐ[law] fun point => objective profile.partition point + (budget.total : ℝ) := by
    filter_upwards [witnessed.actual_error] with point deviation
    have oneSide := (le_abs_self _).trans deviation
    change trace 6 point ≤ objective profile.partition point + (budget.total : ℝ)
    linarith only [oneSide]
  calc
    (∫ point, trace 6 point ∂law) ≤ ∫ point, objective profile.partition point + (budget.total : ℝ) ∂law :=
      integral_mono_ae witnessed.final_integrable (reference.add error) pointwise
    _ = (∫ point, objective profile.partition point ∂law) + (budget.total : ℝ) := by
      rw [integral_add reference error]
      simp
    _ ≤ (budget.upper profile : ℝ) := by
      rw [Budget.upper, Rat.cast_add]
      exact add_le_add_right (bound law moment) _

theorem physical_global_upper {profile : Profile} {budget : Budget}
    {law : Measure (Parameters profile.partition)} [IsProbabilityMeasure law]
    {trace : Fin 7 → Parameters profile.partition → ℝ} (valid : profile.Valid)
    (witnessed : Path profile budget law trace)
    (moment : (∫ point, affineReal profile.moment point.val ∂law) = (profile.target : ℝ)) :
    (∫ point, trace 6 point ∂law) ≤ (budget.upper profile : ℝ) :=
  witnessed.physical_expectation (all_moment_laws (Profile.global_upper valid)) moment

#print axioms Budget.total_uses_each_radius_once
#print axioms Budget.upper_uses_model_radius_once
#print axioms Path.actual_error
#print axioms physical_global_upper

end GeoLean.UQ.FamilyHistoryTransport
