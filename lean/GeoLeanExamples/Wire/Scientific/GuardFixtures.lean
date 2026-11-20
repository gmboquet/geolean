import GeoLean.Wire.Scientific.Guards.Requests

namespace GeoLean.Scientific.Guards
set_option maxRecDepth 10000

def quantityBinder : Binder := ⟨.quantity dimensionless,[]⟩
def openQuantity : Term [quantityBinder] (.quantity dimensionless) := .var (.zero quantityBinder [])
def one : Term [] (.quantity dimensionless) := .literal 1 dimensionless
def zero : Term [] (.quantity dimensionless) := .literal 0 dimensionless
def bad : Term [] (.quantity dimensionless) := .div one zero dimensionless rfl

theorem literal_guard_discharged : (discharge one).isSome = true := by decide
theorem variable_without_division_is_defined : (discharge openQuantity).isSome = true := by decide
theorem closed_nonzero_division_guard_discharged : (discharge (.div one one dimensionless rfl)).isSome = true := by decide
theorem closed_zero_division_not_discharged : (discharge bad).isNone = true := by decide
theorem variable_denominator_stays_open : (discharge (.div openQuantity openQuantity dimensionless rfl)).isNone = true := by decide
theorem dead_branch_division_not_discharged : (discharge (.ite (.boolean false) bad one)).isNone = true := by decide
theorem context_constant_denominator_is_discharged :
    (discharge (.div openQuantity (.literal 1 dimensionless) dimensionless rfl)).isSome = true := by decide
theorem division_by_zero_has_no_guard_certificate : ¬ GuardCertificate bad := by
  intro cert
  have falseGuard := cert (emptyEnv realModel)
  simpa [GuardCertificate,bad,Safe,denote,zero,realModel] using falseGuard.2.2

#print axioms literal_guard_discharged
#print axioms variable_without_division_is_defined
#print axioms closed_nonzero_division_guard_discharged
#print axioms closed_zero_division_not_discharged
#print axioms variable_denominator_stays_open
#print axioms dead_branch_division_not_discharged
#print axioms context_constant_denominator_is_discharged
#print axioms division_by_zero_has_no_guard_certificate
end GeoLean.Scientific.Guards
