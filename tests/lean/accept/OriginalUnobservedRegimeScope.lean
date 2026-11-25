import GeoLean.Validation.DiscrepancyTransferSource

namespace GeoLean.OriginalUnobservedRegimeScope

open GeoLean.Validation
open DiscrepancyWarrants (Warrant requiredKind)

/-- An unobserved target regime must have its own warrant for the exact
  candidate, physical quantity, transition and adopted error radius. -/
theorem unobserved_regime_requires_its_original_warrant {originals pins approved limits bits}
    (checked : DiscrepancyTransferSource.Certificate originals pins approved limits bits)
    (unobserved : checked.report.val.result.regime = .unobserved) :
    ∃ warrant : Warrant, approved.bundle.atChannel .regime = some warrant ∧
      warrant.kind = .unobservedRegime ∧ warrant.candidate = approved.candidate ∧
      warrant.quantity = approved.quantity ∧ warrant.sourceScope = approved.plan.stage .rescaled ∧
      warrant.targetScope = approved.target ∧ warrant.radius = approved.budget.regime := by
  rw [checked.exact_report] at unobserved
  change approved.plan.regimeStatus = .unobserved at unobserved
  have required : requiredKind approved.plan .regime = some .unobservedRegime := by
    rw [requiredKind, unobserved]
  exact checked.mathematical.required_warrant required

#print axioms unobserved_regime_requires_its_original_warrant

end GeoLean.OriginalUnobservedRegimeScope
