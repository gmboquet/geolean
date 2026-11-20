import GeoLean.Wire.Scientific.Guards.Discharge

namespace GeoLean.Scientific.Guards

structure GuardedBytes (bytes : List UInt8) (limits : GeoLean.Wire.Limits) where
  typed : TypedBytes bytes limits
  defined : GuardCertificate typed.request.result.term

def decodeGuardedBytes (bytes : List UInt8) (limits : GeoLean.Wire.Limits) (fuel : Nat) : Option (GuardedBytes bytes limits) := do
  let typed ← decodeTypedBytes bytes limits fuel
  let proof ← discharge typed.request.result.term
  some ⟨typed,proof.down⟩

theorem guardedBytes_source_and_safety {bytes limits} (result : GuardedBytes bytes limits) :
    GeoLean.Wire.parseBytes bytes limits = .ok result.typed.parsed ∧
    WireTerm result.typed.request.rawTerm (erase result.typed.request.result.term) ∧
    ∀ ρ : Env realModel result.typed.request.context, Safe ρ result.typed.request.result.term :=
  ⟨result.typed.original,result.typed.request.result.source,result.defined⟩

theorem guardedBytes_real_evaluation {bytes limits} (result : GuardedBytes bytes limits)
    (ρ : Env realModel result.typed.request.context) :
    evaluate ρ result.typed.request.result.term = some (denote ρ result.typed.request.result.term) :=
  (evaluate_exact _ _ _).mpr ⟨result.defined ρ,rfl⟩

#print axioms guardedBytes_source_and_safety
#print axioms guardedBytes_real_evaluation
end GeoLean.Scientific.Guards
