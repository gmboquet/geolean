import GeoLean.Numerics.VectorExplicitEulerResidual

/-!
# Comparison with an Euler step under signed additive forcing

The reference step has an integral identity splitting the frozen field at the
nominal opening, its variation along the admitted path, and the integrated
signed forcing difference. The drift premise is the usual state-Lipschitz
estimate integrated against a path speed allowance. Existence, integrability,
and agreement of the source and path supports are premises of the caller.
-/

namespace GeoLean.Numerics.ForcedExplicitEulerError

/-- The integral identity retains the forcing difference independently of the
frozen-field drift and the numerical implementation error. -/
theorem norm_forced_euler_error_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (opening closing nominal native fieldAtNominal drift forcing : E)
    (dt gain speed openingRadius forcingRadius implementationRadius : ℝ)
    (flow : closing - opening = dt • fieldAtNominal + drift + forcing)
    (openingBound : ‖opening - nominal‖ ≤ openingRadius)
    (driftBound : ‖drift‖ ≤ dt * gain * openingRadius + gain * speed * dt ^ 2 / 2)
    (forcingBound : ‖forcing‖ ≤ forcingRadius)
    (implementationBound : ‖nominal + dt • fieldAtNominal - native‖ ≤ implementationRadius) :
    ‖closing - native‖ ≤
      (1 + dt * gain) * openingRadius + gain * speed * dt ^ 2 / 2 + forcingRadius + implementationRadius := by
  have decomposition : closing - native = (opening - nominal) + drift + forcing +
      (nominal + dt • fieldAtNominal - native) := by
    calc
      closing - native = (closing - opening) + opening - native := by abel
      _ = (opening - nominal) + drift + forcing + (nominal + dt • fieldAtNominal - native) := by
        rw [flow]
        abel
  rw [decomposition]
  calc
    _ ≤ ‖(opening - nominal) + drift + forcing‖ + ‖nominal + dt • fieldAtNominal - native‖ :=
      norm_add_le _ _
    _ ≤ (‖(opening - nominal) + drift‖ + ‖forcing‖) + ‖nominal + dt • fieldAtNominal - native‖ :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ ((‖opening - nominal‖ + ‖drift‖) + ‖forcing‖) + ‖nominal + dt • fieldAtNominal - native‖ :=
      add_le_add_right (add_le_add_right (norm_add_le _ _) _) _
    _ ≤ (openingRadius + (dt * gain * openingRadius + gain * speed * dt ^ 2 / 2)) +
        forcingRadius + implementationRadius :=
      add_le_add (add_le_add (add_le_add openingBound driftBound) forcingBound) implementationBound
    _ = _ := by ring

end GeoLean.Numerics.ForcedExplicitEulerError
