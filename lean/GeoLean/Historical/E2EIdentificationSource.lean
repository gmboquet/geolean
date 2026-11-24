import GeoLean.Historical.SharedStudyIdentification

/-! Keep the ordered confirmation support when both registered alternatives
survive, with an explicit abstention from point identification. -/
namespace GeoLean.Historical.E2EIdentificationSource

open GeoLean.Dynamics
open ForcedSharedAgeSupport (registeredDyadicCells)
open SharedAgeFitPublication (VerifiedCells)
open SharedStudyIdentification

theorem possible_histories_preserve_outer_support {ctx histories fit posterior}
    (first : possible histories.first = true) (second : possible histories.second = true) :
    decideSupport ctx histories fit posterior = ⟨[histories.first.name, histories.second.name], none⟩ := by
  simp [decideSupport, first, second]

/-- An actual compatible history has a checked age assignment in an outer
cell. When both registered histories are compatible at the physical output,
the mathematical support keeps both and carries no point warrant. -/
theorem compatible_histories_preserve_outer_support {ctx histories fit posterior}
    {partition : List (ℚ × ℚ)}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : FEMForcingTransfer.QoI ctx.packet ctx.lower ctx.upper)
    (firstCells : VerifiedCells ctx partition histories.first)
    (secondCells : VerifiedCells ctx partition histories.second)
    (first : Compatible ctx histories.first) (second : Compatible ctx histories.second) :
    decideSupport ctx histories fit posterior = ⟨[histories.first.name, histories.second.name], none⟩ :=
  possible_histories_preserve_outer_support
    (possible_sound grid fem firstCells first) (possible_sound grid fem secondCells second)

#print axioms possible_histories_preserve_outer_support
#print axioms compatible_histories_preserve_outer_support

end GeoLean.Historical.E2EIdentificationSource
