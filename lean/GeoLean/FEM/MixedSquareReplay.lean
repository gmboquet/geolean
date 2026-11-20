import GeoLean.FEM.MixedSquareQoI

/-! Source-bound certification of the selected mixed two-cell FEM report.
The numerical result and the separate original request must agree on the
model, material, boundary treatment and output functional. -/
namespace GeoLean.FEM.MixedSquareReplay

open GeoLean.Wire
open GeoLean.FEM.AnisotropicSource
open GeoLean.FEM.E2ETwoCellReplay

structure Claim where
  request : Request
  row : ReducedRow
  coordinateRadius : ℚ
  discreteOutput : ℚ
  lower : ℚ
  upper : ℚ

structure Checks (bits : Nat) (report request : Value) (packet : Packet) (claim : Claim) : Prop where
  decodedReport : decodeNumerics bits report = some (packet, claim.request, claim.row.solver)
  decodedRequest : Wire.decodeRequest bits request = some claim.request
  sameModel : packet.model = claim.request.model
  sameOutput : packet.qoi = claim.request.qoi
  requestedRadius : packet.energyRadius ≤ claim.request.energyRadius
  assembled : deriveRow packet = some claim.row
  published : checkPublished bits packet claim.row claim.coordinateRadius report = some ()
  positiveDiagonal : 0 < claim.row.diagonal
  solverValid : GeoLean.General.LinearSystem.Valid claim.row.solver 0 claim.coordinateRadius
  discreteOutput : exactDiscreteQoI packet claim.row = claim.discreteOutput
  discreteEnclosed : claim.lower ≤ claim.discreteOutput ∧ claim.discreteOutput ≤ claim.upper
  finite : FiniteValid packet
  physical : E2ETwoCellBalance.Conditions packet
  gradient : MixedSquareP1.GradientConditions packet
  sameMoment : MixedSquareP1.momentResidualSquared packet = residualSquared packet
  output : MixedSquareQoI.OutputConditions packet claim.lower claim.upper

structure Enclosures (packet : Packet) (claim : Claim) : Prop where
  uniqueFree : ∃! u : ℚ, claim.row.diagonal * u = claim.row.rhs
  solver :
    (GeoLean.General.LinearSystem.Claim.mk claim.row.solver.approximation claim.coordinateRadius).denotation
  reducedOutput : exactDiscreteQoI packet claim.row = claim.discreteOutput ∧
    claim.lower ≤ claim.discreteOutput ∧ claim.discreteOutput ≤ claim.upper
  trial : MixedSquareP1.TrialMeaning packet
  residual : residualSquared packet ≤ claim.request.energyRadius ^ 2
  energy : MixedSquareP1.EnergyEnclosure packet
  continuumOutput : MixedSquareQoI.Enclosure packet claim.lower claim.upper

def FromOriginal (bits : Nat) (reportBytes requestBytes : List UInt8) (claim : Claim) : Prop :=
  ∃ report request packet,
    Grammar.ByteDocument reportBytes report ∧ Grammar.ByteDocument requestBytes request ∧
      Checks bits report request packet claim ∧ Enclosures packet claim

theorem Checks.enclosures {bits report request packet claim}
    (checked : Checks bits report request packet claim) : Enclosures packet claim := by
  have energy := MixedSquareP1.energy_enclosure packet checked.physical checked.gradient
    checked.finite checked.sameMoment
  exact {
    uniqueFree := unique_free claim.row checked.positiveDiagonal
    solver := GeoLean.General.LinearSystem.claim_sound claim.row.solver 0 claim.coordinateRadius
      checked.solverValid
    reducedOutput := ⟨checked.discreteOutput, checked.discreteEnclosed⟩
    trial := MixedSquareP1.trial_meaning packet checked.gradient
    residual := (requested_residual_bound checked.finite checked.requestedRadius).2
    energy
    continuumOutput := MixedSquareQoI.continuous_qoi_enclosure packet checked.gradient checked.finite
      energy checked.output }

theorem original_enclosures {bits reportBytes requestBytes report request packet claim}
    (reportSource : Grammar.ByteDocument reportBytes report)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (checked : Checks bits report request packet claim) :
    FromOriginal bits reportBytes requestBytes claim :=
  ⟨report, request, packet, reportSource, requestSource, checked, checked.enclosures⟩

#print axioms Checks.enclosures
#print axioms original_enclosures

end GeoLean.FEM.MixedSquareReplay
