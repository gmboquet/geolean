import GeoLean.Dynamics.E2EForwardPublication

/-! Continuous terminal integrals and robust physical output bounds for the
scaled forward report on the six selected originals. -/
namespace GeoLean.UQ.E2EForwardSource

open Set GeoLean.E2EReservoirProjection
open GeoLean.Dynamics.E2EForwardPublication
open GeoLean.Dynamics.FEMForcingTransfer (Registration)
open GeoLean.Dynamics.FEMReservoirSampling
  (forcedTerminal_from_diffusion physicalOutput reservoirTransfer)
open GeoLean.FEM.AnisotropicSource (Packet)

def IntegralEnclosure (model : GeoLean.E2EDiffusionMean.Model) (reg : Registration)
    (packet : Packet) (slow : Bool) (rate gain mean offset time : ℚ) (band : ℚ × ℚ) : Prop :=
  CoupledOutput model rate gain ((reservoirTransfer reg slow offset).transferReal (physicalOutput packet))
    time fun value =>
      value = (∫ elapsed in (0 : ℝ)..(time : ℝ),
        (reservoirTransfer reg slow (gain * mean + offset)).transferReal (physicalOutput packet) *
          Real.exp (-(rate : ℝ) * elapsed)) ∧
      value ∈ Icc (band.1 : ℝ) (band.2 : ℝ)

private theorem integral_enclosure {model reg packet slow rate gain mean offset time band}
    (meanHeld : GeoLean.E2EDiffusionMean.ExactMean model mean)
    (ratePositive : 0 < rate) (timeNonnegative : 0 ≤ time)
    (enclosed : CoupledOutput model rate gain
      ((reservoirTransfer reg slow offset).transferReal (physicalOutput packet)) time
      (fun value => value ∈ Icc (band.1 : ℝ) (band.2 : ℝ))) :
    IntegralEnclosure model reg packet slow rate gain mean offset time band := by
  have solution := forcedTerminal_from_diffusion (p := packet) (reg := reg) (slow := slow)
    (rate := rate) (gain := gain) (offset := offset) (time := time) meanHeld ratePositive timeNonnegative
  have integral := forcedTerminal_eq_integral reg packet slow rate (gain * mean + offset) time
    (ne_of_gt ratePositive)
  intro left right state k a first second initial lc rc sc lderiv rderiv sderiv
  exact ⟨(solution left right state k a first second initial lc rc sc lderiv rderiv sderiv).trans integral,
    enclosed left right state k a first second initial lc rc sc lderiv rderiv sderiv⟩

/-- The exact original report uses one physical FEM functional and retains
the slow and fast continuous response integral for every registered history. -/
theorem replay_certifies_continuous_integrals {limits bits pins raw bounds result}
    (accepted : replayBytes limits bits pins raw bounds = some result)
    (horizon : 0 ≤ result.forward.projection.terminalTime) :
    FromOriginal limits bits pins raw result ∧
    GeoLean.E2EDiffusionMean.ExactMean result.forward.model result.forward.projection.mean ∧
    physicalOutput result.fem.packet ∈
      Icc (result.forward.projection.continuum.1 : ℝ) (result.forward.projection.continuum.2 : ℝ) ∧
    ∀ history ∈ result.forward.reservoirs.histories,
      ∃ slow fast, (history.name, slow, fast) ∈ result.forward.projection.terminals ∧
        IntegralEnclosure result.forward.model result.registration result.fem.packet true 1 (1 / 2)
          result.forward.projection.mean history.slow result.forward.projection.terminalTime slow ∧
        IntegralEnclosure result.forward.model result.registration result.fem.packet false 2 (-1 / 4)
          result.forward.projection.mean history.fast result.forward.projection.terminalTime fast := by
  have original := replayBytes_sound accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, consequences⟩ := original
  refine ⟨replayBytes_sound accepted, consequences.exactMean, consequences.continuum, ?_⟩
  intro history member
  obtain ⟨slow, fast, row, slowBound, fastBound⟩ := consequences.terminals history member
  exact ⟨slow, fast, row, integral_enclosure consequences.exactMean (by norm_num) horizon slowBound,
    integral_enclosure consequences.exactMean (by norm_num) horizon fastBound⟩

#print axioms replay_certifies_continuous_integrals

end GeoLean.UQ.E2EForwardSource
