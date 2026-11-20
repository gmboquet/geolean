import GeoLean.Dynamics.FEMReservoirSampling

namespace GeoLean.Dynamics.E2EForwardPublication
open GeoLean.Wire GeoLean.Wire.Fields
open FEMForcingTransfer (Registration)
open FEMReservoirSampling (checkRegistrationRoster terminalBand)

structure Custody where
  diffusionModel : String
  reservoirModel : String
  registration : String
  packet : String
  samplingModel : String

structure Projection where
  mean : ℚ
  terminalTime : ℚ
  continuum : ℚ × ℚ
  derivativeShift : ℚ × ℚ
  terminals : List (String × (ℚ × ℚ) × (ℚ × ℚ))
  deriving DecidableEq, Repr

private def identity? (value : Value) : Option String := do
  let .object root := value | none
  let .object identity ← field? root "identity" | none
  let .string digest ← field? identity "digest" | none
  return digest

private def band? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower","upper"] value
  let lower ← rational? bits (← field? fields "lower")
  let upper ← rational? bits (← field? fields "upper")
  guard (lower ≤ upper)
  return (lower,upper)

/-- Recover the published forward quantities and check them against the
original models and the FEM forcing registration. Digests are explicit
custody inputs, while the model equations and bounds are decoded here. -/
def checkPublished (bits : Nat) (custody : Custody) (source execution : Value)
    (reg : Registration) (lo hi : ℚ) (publication : Value) : Option Projection := do
  checkRegistrationRoster custody.registration source
  checkRegistrationRoster custody.registration execution
  let model ← E2EDiffusionMean.decodeProtocolModel source
  let executionModel ← E2EDiffusionMean.decodeProtocolModel execution
  let reservoirs ← E2EReservoirProjection.decodeReservoirs source
  let executionReservoirs ← E2EReservoirProjection.decodeReservoirs execution
  guard (model = executionModel ∧ reservoirs = executionReservoirs)
  let names := reservoirs.histories.map E2EReservoirProjection.History.name
  guard (names.Nodup ∧ !names.isEmpty)
  let root ← object? ["format","protocol_digest","history_order","diffusion","reservoirs",
    "bound_semantics","observations_used_in_projection"] publication
  literal? "scicert-e2e-registered-fem-forward-uq/1" (← field? root "format")
  literal? (← identity? execution) (← field? root "protocol_digest")
  literal? "HISTORY_WISE_OUTER_ENCLOSURE_AT_SHARED_FEM_OUTPUT" (← field? root "bound_semantics")
  let .bool false ← field? root "observations_used_in_projection" | none
  E2EDiffusionMean.strings? names (← field? root "history_order")
  let diffusion ← object? ["format","source_protocol_identity","target","unit","scope","model_sha256",
    "basis","mean_derivative_coefficients","initial_mean","exact_mean_at_all_times"] (← field? root "diffusion")
  literal? "scicert-e2e-exact-diffusion-target-projection/1" (← field? diffusion "format")
  literal? (← identity? source) (← field? diffusion "source_protocol_identity")
  literal? "diffusion_qoi" (← field? diffusion "target")
  literal? "normalized_temperature" (← field? diffusion "unit")
  literal? "TWO_CELL_ODE_CLASSICAL_SOLUTIONS" (← field? diffusion "scope")
  literal? custody.diffusionModel (← field? diffusion "model_sha256")
  E2EDiffusionMean.strings? ["k*u_left","k*u_right","amplitude*t"] (← field? diffusion "basis")
  let coefficients ← array? (rational? bits) (← field? diffusion "mean_derivative_coefficients")
  let initial ← rational? bits (← field? diffusion "initial_mean")
  let mean ← rational? bits (← field? diffusion "exact_mean_at_all_times")
  guard (coefficients = [0,0,0] ∧ initial = (model.initialLeft + model.initialRight)/2 ∧ mean = initial)
  let terminal ← object? ["reservoir_model_sha256","terminal_time","terminal_enclosures",
    "registered_reservoir_forcing"] (← field? root "reservoirs")
  literal? custody.reservoirModel (← field? terminal "reservoir_model_sha256")
  let time ← rational? bits (← field? terminal "terminal_time")
  guard (time = reservoirs.time)
  let forcing ← object? ["kind","registration_sha256","fem_packet_sha256","component","scale","effective_gain",
    "continuum_qoi_enclosure","shared_derivative_shift_enclosure","sampling_model_sha256"]
    (← field? terminal "registered_reservoir_forcing")
  literal? "scaled-centered-fem-forcing-to-reservoir/v1" (← field? forcing "kind")
  literal? custody.registration (← field? forcing "registration_sha256")
  literal? custody.packet (← field? forcing "fem_packet_sha256")
  literal? custody.samplingModel (← field? forcing "sampling_model_sha256")
  literal? (if reg.slowForcing then "slow" else "fast") (← field? forcing "component")
  let scale ← rational? bits (← field? forcing "scale")
  let gain ← rational? bits (← field? forcing "effective_gain")
  let continuum ← band? bits (← field? forcing "continuum_qoi_enclosure")
  let shift ← band? bits (← field? forcing "shared_derivative_shift_enclosure")
  guard (scale = reg.samplingScale ∧ gain = scale*reg.gain ∧ continuum = (lo,hi) ∧
    shift = (min (gain*lo) (gain*hi),max (gain*lo) (gain*hi)))
  let bounds ← object? names (← field? terminal "terminal_enclosures")
  let rows ← reservoirs.histories.mapM fun history => do
    let row ← object? ["reservoir_slow","reservoir_fast"] (← field? bounds history.name)
    let slow ← band? bits (← field? row "reservoir_slow")
    let fast ← band? bits (← field? row "reservoir_fast")
    guard (slow = terminalBand reg true 1 (mean/2 + history.slow) time lo hi ∧
      fast = terminalBand reg false 2 (-mean/4 + history.fast) time lo hi)
    return (history.name,slow,fast)
  return ⟨mean,time,continuum,shift,rows⟩

end GeoLean.Dynamics.E2EForwardPublication
