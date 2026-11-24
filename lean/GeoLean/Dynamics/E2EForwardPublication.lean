import GeoLean.Dynamics.FEMReservoirSampling
import GeoLean.FEM.MixedSquareReplay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace GeoLean.Dynamics.E2EForwardPublication
open GeoLean.Wire GeoLean.Wire.Fields
open Set GeoLean.E2EReservoirProjection
open GeoLean.Statistics.PoissonCountBounds (partialExp)
open FEMForcingTransfer (Registration QoI decodeRegistration)
open FEMReservoirSampling (checkRegistrationRoster driveBounds forcedTerminal terminalBand physicalOutput
  reservoirTransfer)
open GeoLean.FEM
open GeoLean.FEM.AnisotropicSource (Packet)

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
  let identity ← object? ["algorithm", "digest"] (← field? root "identity")
  literal? "scicert-canonical-json-sha256-domain" (← field? identity "algorithm")
  let .string digest ← field? identity "digest" | none
  return digest

private def band? (bits : Nat) (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower","upper"] value
  let lower ← rational? bits (← field? fields "lower")
  let upper ← rational? bits (← field? fields "upper")
  guard (lower ≤ upper)
  return (lower,upper)

inductive ForcingLaw where
  | scaled
  | coupled

def ForcingLaw.tag : ForcingLaw → String
  | .scaled => "scaled-centered-fem-forcing-to-reservoir/v1"
  | .coupled => "shift-registered-forcing-by-candidate-offset/v1"

def ForcingLaw.scale (reg : Registration) : ForcingLaw → ℚ
  | .scaled => reg.samplingScale
  | .coupled => 1

/-- Decode the original forward report and match its forcing transfer to the
selected law. Physical enclosures are checked by the corresponding replay. -/
def readPublication (law : ForcingLaw) (bits : Nat) (custody : Custody) (source execution : Value)
    (reg : Registration) (names : List String) (publication : Value) : Option Projection := do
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
  guard (coefficients = [0,0,0] ∧ mean = initial)
  let terminal ← object? ["reservoir_model_sha256","terminal_time","terminal_enclosures",
    "registered_reservoir_forcing"] (← field? root "reservoirs")
  literal? custody.reservoirModel (← field? terminal "reservoir_model_sha256")
  let time ← rational? bits (← field? terminal "terminal_time")
  let forcing ← object? ["kind","registration_sha256","fem_packet_sha256","component","scale","effective_gain",
    "continuum_qoi_enclosure","shared_derivative_shift_enclosure","sampling_model_sha256"]
    (← field? terminal "registered_reservoir_forcing")
  literal? law.tag (← field? forcing "kind")
  literal? custody.registration (← field? forcing "registration_sha256")
  literal? custody.packet (← field? forcing "fem_packet_sha256")
  literal? custody.samplingModel (← field? forcing "sampling_model_sha256")
  literal? (if reg.slowForcing then "slow" else "fast") (← field? forcing "component")
  let scale ← rational? bits (← field? forcing "scale")
  let gain ← rational? bits (← field? forcing "effective_gain")
  let continuum ← band? bits (← field? forcing "continuum_qoi_enclosure")
  let shift ← band? bits (← field? forcing "shared_derivative_shift_enclosure")
  guard (scale = law.scale reg ∧ gain = scale*reg.gain)
  let bounds ← object? names (← field? terminal "terminal_enclosures")
  let rows ← names.mapM fun name => do
    let row ← object? ["reservoir_slow","reservoir_fast"] (← field? bounds name)
    let slow ← band? bits (← field? row "reservoir_slow")
    let fast ← band? bits (← field? row "reservoir_fast")
    return (name,slow,fast)
  return ⟨mean,time,continuum,shift,rows⟩

private def initialMean (model : E2EDiffusionMean.Model) : ℚ :=
  (model.initialLeft + model.initialRight) / 2

private def derivativeLaw (reg : Registration) : Registration :=
  { reg with offset := 0, gain := reg.samplingScale * reg.gain }

private def terminal (reg : Registration) (mean time lo hi : ℚ) (history : History) :
    String × (ℚ × ℚ) × (ℚ × ℚ) :=
  (history.name, terminalBand reg true 1 (mean / 2 + history.slow) time lo hi,
    terminalBand reg false 2 (-mean / 4 + history.fast) time lo hi)

private def expected (reg : Registration) (lo hi : ℚ) (model : E2EDiffusionMean.Model)
    (reservoirs : Reservoirs) : Projection :=
  let mean := initialMean model
  let shift := driveBounds (derivativeLaw reg) lo hi
  ⟨mean, reservoirs.time, (lo, hi), (shift.lower, shift.upper),
    reservoirs.histories.map (terminal reg mean reservoirs.time lo hi)⟩

private def DrivesNonnegative (reg : Registration) (lo hi mean : ℚ) (history : History) : Prop :=
  0 ≤ (driveBounds (reservoirTransfer reg true (mean / 2 + history.slow)) lo hi).lower ∧
  0 ≤ (driveBounds (reservoirTransfer reg false (-mean / 4 + history.fast)) lo hi).lower

private instance (reg : Registration) (lo hi mean : ℚ) (history : History) :
    Decidable (DrivesNonnegative reg lo hi mean history) := by
  unfold DrivesNonnegative
  infer_instance

private def TimeAdmissible (time : ℚ) : Prop :=
  0 ≤ time ∧ 2 * time ≤ 3 / 2 ∧ 0 < partialExp 33 time ∧ 0 < partialExp 33 (2 * time)

private instance (time : ℚ) : Decidable (TimeAdmissible time) := by
  unfold TimeAdmissible
  infer_instance

structure Replayed where
  model : E2EDiffusionMean.Model
  reservoirs : Reservoirs
  projection : Projection

/-- Recover the published forward quantities from both registered model
copies and check the exact terminal bands and analytic hypotheses. -/
def replay (bits : Nat) (custody : Custody) (source execution : Value)
    (reg : Registration) (lo hi : ℚ) (publication : Value) : Option Replayed := do
  checkRegistrationRoster custody.registration source
  checkRegistrationRoster custody.registration execution
  let model ← E2EDiffusionMean.decodeProtocolModel source
  let executionModel ← E2EDiffusionMean.decodeProtocolModel execution
  let reservoirs ← decodeReservoirs source
  let executionReservoirs ← decodeReservoirs execution
  guard (model = executionModel ∧ reservoirs = executionReservoirs)
  guard (0 < model.kMin ∧ model.kMin < model.kMax ∧ model.aMin < model.aMax)
  let names := reservoirs.histories.map History.name
  guard (names.length = 2 ∧ names.Nodup ∧ lo ≤ hi ∧ 0 < reg.samplingScale ∧ reg.samplingScale ≤ 1)
  guard (TimeAdmissible reservoirs.time)
  guard (reservoirs.histories.all (fun history => decide (DrivesNonnegative reg lo hi (initialMean model) history)))
  let projection ← readPublication .scaled bits custody source execution reg names publication
  guard (projection = expected reg lo hi model reservoirs)
  return ⟨model, reservoirs, projection⟩

def checkPublished (bits : Nat) (custody : Custody) (source execution : Value)
    (reg : Registration) (lo hi : ℚ) (publication : Value) : Option Projection :=
  (replay bits custody source execution reg lo hi publication).map Replayed.projection

/-- The constant registered drive is integrated against the exponential
response over the elapsed time. The drive uses the actual FEM quantity. -/
theorem forcedTerminal_eq_integral (reg : Registration) (packet : Packet) (slow : Bool)
    (rate base time : ℚ) (nonzero : rate ≠ 0) :
    forcedTerminal reg packet slow rate base time =
      ∫ elapsed in (0 : ℝ)..(time : ℝ),
        (reservoirTransfer reg slow base).transferReal (physicalOutput packet) *
          Real.exp (-(rate : ℝ) * elapsed) := by
  let drive := (reservoirTransfer reg slow base).transferReal (physicalOutput packet)
  let primitive := fun elapsed : ℝ => -(drive / (rate : ℝ)) * Real.exp (-(rate : ℝ) * elapsed)
  have rateReal : (rate : ℝ) ≠ 0 := by exact_mod_cast nonzero
  have derivative (s : ℝ) :
      HasDerivAt primitive (drive * Real.exp (-(rate : ℝ) * s)) s := by
    have decay := ((hasDerivAt_id s).const_mul (-(rate : ℝ))).exp.const_mul (-(drive / (rate : ℝ)))
    convert decay using 1
    dsimp [primitive]
    field_simp [rateReal]
  have continuous : Continuous (fun s : ℝ => drive * Real.exp (-(rate : ℝ) * s)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => derivative s) (continuous.intervalIntegrable _ _)]
  simp only [forcedTerminal, terminalValueReal, primitive, mul_zero, Real.exp_zero, mul_one, Rat.cast_mul,
    neg_mul, neg_zero, drive]
  ring

#print axioms forcedTerminal_eq_integral

/-- Each row refers to the same physical FEM output. Its bounds apply to
every classical reservoir solution under the registered diffusion forcing. -/
def TerminalConclusion (reg : Registration) (packet : Packet) (result : Replayed) (history : History) :
    Prop :=
  ∃ slow fast,
    (history.name, slow, fast) ∈ result.projection.terminals ∧
    CoupledOutput result.model 1 (1 / 2)
      ((reservoirTransfer reg true history.slow).transferReal (physicalOutput packet))
      result.projection.terminalTime (fun state => state ∈ Icc (slow.1 : ℝ) (slow.2 : ℝ)) ∧
    CoupledOutput result.model 2 (-1 / 4)
      ((reservoirTransfer reg false history.fast).transferReal (physicalOutput packet))
      result.projection.terminalTime (fun state => state ∈ Icc (fast.1 : ℝ) (fast.2 : ℝ))

structure Consequences (source execution : Value) (reg : Registration) (packet : Packet)
    (result : Replayed) : Prop where
  sourceModel : E2EDiffusionMean.decodeProtocolModel source = some result.model
  executionModel : E2EDiffusionMean.decodeProtocolModel execution = some result.model
  sourceHistories : decodeReservoirs source = some result.reservoirs
  executionHistories : decodeReservoirs execution = some result.reservoirs
  exactMean : E2EDiffusionMean.ExactMean result.model result.projection.mean
  prior : 0 < result.model.kMin ∧ result.model.kMin < result.model.kMax ∧ result.model.aMin < result.model.aMax
  continuum : physicalOutput packet ∈
    Icc (result.projection.continuum.1 : ℝ) (result.projection.continuum.2 : ℝ)
  derivativeShift : (reg.samplingScale : ℝ) * (reg.gain : ℝ) * physicalOutput packet ∈
    Icc (result.projection.derivativeShift.1 : ℝ) (result.projection.derivativeShift.2 : ℝ)
  terminals : ∀ history ∈ result.reservoirs.histories, TerminalConclusion reg packet result history

private theorem terminal_sound {reg : Registration} {packet : Packet} {lo hi : ℚ}
    {model : E2EDiffusionMean.Model} {reservoirs : Reservoirs} {history : History}
    (fem : QoI packet lo hi) (time : TimeAdmissible reservoirs.time)
    (drives : DrivesNonnegative reg lo hi (initialMean model) history)
    (member : history ∈ reservoirs.histories) :
    TerminalConclusion reg packet ⟨model, reservoirs, expected reg lo hi model reservoirs⟩ history := by
  let mean := initialMean model
  let finish := reservoirs.time
  have conserved : E2EDiffusionMean.ExactMean model mean := E2EDiffusionMean.exact_mean_sound rfl
  have slowRatio : 1 * finish / 34 < 1 := by dsimp [finish]; linarith [time.2.1]
  have fastRatio : 2 * finish / 34 < 1 := by dsimp [finish]; linarith [time.2.1]
  have slowBand := FEMReservoirSampling.forcedTerminal_enclosed
    (reg := reg) (slow := true) (rate := 1) (base := mean / 2 + history.slow) (time := finish)
    fem drives.1 (by norm_num) time.1 slowRatio (by simpa only [one_mul] using time.2.2.1)
  have fastBand := FEMReservoirSampling.forcedTerminal_enclosed
    (reg := reg) (slow := false) (rate := 2) (base := -mean / 4 + history.fast) (time := finish)
    fem drives.2 (by norm_num) time.1 fastRatio time.2.2.2
  have slow := FEMReservoirSampling.forcedTerminal_from_diffusion
    (p := packet) (reg := reg) (slow := true) (rate := 1) (gain := 1 / 2) (offset := history.slow)
    (time := finish) conserved (by norm_num) time.1
  have fast := FEMReservoirSampling.forcedTerminal_from_diffusion
    (p := packet) (reg := reg) (slow := false) (rate := 2) (gain := -1 / 4) (offset := history.fast)
    (time := finish) conserved (by norm_num) time.1
  refine ⟨_, _, List.mem_map.mpr ⟨history, member, rfl⟩, slow.mono ?_, fast.mono ?_⟩
  · intro _ same
    rw [same]
    simpa only [terminal, expected, mean, finish, div_mul_eq_mul_div, one_mul] using slowBand
  · intro _ same
    rw [same]
    simpa only [terminal, expected, mean, finish, div_mul_eq_mul_div, neg_div, neg_mul, one_mul] using fastBand

theorem replay_sound {bits custody source execution reg lo hi publication result packet}
    (fem : QoI packet lo hi)
    (accepted : replay bits custody source execution reg lo hi publication = some result) :
    Consequences source execution reg packet result := by
  unfold replay at accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨model, sourceModel, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨execModel, executionModel, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨reservoirs, sourceHistories, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨execReservoirs, executionHistories, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, sameModels, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, priorChecked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, timeChecked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, drivesChecked, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨projection, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, sameProjection, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk model reservoirs projection = result := Option.some.inj returned
  subst result
  have models : model = execModel ∧ reservoirs = execReservoirs := by simpa [guard] using sameModels
  have projectionEq : projection = expected reg lo hi model reservoirs := by simpa [guard] using sameProjection
  subst projection
  have time : TimeAdmissible reservoirs.time := by simpa [guard] using timeChecked
  have drives (history : History) (member : history ∈ reservoirs.histories) :
      DrivesNonnegative reg lo hi (initialMean model) history := by
    have all : reservoirs.histories.all
        (fun h => decide (DrivesNonnegative reg lo hi (initialMean model) h)) = true := by
      simpa [guard] using drivesChecked
    exact of_decide_eq_true (List.all_eq_true.mp all history member)
  refine ⟨sourceModel, models.1 ▸ executionModel, sourceHistories, models.2 ▸ executionHistories,
    E2EDiffusionMean.exact_mean_sound rfl, by simpa [guard] using priorChecked,
    FEMReservoirSampling.physicalOutput_mem fem, ?_, ?_⟩
  · simpa only [expected, derivativeLaw, Registration.transferReal, Rat.cast_zero, zero_add, Rat.cast_mul] using
      FEMReservoirSampling.drive_mem (derivativeLaw reg) fem
  · exact fun history member => terminal_sound fem time (drives history member) member

#print axioms replay_sound

/-- Coefficients in the registered prior admit a common diffusion flow
and both reservoir solutions for each registered history. -/
theorem Consequences.realized {source execution : Value} {reg : Registration} {packet : Packet}
    {result : Replayed} (checked : Consequences source execution reg packet result)
    {k a : ℝ} (diffusivity : k ∈ Icc (result.model.kMin : ℝ) (result.model.kMax : ℝ)) :
    ∃ flow : E2EDiffusionMean.SolutionOn result.model (result.projection.terminalTime : ℝ),
      flow.diffusivity = k ∧ flow.amplitude = a ∧
      ∀ history ∈ result.reservoirs.histories,
        ∃ slow fast, (history.name, slow, fast) ∈ result.projection.terminals ∧
          (∃ solution : SolutionOn flow 1 (1 / 2)
              ((reservoirTransfer reg true history.slow).transferReal (physicalOutput packet)),
            solution.state (result.projection.terminalTime : ℝ) ∈ Icc (slow.1 : ℝ) (slow.2 : ℝ)) ∧
          (∃ solution : SolutionOn flow 2 (-1 / 4)
              ((reservoirTransfer reg false history.fast).transferReal (physicalOutput packet)),
            solution.state (result.projection.terminalTime : ℝ) ∈ Icc (fast.1 : ℝ) (fast.2 : ℝ)) := by
  have lower : (0 : ℝ) < result.model.kMin := by exact_mod_cast checked.prior.1
  let flow := E2EDiffusionMean.SolutionOn.ofCoefficients result.model
    result.projection.terminalTime k a (ne_of_gt (lower.trans_le diffusivity.1))
  refine ⟨flow, rfl, rfl, ?_⟩
  intro history member
  obtain ⟨slow, fast, row, slowOutput, fastOutput⟩ := checked.terminals history member
  let left : SolutionOn flow 1 (1 / 2)
      ((reservoirTransfer reg true history.slow).transferReal (physicalOutput packet)) :=
    SolutionOn.ofConservedMean flow checked.exactMean (by norm_num)
  let right : SolutionOn flow 2 (-1 / 4)
      ((reservoirTransfer reg false history.fast).transferReal (physicalOutput packet)) :=
    SolutionOn.ofConservedMean flow checked.exactMean (by norm_num)
  exact ⟨slow, fast, row, ⟨left, slowOutput.atTerminal left⟩, ⟨right, fastOutput.atTerminal right⟩⟩

#print axioms Consequences.realized

structure OriginalDocuments where
  source : List UInt8
  execution : List UInt8
  numerical : List UInt8
  request : List UInt8
  registration : List UInt8
  publication : List UInt8

structure OriginalReplay where
  registration : Registration
  fem : MixedSquareReplay.Replayed
  forward : Replayed

def checkNumericalPins (pins : Custody) (numerical : Value) : Option Unit := do
  let .object root := numerical | none
  let .object adapter ← field? root "adapter" | none
  let .object identities ← field? root "identities" | none
  literal? "scicert-e2e-registered-cell-loads/1" (← field? adapter "format")
  literal? pins.registration (← field? adapter "registration_sha256")
  literal? pins.registration (← field? identities "source_input_sha256")
  literal? pins.packet (← field? adapter "packet_sha256")
  literal? pins.packet (← field? identities "packet_sha256")

/-- The supplied registration and separate FEM request determine the
continuum quantity used in the forward projection. The verifier measures
the original-document custody pins before invoking the replay. -/
def replayBytes (limits : Limits) (bits : Nat) (pins : Custody) (raw : OriginalDocuments)
    (bounds : MixedSquareReplay.RequestedBounds) : Option OriginalReplay := do
  let read := fun bytes => decodeBytes some bytes limits
  let numerical ← read raw.numerical
  let request ← read raw.request
  let fem ← MixedSquareReplay.replay bits numerical request bounds
  let registration ← read raw.registration
  let reg ← decodeRegistration bits registration
  checkNumericalPins pins numerical
  guard (fem.packet.model.loads = reg.loads)
  let source ← read raw.source
  let execution ← read raw.execution
  let publication ← read raw.publication
  let forward ← replay bits pins source execution reg fem.claim.lower fem.claim.upper publication
  return ⟨reg, fem, forward⟩

def FromOriginal (limits : Limits) (bits : Nat) (pins : Custody) (raw : OriginalDocuments)
    (result : OriginalReplay) : Prop :=
  ∃ source execution numerical request registration publication,
    Grammar.ByteDocument raw.source source ∧
    Grammar.ByteDocument raw.execution execution ∧
    Grammar.ByteDocument raw.numerical numerical ∧
    Grammar.ByteDocument raw.request request ∧
    Grammar.ByteDocument raw.registration registration ∧
    Grammar.ByteDocument raw.publication publication ∧
    Grammar.Admissible limits raw.publication publication ∧
    decodeRegistration bits registration = some result.registration ∧
    checkNumericalPins pins numerical = some () ∧
    MixedSquareReplay.Checks bits numerical request result.fem.packet result.fem.claim ∧
    result.fem.packet.model.loads = result.registration.loads ∧
    replay bits pins source execution result.registration result.fem.claim.lower result.fem.claim.upper
      publication = some result.forward ∧
    Consequences source execution result.registration result.fem.packet result.forward

open MeasureTheory
open E2ETwoCellBalance (mesh)
open MixedSquareProblem (Point Vector problem source weak_solution_exists)

/-- The actual source field of the forward FEM problem uses the registered
cell loads on the original mesh, with its corresponding area integral. -/
theorem FromOriginal.registered_spatial_load {limits bits pins raw result}
    (original : FromOriginal limits bits pins raw result) :
    (∀ cell : Fin 2,
      (source result.fem.packet : Point → ℝ) =ᵐ[volume.restrict (mesh.cell cell).domain]
        fun _ => (result.registration.loads[cell.val]! : ℝ)) ∧
    (∫ point, (source result.fem.packet : Point → ℝ) point ∂MixedSquareProblem.measure) =
      ∑ cell : Fin 2, (result.registration.loads[cell.val]! : ℝ) / 2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fem, loads, _, _⟩ := original
  have requestLoads : result.fem.claim.request.model.loads = result.registration.loads :=
    (congrArg (fun model : AnisotropicSource.Model => model.loads) fem.sameModel).symm.trans loads
  refine ⟨fun cell => ?_, ?_⟩
  · simpa only [requestLoads] using fem.resolved_context.load_on_cell cell
  · simpa only [requestLoads] using fem.resolved_context.load_integral

/-- The continuum value consumed by the reservoir proof is the output
functional from the separate original FEM request. -/
theorem FromOriginal.registered_spatial_output {limits bits pins raw result}
    (original : FromOriginal limits bits pins raw result) :
    ∃ qoi, result.fem.claim.request.qoi = some qoi ∧
      (∀ cell : Fin 2,
        (MixedSquareQoI.piecewise (MixedSquareQoI.weights qoi) : Point → Vector) =ᵐ[
          volume.restrict (mesh.cell cell).domain] fun _ => MixedSquareQoI.weightVector qoi cell) ∧
      let load := source result.fem.packet
      let state := (problem load).value (weak_solution_exists load)
      physicalOutput result.fem.packet =
        (qoi.offset : ℝ) + ∑ cell : Fin 2, MixedSquareQoI.cellContribution qoi state cell := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fem, _, _, _⟩ := original
  cases selected : result.fem.packet.qoi with
  | none =>
    have impossible : False := by
      simpa only [MixedSquareQoI.OutputConditions, selected] using fem.output
    exact impossible.elim
  | some qoi =>
    refine ⟨qoi, fem.sameOutput.symm.trans selected, MixedSquareQoI.output_weight_on_cell qoi, ?_⟩
    dsimp only
    rw [physicalOutput, selected]
    exact MixedSquareQoI.output_eq_cell_integrals qoi _

/-- The original request's geometry and unit declarations on the same cells
and boundary roster used by the checked continuum problem. -/
def MeshContext (requestBytes : List UInt8) (fem : MixedSquareReplay.Replayed) : Prop :=
  (∃ request fields meshDoc, Grammar.ByteDocument requestBytes request ∧ request = .object fields ∧
    field? fields "mesh" = some meshDoc ∧
    AnisotropicSource.Wire.NormalizedMeshBoundaries meshDoc fem.packet.model.mesh.boundaries) ∧
  ∀ cell : Fin 2, ∀ vertex : Fin 3,
    (mesh.cell cell).vertex vertex = E2ETwoCellBalance.indexedVertex fem.claim.request.model.mesh cell vertex

theorem FromOriginal.registered_mesh_context {limits bits pins raw result}
    (original : FromOriginal limits bits pins raw result) :
    MeshContext raw.request result.fem := by
  obtain ⟨_, _, _, request, _, _, _, _, _, requestOriginal, _, _, _, _, _, fem, _, _, _⟩ := original
  obtain ⟨fields, meshDoc, requestFields, meshField, boundaryUnits⟩ :=
    AnisotropicSource.Wire.decodeRequest_normalized_boundaries fem.decodedRequest
  refine ⟨⟨request, fields, meshDoc, requestOriginal, requestFields, meshField, ?_⟩, fun cell vertex => ?_⟩
  · simpa only [fem.resolved_context.boundary_exact] using boundaryUnits
  · simpa only [fem.resolved_context.mesh_exact] using
      E2ETwoCellBalance.selected_mesh_vertex fem.resolved_context.geometry cell vertex

theorem MeshContext.cell_map {requestBytes fem} (context : MeshContext requestBytes fem)
    (cell : Fin 2) :
    (mesh.cell cell).map = E2ETwoCellBalance.indexedMap fem.claim.request.model.mesh cell := by
  have vertices : (mesh.cell cell).vertex =
      E2ETwoCellBalance.indexedVertex fem.claim.request.model.mesh cell := funext (context.2 cell)
  funext point
  rw [SimplexIntegration.Cell.map_from_vertices, vertices]
  rfl

theorem MeshContext.cell_edge {requestBytes fem} (context : MeshContext requestBytes fem)
    (cell : Fin 2) :
    (mesh.cell cell).edge =
      SimplexIntegration.edgeFromVertices
        (E2ETwoCellBalance.indexedVertex fem.claim.request.model.mesh cell) := by
  have vertices : (mesh.cell cell).vertex =
      E2ETwoCellBalance.indexedVertex fem.claim.request.model.mesh cell := funext (context.2 cell)
  rw [← vertices, (mesh.cell cell).edge_from_vertices]

/-- Express the same continuum output used by the reservoir as a sum over
the two reference triangles, using only the original request's cell maps. -/
theorem FromOriginal.registered_reference_output {limits bits pins raw result}
    (original : FromOriginal limits bits pins raw result) :
    ∃ qoi, result.fem.claim.request.qoi = some qoi ∧
      let load := source result.fem.packet
      let state := (problem load).value (weak_solution_exists load)
      physicalOutput result.fem.packet = (qoi.offset : ℝ) +
        ∑ cell : Fin 2, MixedSquareQoI.referenceContribution qoi state cell
          (E2ETwoCellBalance.indexedMap result.fem.claim.request.model.mesh cell) := by
  obtain ⟨qoi, requested, _, output⟩ := original.registered_spatial_output
  refine ⟨qoi, requested, ?_⟩
  dsimp only
  rw [output]
  congr 1
  apply Finset.sum_congr rfl
  intro cell _
  rw [MixedSquareQoI.cellContribution_reference, original.registered_mesh_context.cell_map cell]

/-- The continuum output has the same value when both the dual weight and
the weak gradient covector are expressed in the original reference cells. -/
theorem FromOriginal.registered_reference_covector_output {limits bits pins raw result}
    (original : FromOriginal limits bits pins raw result) :
    ∃ qoi, result.fem.claim.request.qoi = some qoi ∧
      (∀ cell : Fin 2,
        (SimplexIntegration.edgeFromVertices
          (E2ETwoCellBalance.indexedVertex result.fem.claim.request.model.mesh cell)).mulVec
            (MixedSquareQoI.referenceWeight qoi cell) = fun i => (MixedSquareQoI.weights qoi cell i : ℝ)) ∧
      let load := source result.fem.packet
      let state := (problem load).value (weak_solution_exists load)
      physicalOutput result.fem.packet = (qoi.offset : ℝ) +
        ∑ cell : Fin 2, MixedSquareQoI.referenceCovectorContribution qoi state cell
          (E2ETwoCellBalance.indexedMap result.fem.claim.request.model.mesh cell) := by
  obtain ⟨qoi, requested, output⟩ := original.registered_reference_output
  refine ⟨qoi, requested, ?_, ?_⟩
  · intro cell
    rw [← original.registered_mesh_context.cell_edge cell]
    exact MixedSquareQoI.referenceWeight_image qoi cell
  · simpa only [MixedSquareQoI.referenceContribution_eq_covector] using output

private theorem original_document {raw limits value}
    (decoded : decodeBytes some raw limits = some value) :
    Grammar.ByteDocument raw value ∧ Grammar.Admissible limits raw value := by
  obtain ⟨other, parsed, admissible, same⟩ := decodeBytes_sound decoded
  cases Option.some.inj same
  exact ⟨parsed, admissible⟩

theorem replayBytes_sound {limits bits pins raw bounds result}
    (accepted : replayBytes limits bits pins raw bounds = some result) :
    FromOriginal limits bits pins raw result := by
  unfold replayBytes at accepted
  obtain ⟨numerical, numericalRead, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨request, requestRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨fem, femRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨registration, registrationRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨reg, regRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, numericalPins, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, loads, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨source, sourceRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨execution, executionRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨publication, publicationRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨forward, forwardRead, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : OriginalReplay.mk reg fem forward = result := Option.some.inj returned
  subst result
  have femChecked := MixedSquareReplay.replay_sound femRead
  exact ⟨source, execution, numerical, request, registration, publication,
    (original_document sourceRead).1, (original_document executionRead).1,
    (original_document numericalRead).1, (original_document requestRead).1, (original_document registrationRead).1,
    (original_document publicationRead).1, (original_document publicationRead).2, regRead, by simpa using numericalPins,
    femChecked, by simpa [guard] using loads, forwardRead,
    replay_sound femChecked.enclosures.continuumOutput forwardRead⟩

#print axioms replayBytes_sound

end GeoLean.Dynamics.E2EForwardPublication
