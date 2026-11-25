# GeoLean tutorial for geoscience and V&V

GeoLean is a Lean 4 library for reasoning about geoscience models, computations,
and the evidence used to assess them. You can prove a theorem about a model,
check a numerical or statistical certificate against its original inputs, or
formalize how uncertainty and observational assumptions affect a conclusion.
This tutorial starts with a small conservation proof, then follows a retained
diffusion and reservoir study through numerical verification, inference, and
evidence replay.

The design goal is to support the range of geoscience work, from analytical
theory and numerical simulation to surveys, historical reconstruction, and
prediction. The same proof interfaces can be extended with new equations,
methods, and observation models. Each application earns support for a stated
claim, with a specified model, regime, data, and evidence. GeoLean provides the
formal layer. SciCert manages the public request, producer and study records,
empirical evidence, and qualification for an intended use.

## Contents

- [Start with a scientific claim](#start-with-a-scientific-claim)
- [Capability matrix](#capability-matrix)
- [Use the Lean library](#use-the-lean-library)
- [Follow a controlled geoscience study](#follow-a-controlled-geoscience-study)
- [Validate a prediction with observations](#validate-a-prediction-with-observations)
- [Choose a replay](#choose-a-replay)
- [Interpret replay evidence](#interpret-replay-evidence)
- [Apply the workflow to other geoscience problems](#apply-the-workflow-to-other-geoscience-problems)
- [Develop a proof or replay](#develop-a-proof-or-replay)

## Start with a scientific claim

Write the requested proposition before looking at the candidate output. For a
flood extent forecast, specify the spatial footprint and datum, forecast issue
time and horizon, definition of inundation, threshold and units, comparison
method, and desired error or coverage. For a theory result, specify the
equations, domain, boundary and initial conditions, quantifiers, and claimed
conclusion. A model-defined quantity of interest (QoI) needs a well-defined
value on the stated model. For example, prove existence of an admissible
solution and show that all such solutions give the same QoI, or ask for an
enclosure of the admissible values.

[Scientific types](../lean/GeoLean/General/ScientificTypes.lean)

| Question | Evidence to look for |
| --- | --- |
| What is the exact mathematical claim? | Definitions, quantifiers, premises, dimensions, units, frames, clocks, and support. For a claim about a paper, identify the specific statement being formalized. |
| Does the implementation compute the specified operation? | Code verification for the admitted path, such as source-to-trace correspondence or a checked translation. An independently checked witness can establish the correctness of a particular reported result. |
| How close is this computation to the declared model? | Solution verification for the norm, domain, time horizon, and QoI. Account for the applicable algebraic, discretization, geometry, quadrature, rounding, and transfer errors. |
| How does uncertainty affect the claim? | An input or observation law, a procedure with its stopping and selection rules, error and risk bounds, and the treatment of dependence, shared bias, and model alternatives. |
| How well does the model represent observations? | An observation operator on matching space and time support, calibration and measurement uncertainty, actual predictions or reconstructions, and a comparison on the adopted validation data. |
| Is the result adequate for the intended use? | An adopted tolerance and supported regime, independent protocol and evidence, and a warranted transfer for any change of conditions. |

A pure theorem may need only the mathematical row. A forecast informed by
simulations and observations may need every row. A proof about the declared
physics can also help design a test by deriving a consequence for an
observable. The observation operator and data then determine whether that
consequence has empirical support.

## Capability matrix

The entries below cite Lean theorems, executable fixtures, and retained
replays for specific profiles. A theorem gives a result under its stated
hypotheses. A retained replay checks the stated inputs in the recorded
environment. For a field claim, follow the evidence through the actual
producer, observations, applicability conditions, and accepted use.

### Theory and computation

| Capability | Prove or replay today | Planned scope | Gap for full V&V |
| --- | --- | --- | --- |
| Mathematical theory and exact claims | Prove conservation, stability-to-error implications, and ordered model limits in Lean. Replay an exact Taylor bound against a separately supplied request and recover the active assumptions of a selected proof. [Physical proofs](../lean/GeoLean/Physics.lean) · [Model limits](../lean/GeoLean/Dynamics/ModelRelationLimits.lean) · [Exact requests](proof-environment.md#exact-statement-requests) · [Assumption receipts](proof-environment.md#original-assumption-receipts) | Admit analytical, symbolic, and external proof routes for the exact requested propositions. | New claims need precise formal definitions, domains, quantifiers, side conditions, and proofs or checked translations. Empirical interpretations need evidence when the conclusion concerns the physical world. |
| Physical meaning and targets | Check dimensions and replay supported variational targets, chart rectangles, model transport, and temporal averages from original inputs. [Target binding](proof-environment.md#original-variational-targets-and-worlds) · [Model transport](proof-environment.md#original-model-transport) · [Charts](proof-environment.md#original-affine-chart-rectangles) · [Time averages](proof-environment.md#original-temporal-averages) | Carry units, frames, geometry, support, and clocks through coupled studies and changes of scale. | Adopt the actual site's conventions and observations, prove the required transformations, and establish existence and target uniqueness or an enclosure of the admissible values. |
| Code verification and execution | Reconstruct fresh Lean proofs for three retained bounded-iteration programs and reject changed source and a false execution result. [Replay procedure](proof-environment.md#export-and-restore) | Verify the admitted path from original source and imports through typed intermediate representation to plans, traces, and claims. Admit other producer formats through scoped evidence routes. | Extend correspondence to the required constructs and effects. Bind the selected installed compiler, executable or service, actual inputs, and trace. Check any numerical or stochastic preservation obligation for that path. |
| Algebraic solver verification | Replay original sparse linear systems with checked diagonal-dominance or approximate-inverse witnesses. Prove existence and uniqueness for the discrete equation and bound the candidate error, with an outward binary64 residual check in the retained IEEE profile. [Solver certificates](proof-environment.md#original-solver-certificates) | Cover the solver methods and error contracts required by adopted geoscience models. | Each new operator and method needs an applicable stability and arithmetic argument. Representative runs need measured witness generation and useful error bounds. |
| Spatial discretization and remapping | Replay the mixed-boundary two-triangle FEM functional. Prove conservative overlap-weighted remapping and check a periodic scalar finite-volume step. [Registered FEM](proof-environment.md#registered-fem-and-trajectory-publication) · [Remapping proof](../lean/GeoLean/FEM/ConservativeCellTransfer.lean) · [Finite-volume fixture](../tests/lean/accept/FiniteVolumeTransport.lean) | Extend verified solution methods to adopted 2D and 3D meshes, moving interfaces, wetting and drying, shocks, and coupled fluxes where the application requires them. | Establish error and conservation for the actual continuum problem, mesh family, boundary and interface data, and requested QoI. Check useful bounds at representative scales. |
| Time evolution, coupling, and reduction | Replay the registered 32-step forced history and the four forward terminal intervals for the two retained reservoir histories. [Registered trajectory](proof-environment.md#registered-fem-and-trajectory-publication) · [Forward terminals](proof-environment.md#registered-forward-publication) | Support adopted multirate couplings, model reductions, changing regimes, and long-horizon targets. | Verify interface conservation and transferred error on the original components. Establish the accumulated bound and the regime and horizon over which the reduced or coupled model applies. |

### Study evidence and qualification

| Capability | Prove or replay today | Planned scope | Gap for full V&V |
| --- | --- | --- | --- |
| Chronology and observation processing | Replay shared-age alignment and declared fossil observation and prediction rows, including count intervals and explicit unknown-class comparisons. [Shared ages](proof-environment.md#registered-shared-ages) · [Fossil observation proofs](../lean/GeoLean/Proof/FossilObservationSource.lean) | Trace field data from acquisition through calibration, transformation, missingness, and the observation operator. | Verify the fossil study’s raw measurement attachments and establish actual acquisition independence. New instruments, proxies, and dating methods need their own calibrated observation and error models. |
| Statistical procedure verification | Check fixed-count Bernoulli coverage, predictable-sequence and split-conformal profiles, and selected dependent or adaptive risk calculations. [Bernoulli coverage](proof-environment.md#fixed-count-product-bernoulli-coverage) · [Predictable-sequence fixture](../tests/lean/accept/PredictableSequence.lean) · [Conformal fixture](../tests/lean/accept/SplitConformalSource.lean) · [Adaptive risk](proof-environment.md#joint-risk-under-adaptation) | Verify the adopted procedure over its actual support, including dependence, multiplicity, adaptive selection, and stopping where applicable. | Supply evidence for the actual sampling units and law, held-out data access, full execution records, and predeclared decision rules. |
| Forward uncertainty, posterior, and robust bounds | Replay continuous joint forward execution, normalized posterior expectation bounds, and global dual bounds for admitted profiles. A retained pilot audit checks coverage and interval width and refuses a forged usefulness judgment. [Forward coverage](proof-environment.md#forward-execution-and-confidence) · [Posterior and dual](proof-environment.md#continuous-posterior-and-global-dual) | Propagate uncertainty and test precision on field targets across the required scales, histories, priors, and model alternatives. | Establish the application law or ambiguity class, calibrated likelihood and error warrants, and dependence across branches. Meet the independently adopted coverage and width criteria. |
| Inverse and historical identification | Replay shared-age inverse results with registered inputs. The two-world fixture checks model-conditional point, set, and empty compatibility outcomes. [Registered inverse study](proof-environment.md#registered-shared-ages) · [Two-world warrants](proof-environment.md#two-world-identification-warrants) | Infer chronology, physical state, and observation parameters jointly across competing geoscience histories. | Retain unresolved histories and sensitivity to model and prior choices. A stronger mechanism or causal conclusion needs independently supported discriminators and the applicable identification assumptions. |
| Observation-based validation and transfer | Check co-datum flood depth and extent, covariance witnesses including singular cases, and conditional discrepancy transfer for supported profiles. [Flood observation replay](proof-environment.md#flooding-r03-co-datum-observation) · [Covariance](proof-environment.md#quantitative-covariance-witnesses) · [Validation transfer](proof-environment.md#conditional-validation-transfer) | Compare actual predictions with independently selected observations under frozen protocols. Establish applicability when site, scale, regime, or use changes. | Provide measurement and calibration evidence, independent confirmation with adequate data and power, useful tolerances, and scientific warrants for extrapolation. |
| End-to-end proof composition | Check original typed graphs and proof programs. The local coupled-study root fixture binds eight branch selections and a coverage proposition under the registered law. [Proof-program replay](proof-environment.md#original-composed-proof-programs) | Compose source, numerics, chronology, observations, inference, and validation against the same selected candidate and exact requested claim. | The composed replay needs the authorized root request and interpreter, released original inputs, and the eight proof artifacts for the candidate. |
| Proof environment and installed replay | Export and verify pinned compiler and import inventories, reconstruct proofs and audit named axioms. Retained records exercise local Linux aarch64 and macOS arm64 restores. [Proof environments](proof-environment.md#export-and-restore) | Qualify the installed verifier on required clean hosts and independently replay exact candidate inputs with measured resource limits. | Obtain independent approval for the exact release environment. Demonstrate candidate replay and acceptable time and memory at representative workloads. |
| Intended-use qualification across geoscience | The rows above give scoped building blocks. The retained pilot audit supplies a local example of applying coverage and width criteria to a coupled result. [Pilot utility replay](proof-environment.md#coupled-pilot-uncertainty-and-precision) | Qualify fresh-input workflows for all nine planned pilot branches and their required regimes and transfers. [Pilot coverage](#apply-the-workflow-to-other-geoscience-problems) | For each adopted use, bind an actual producer, independent observations and reference results, all applicable checks, and an independent acceptance decision. Qualify the installed workflow on fresh inputs and adverse controls. |

For a new application, match the requested target and regime to a cited
profile before reusing a result. The [replay reference](proof-environment.md)
gives the input and environment requirements.

## Use the Lean library

Set up the pinned Lean and Mathlib environment from the repository root.
`import GeoLean` loads the standalone library. The examples below use a
specific import so you can see where each concept comes from. Use the generated
reference to look up the arguments and conclusion of a declaration.
[Build instructions](../README.md#build-and-check)
[Lean reference](../README.md#lean-reference)
[Standalone imports](../lean/GeoLean.lean)

### Prove a conservation property

Consider two reservoirs with a nonnegative integer amount of material in each.
At each step a transfer removes material from the first reservoir and adds
the same amount to the second. The guard prevents subtraction beyond the
available amount. In Lean, the step relation captures the model and
`Trajectory.invariant` extends a one-step proof to every finite trajectory.

```lean
import GeoLean.Physics

open GeoLean

def transferStep (before after : Nat × Nat) : Prop :=
  ∃ amount : Nat, amount ≤ before.1 ∧
    after.1 = before.1 - amount ∧ after.2 = before.2 + amount

def totalMass (state : Nat × Nat) : Nat :=
  state.1 + state.2

theorem transferPreservesMass (before after : Nat × Nat)
    (step : transferStep before after) : totalMass after = totalMass before := by
  obtain ⟨amount, enough, left, right⟩ := step
  simp only [totalMass]
  omega

example {start finish : Nat × Nat}
    (trace : Trajectory transferStep start finish) :
    totalMass finish = totalMass start := by
  apply trace.invariant (property := fun state => totalMass state = totalMass start)
  · intro before after known transition
    exact (transferPreservesMass before after transition).trans known
  · rfl
```

Save the snippet as `Tutorial.lean` in the checkout and run
`lake env lean Tutorial.lean` after building the core. The repository's
physical example contains the same argument, along with a dimensioned
quantity example and a model-to-world bridge.
[Physical examples](../lean/GeoLeanExamples/Physical.lean)
[Trajectory and bridge definitions](../lean/GeoLean/Physics.lean)

The theorem quantifies over trajectories admitted by `transferStep`.
If you add rainfall, drainage, or a boundary exchange, include those terms
in the transition relation and prove the resulting balance for the declared
system. If you have a computed trace, show that the exact or enclosed steps
satisfy the relation used in the theorem. If you want to infer a physical
balance, state how the reservoirs and their boundaries represent the
physical system and what evidence supports that interpretation.

### Check the scope of a theoretical result

Refining a grid, extending a time horizon, and removing a regularization
parameter can each define a different limit. State the parameter domain,
what stays fixed, and the order of limits. GeoLean's regulated-model
example studies `r × c / (1 + r × c)` for regulator `r > 0` and cutoff
`c ≥ 0`. Taking `r` to zero first at each fixed cutoff gives an inner
limit of zero, and the outer limit also gives zero. Taking `c` to infinity
first at each fixed positive regulator gives an inner limit of one, and
the outer limit gives one. The theorem
`GeoLean.Dynamics.ModelRelationLimits.iterated_limits_do_not_commute`
checks the incompatible conclusions. For a geoscience model, use this
pattern to state the exact limiting claim and what convergence or
uniformity evidence it needs.
[Model relation and limit theorems](../lean/GeoLean/Dynamics/ModelRelationLimits.lean)
[Limit fixture](../tests/lean/accept/ModelRelationLimits.lean)

### Carry numerical error and model discrepancy

In one common fixed-point unit, let `physical`, `model`, and `computed`
denote the three values. `Within x y r` bounds their absolute difference
by `r`. GeoLean can combine a three-unit discrepancy with a two-unit
numerical bound as follows.

```lean
import GeoLean.Physics

open GeoLean

example (physical model computed : Int)
    (modelError : Within physical model 3)
    (solverError : Within model computed 2) :
    Within physical computed 5 :=
  Within.compose modelError solverError
```

For real outputs, `GeoLean.Analysis.discrepancy_transport` expands a model
interval `[lower, upper]` to `[lower − discrepancy, upper + discrepancy]`
when the stated discrepancy bound holds. In an application, keep the
derivation of the numerical interval and the evidence for the physical
discrepancy with the claim. `GeoLean.Quantity` can enforce consistency of
dimension exponents. Conversions of scale, axes, datums, charts, or time
conventions need their own declared transformations.
[Real interval transport](../lean/GeoLean/Analysis.lean)
[Quantities and dimensions](../lean/GeoLean/Units.lean)
[Chart and model transport replays](proof-environment.md#original-model-transport)

## Follow a controlled geoscience study

The design plan uses a small, controlled study to connect the layers. A
two-cell diffusion field supplies forcing to a coupled two-reservoir
history. Uncertain dates, affine readouts, and fossil observations constrain
two competing histories. Follow the same quantity, model and protocol
across the stages. The procedures below exercise retained formal branches
of that study. The system plan specifies a combined original-input run and
independent acceptance evidence for an installed candidate.

### Verify the discrete solve and the continuum output

The general linear argument starts with a declared solution `A u = b` and a
candidate `v`. If the operator satisfies `s × ‖z‖ ≤ ‖A z‖` for every
`z` with `s > 0`, and the checked residual satisfies `‖b − A v‖ ≤ r`,
then `A (u − v) = b − A v`. Applying stability to `u − v` and dividing
by `s` gives `‖u − v‖ ≤ r / s`. The solver
replay checks the original operator, right-hand side, candidate, requested
affine QoI, and an applicable stability witness. Its supported profiles derive
existence and uniqueness for the requested discrete equation.
[Residual theorem](../lean/GeoLean/Analysis.lean)
[Original solver certificates](proof-environment.md#original-solver-certificates)

For a physical field computed on a mesh, there is another mathematical
step. Relate the discrete field to the weak solution of the continuum
problem, then bound the requested functional of the continuum field.
In the retained mixed-boundary square, the two triangle loads are `1`
and `2`, the checked coordinate radius is `1/6`, and the discrete output
reported by the fixture is `1/12`. The continuum QoI lies in
`[-47/24, 49/24]`. Its definition uses the weak gradient and the original
cell weights. The forward replay checks the oriented vertices, cell
maps, and those weights against the request.
[Registered FEM fixture](../tests/fixtures/e2e_registered_fem/README.md)
[Registered forward publication](proof-environment.md#registered-forward-publication)

### Propagate forcing through time

The forcing registration maps the continuum interval into the slow reservoir
derivative with gain `1/2500`. Because the original interval lies within
`[-49/24, 49/24]`, the symmetric forcing radius is `49/60000`. The
registered trajectory replay checks a 32-step history with the declared
forcing and numerical errors. The forward publication also checks four
terminal intervals for the two histories, using their continuous response to
the same continuum quantity. A rigorously checked interval can be too wide
for the requested tolerance.
[Registered trajectory replay](proof-environment.md#registered-fem-and-trajectory-publication)
[Forward terminal proof](proof-environment.md#registered-forward-publication)

To follow the archived forward branch, run the development replay with the
pinned Lake project and a fresh destination. It retains Lean source, proof
objects, and named axiom results. Its controls include changing a terminal
endpoint, a mesh vertex, or a component of the original output weight.

```sh
replay_parent=$(mktemp -d)
python3 tools/replay_e2e_forward.py --lake lake \
  --destination "$replay_parent/forward-publication"
```

In the output directory, inspect `inputs/forward.json` for the checked
publication. In `report.json`, compare the history order and terminal time
with the input, then look at the hashes, independent endpoint comparisons,
and the audit for the retained proof.

Use the candidate procedure when checking your own admitted publication of
that profile. That path takes the independently selected input inventory and
request, the original role map, and an approved proof environment.
[Development and candidate replay commands](proof-environment.md#registered-forward-publication)

### Bind the observation model and infer supported histories

An observation operator says what the instrument, survey, or fossil
collection measures on its actual space and time support. A fossil count
can depend on preservation, collection, detection, classification and
censoring. Chronology has its own clock or calendar, and two samples can
share an uncertain age shift. The study carries those shared ages through
the readouts and uses the same continuum quantity across both histories.
The fitted likelihood excludes confirmation terms.

[Controlled-study observations](proof-environment.md#controlled-study-observations)

The shared-age fixture gives a concrete dependence check. A single `950 BP`
atom maps to calibration times `1/8` and `3/8`. The joint law fixes their
gap at `1/4`. Moving only the second time by `1/1600` has zero mass under
that law. Run the local registration replay to see the checked age roster,
prior weights, continuum cells, and adverse controls.

```sh
replay_parent=$(mktemp -d)
python3 tools/replay_e2e_shared_age_registration.py --lake lake \
  --destination "$replay_parent/shared-age-registration"
```

The inverse branch checks the declared likelihood products and a positive
posterior normalizer before it bounds probabilities. The identification
branch compares fitted and confirmation consequences under their prescribed
roles. When several histories remain compatible, report the supported
alternatives or an outer set. A point claim needs a realized supported value
and a warrant for uniqueness at the requested scope. An empty compatible
class calls for an explicit empty-class result.
[Registered shared ages](proof-environment.md#registered-shared-ages)
[Registered study identification](proof-environment.md#registered-study-identification)
[Two-world point and set warrants](../lean/GeoLean/Historical/IdentificationWarrant.lean)

### Carry uncertainty and assess the reported result

For a forward enclosure, start with a reference interval `[l, u]` under
the declared input law. Suppose the reference can fail on event `Eref` and
the numerical trace can fail on event `Eexec`. Outside their union, the
trace adds at most the sum `r` of its checked error radii, giving
`[l − r, u + r]`. The success probability is at least
`1 − P(Eref ∪ Eexec)` under the joint law. Use an applicable bound for the
union and keep reused events identified.

The continuous joint-execution fixture uses the same uniform draw for
the input and numerical increments. The reference fails on a left tail
of mass `1/5`, and the execution fails on a disjoint right tail of mass
`1/10`, reused by several error channels. The output lands in the target
interval with probability `7/10`. Multiplying the marginal success
probabilities gives `18/25`, which exceeds the actual coverage.
[Forward coverage theorem and replay](proof-environment.md#forward-execution-and-confidence)
[Joint-execution fixture](../tests/fixtures/forward_joint_execution/README.md)

Choose the probability statement to match the task. A frequentist coverage
theorem refers to repetitions of the specified procedure, including its
sampling, selection and stopping rules. Membership in one realized interval
is a separate proposition. A posterior bound depends on its prior, likelihood
and positive normalizer. A robust bound ranges over every law in the
declared ambiguity class and needs a witness valid over its full support.
Statistical or UQ claims can retain their mathematical guarantees while the
evidence that those laws describe a field application remains open.
[Coverage and realized intervals](proof-environment.md#event-risk-and-realized-intervals)
[Continuous posterior and global dual](proof-environment.md#continuous-posterior-and-global-dual)

### Compose claims from the same study

The controlled-study graph links solver and FEM, coupled dynamics,
chronology, fossil likelihood, forward UQ, inverse UQ, identification,
and statistical coverage. The graph binding checks the requested root,
candidate and source identities, branch receipts, and direct dependencies.
The scientific composition also needs each branch's proved proposition and
the rule that derives the selected conclusion. A substituted receipt or a
missing dependency can invalidate the composition even when an upstream
root is still reachable.
[Controlled study proof graph](proof-environment.md#controlled-study-proof-graph)

## Validate a prediction with observations

Consider a flood depth and inundated area forecast. Before opening
confirmation outcomes, freeze the target footprint, issue time, forecast
horizon, water and terrain datum, depth threshold, method, tolerances and
sampling units. Map predictions and observations to the same supports.
Identify which gauge readings, terrain surveys, calibration measurements, and
pixels share error or lineage. Record missing and one-sided measurements
with their meaning.

The co-datum flood fixture shows the formal side of that comparison.
Water and bed elevations enter the nonlinear depth calculation
`max(water − bed, 0)`. Inundated area depends on whether the depth passes
the adopted threshold over the relevant patches. A common instrument or
bed reading can affect several contrasts. The checker keeps the shared
evidence, signed covariance, depth bands, extent, and conditional family
risk, with explicit premises for spatial coverage, error semantics, and
the forecast enclosure.
[Flooding R03 observation replay](proof-environment.md#flooding-r03-co-datum-observation)

For the application, collect the independent evidence that supports those
premises and use the frozen comparison to assess the actual predictions.
Retrospective reconstruction, forecast, and scenario projection require the
design and evidence appropriate to each. Moving a result to a new catchment,
averaging scale, or flood regime adds a transfer obligation. For example,
the retained transfer fixture establishes a conditional upper bound of
`6/5`, which meets a tolerance of `6/5` and leaves a tolerance of `11/10`
unresolved. Report numerical error, measurement uncertainty, model
discrepancy, and adequacy for use with their own evidence.
[Conditional validation transfer](proof-environment.md#conditional-validation-transfer)
[Calibration and prediction composition](proof-environment.md#calibration-and-prediction-composition)

## Choose a replay

Use a recipe for the exact claim profile and the original inputs it names.
The replay reference lists the required files, environment, commands, and
scope of the retained evidence.

| What you need to check | Where to start |
| --- | --- |
| Strict JSON input or the typed objects reachable from a selected root | [Canonical bytes](proof-environment.md#original-canonical-json-bytes) and [typed object graphs](proof-environment.md#original-typed-object-graphs) |
| An exact mathematical statement request or the assumptions of a selected proof | [Exact statement requests](proof-environment.md#exact-statement-requests) and [assumption receipts](proof-environment.md#original-assumption-receipts) |
| A discrete solve or continuum output tied to a registered trajectory | [Solver certificates](proof-environment.md#original-solver-certificates) and [registered FEM](proof-environment.md#registered-fem-and-trajectory-publication) |
| An actual joint execution, posterior, or robust upper bound | [Forward execution](proof-environment.md#forward-execution-and-confidence) and [continuous posterior and global dual](proof-environment.md#continuous-posterior-and-global-dual) |
| Observation, calibration, discrepancy, or transfer evidence | [Quantitative covariance](proof-environment.md#quantitative-covariance-witnesses) and [validation transfer](proof-environment.md#conditional-validation-transfer) |
| Several typed claims or the roots of a complete study | [Original composed proof programs](proof-environment.md#original-composed-proof-programs) and [controlled study proof graph](proof-environment.md#controlled-study-proof-graph) |

### Example of an exact statement request

From the repository root, use the pinned Lake project to replay the
archived Taylor witness.

```sh
replay_parent=$(mktemp -d)
python3 tools/replay_exact_method_request.py --destination "$replay_parent/w06-replay"
```

The replay binds the request to `200 ≤ exp(165649/31250)` with an empty
context and assumption list. It accepts equivalent whitespace and object
field order and refuses changes to the bound, argument, units, symbol,
context, or root selector. Read `replay.json` for the compiler revision,
original input digests, selected root, named axiom audits, and request
verdicts. The output directory also contains the Lean source, objects
and logs. This exact-request pattern also applies to formalizing a claim
from a paper. Preserve its definitions, domain, quantifiers, assumptions
and conclusion when mapping it to a theorem.
[Replay procedure and handoff](proof-environment.md#exact-statement-requests)

## Interpret replay evidence

1. **Identify the original inputs and request.** A source-bound replay
   starts from original files and the selected statement or root. For a
   typed graph the checker resolves references and dependencies, and the
   host measures the exact digest preimages required by the recipe.
   [Original typed object graphs](proof-environment.md#original-typed-object-graphs)
2. **Read the proposition and its assumptions.** Find the exact target,
   model, scope and remaining premises. In a composed proof, a cut
   discharges its matching hypothesis only when the proof of that
   hypothesis supplies the needed context. A circular replacement can
   leave the original hypothesis active.
   [Assumption receipt example](proof-environment.md#original-assumption-receipts)
3. **Read compiler and axiom evidence.** For an approved bundle, supply
   the independently recorded manifest digest. Owned kernel replay
   compiles a verifier-owned template for the input and records the
   proof source and object identities and named axiom results. The policy
   permits `propext`, `Classical.choice`, and `Quot.sound`.
   [Proof environment setup](proof-environment.md#export-and-restore)
   [Axiom policy](../geolean/core/lean_audit.py)
4. **Match the formal result to the application.** Record the evidence
   for sampling, physical discrepancy, observation and other premises
   alongside the checked conclusion. For a SciCert candidate, publish
   the scoped proof and audit against the selected request and original
   inputs. SciCert consumes it together with the empirical and execution
   records for the intended-use decision.

## Apply the workflow to other geoscience problems

Start from the scientific claim and its applicable obligations. These
examples illustrate the range of models and evidence the design is
intended to support. Check the exact model, regime, formal proof, and
independent evidence for the case you intend to use.

| Pilot branch | Example formal question | Example independent evidence |
| --- | --- | --- |
| OneStrata | Which age-depth and historical alternatives satisfy hiatus, reworking, and fossil observation constraints? | Independent dated sections, collection holdouts, and observable historical consequences. |
| Flooding | Is water exchanged conservatively across channel, floodplain and groundwater, and what depths or extents are enclosed? | Datum-matched gauges, water marks, inundation imagery, and issue-time forcing. |
| Carbon cycle | Does a coupled stock and flux budget close in a common carbon basis with declared disturbances and exchanges? | Independently calibrated stocks, fluxes, tracers and geological constraints. |
| Oil extraction | What pressure and phase-rate bounds survive uncertain flow properties and changed well controls? | Withheld well histories, pressure and phase-rate observations, and operating records. |
| Mineral excavation | How do staged excavation, supports and dewatering constrain deformation and fluid transport? | Assays, material tests, deformation measurements and groundwater or chemistry observations. |
| Wildfire | What spread or arrival-time enclosure follows under the declared ignition, fuels and weather? | Timed perimeters, arrival measurements, issue-time weather, and whole fire and no-fire holdouts. |
| Harmful algal blooms | What species, toxin and exposure bounds follow from transport and reaction under the declared conditions? | Species and toxin assays with detection limits, flow and nutrient profiles, and harmless or no-bloom controls. |
| River formation | Does water and sediment balance hold as channels move, branch or change topology? | Independent geomorphic balances and withheld spatial or temporal observations. |
| Reservoir formation | Which burial, maturation, migration, and trapping histories are compatible with the stated data? | Independent chronology, history, flow, and structure observations that distinguish alternatives. |

For coupled studies, treat a transfer as a claim with its own evidence.
For example, carrying river nutrient and sediment flux into a receiving-water
bloom model requires matching support and units, an applicable interface
balance and error bound, and preservation of shared uncertainty. If the
receiving model feeds back to the source, specify that direction of coupling
too. Keep the endpoint requests and dependencies available for replay.

The same approach applies outside the pilot list. A seismology claim
could specify a wave equation, receiver geometry and arrival-time QoI,
then request a bound for the computed arrival and compare it with calibrated
recordings. A geodesy claim could specify a frame transformation, a
displacement estimator and its covariance on exactly the observation support.
These are examples of how to specify a new application. Support depends on
the availability of the needed formal definitions, proof profiles or
witnesses, and empirical evidence.

## Develop a proof or replay

1. **Fix the proposition.** Give the exact data or variables, mathematical
   model, target, domain, units, assumptions and evidence needed for the
   intended conclusion. For a source-bound claim, identify the original
   request and the producer artifacts or observations the theorem uses.
2. **Find the closest reusable result.** Start in
   [Scientific](../lean/GeoLean/Scientific) or [General](../lean/GeoLean/General)
   for context and targets, [FEM](../lean/GeoLean/FEM) and
   [Dynamics](../lean/GeoLean/Dynamics) for computation,
   [Statistics](../lean/GeoLean/Statistics) and [UQ](../lean/GeoLean/UQ)
   for laws and uncertainty, and [Validation](../lean/GeoLean/Validation)
   and [Historical](../lean/GeoLean/Historical) for observation and
   inference. [Wire](../lean/GeoLean/Wire) and [Proof](../lean/GeoLean/Proof)
   cover original inputs and composition.
3. **Check the scope with a positive and an adverse case.** Choose a
   control that changes a meaningful premise or input, such as the datum,
   mesh orientation, requested quantity, independent sample roster,
   chronology transform, or error allocation. Audit the named declarations
   and record the results.
   [Accepted fixtures](../tests/lean/accept) ·
   [Rejected fixtures](../tests/lean/reject) ·
   [Named axiom audit](../tests/lean/AxiomAudit.lean)
4. **Keep evidence available for replay.** Record the proposition,
   residual premises, exact input, proof, object and environment identities,
   and observed outcome. Use the named SciCert intake when the result is
   intended for an integrated candidate.

When extending GeoLean to a new method, start with its mathematical
definition and prove the property you need using Lean and Mathlib. If the
method will check external computations, define the witness data and a
checker for the admitted profile. Prove a soundness theorem that turns
acceptance of the original request and witness into the declared
proposition, with any application premises explicit. For example,
`GeoLean.General.SolverReplay.replay_sound` connects a decoded operator,
candidate, stability witness, and query to the checked error result. This
pattern lets the producer use a specialized numerical code while GeoLean
checks the stated property of its output.
[Solver replay and soundness](../lean/GeoLean/General/SolverReplay.lean)

The standalone check command is `python3 tools/check_lean.py`. The Python
runtime lives under `geolean/core`, and replay commands live in `tools`.
The research import list records additional upstream work with known
elaboration errors. Use the standalone imports or the scoped recipe as the
starting point for a proof you intend to replay.
[Lean check instructions](../README.md#build-and-check)
[Python runtime](../geolean/core)
[Replay tools](../tools)
[Research imports](../lean/GeoLean/Research.lean)
