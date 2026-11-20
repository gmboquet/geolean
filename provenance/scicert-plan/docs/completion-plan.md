# Completing the scientific certification system

The [implementation plan](implementation-plan.md) gives the tasks, commands, owners and acceptance tests.
Use this document for the detailed scientific requirements and the dated project records.
The [work ledger](../release/work-items.json) specifies each work item's obligations.
The [completion contract](../contracts/project-completion.json) specifies the release scope and the final gates.

## Execution handoff for 19 November 2026

Start with the [checkout procedure](implementation-plan.md#prepare-the-checkout).
For a task in progress, use the [work item procedure](implementation-plan.md#select-a-work-item).

### What can be reused

The installed checker can replay claims for specified source programs. It has also run 14 historical cases across nine pilot branches.
All 55 work items still require qualification. [Evidence by subject](implementation-plan.md#what-can-be-reused)

### Next deliverables and their exit tests

The first four assignments cover the release ledger, bounded loops, the controlled scientific study and new field inputs.
Each assignment has a starting input and an exit test. [Task procedures](implementation-plan.md#next-deliverables-and-their-exit-tests)

### From these deliveries to final acceptance

A scientist must be able to certify a new claim within the stated conditions of use.
An independent user must be able to repeat the result from the original inputs.
The host must verify this capability across the required portfolio for one release candidate. [Release procedure](implementation-plan.md#from-these-deliveries-to-final-acceptance)

## Required full scientific programming language

The [version 1.0 language specification](scientific-language.md) defines the required authoring language.
Its [grammar](../specification/scientific-language.ebnf) and [conformance matrix](../specification/scientific-language-conformance.json)
map 118 specification requirements to the existing 16 LANG checks.
The source examples describe the target design. They do not establish current implementation or qualification.
Keep the current version 0.1 semantics unchanged during implementation.

The [frontier research review](reviews/2026-11-13-frontier-research-review.md)
adds eight mandatory controls under the existing LANG gates: exploratory model
revisions, bounded adaptive graphs, physical interaction, inference targets,
derivative meaning, model/limit relations, long-horizon targets and quantum
measurement. Each needs delivered typed interfaces and actual installed
positive/adverse/reference evidence. The exact counterexamples explain the
requirements; they do not establish implementation. A new hypothesis may run
under an authorized exploratory protocol while its scientific adequacy remains
unresolved. The same exception never permits unsupported primitive semantics
or unearned certification.

The [dogfood review](reviews/2026-11-13-language-dogfood-review.md) exercised
eight current-language kernels, seven target studies and the existing certificate
routes. The [reproducible suite](../examples/language_dogfood/README.md) records
working calculations and explicit gaps. Grammar recognition and expected
unsupported outcomes do not establish language completion.

Close [DF01–DF07](../examples/language_dogfood/acceptance.json) under the existing
LANG owners. First deliver exact typed interfaces and input recipes, independent
claim targets, and the installed source-to-certificate bridge. In parallel,
complete scheduled scientific methods, measurement identities and reproducible
runtime evidence. The earliest complete study must include actual numerical,
statistical and observation evidence, independent replay, and a valid-format
scientific negative. RSI then consumes its adopted evidence and comparison
policy. Keep the full Earth, nine-pilot and cross-science acceptance scope.

The [adversarial design review](reviews/2026-11-13-language-design-review.md) requires
source coverage for **all 100 Earth Challenge tasks, 161 components, and 63
detailed subtests**. The nine pilots remain mandatory demonstrations. They do not
limit language coverage. The [Earth language inventory](../specification/scientific-language-earth-coverage.json)
binds complete corpus content and assigns a separate source and reference path to
each task. W52-LANG01 consumes actual encodings, checked compilation, reference
execution, adverse controls, and domain review. W55-LANG01 rejects missing or
unsupported required encodings. Inventory counts and hashes alone cannot pass.

Prepare all task encodings concurrently against versioned interfaces. Keep
physics, statistical methods, observations, syntax, semantics, and compiler proofs
on their existing parallel tracks. Only acceptance waits for their actual
evidence. The design adds 79 conformance groups without replacing the original
48 language scenarios or any scientific requirement.

The core scope is **all scientific disciplines**, with typed domain libraries and
admitted evidence profiles. Earth Challenge is the first complete portfolio.
The [cross-science contract](../specification/scientific-language-cross-science.json)
also requires real astronomy, biology, and chemistry demonstrations through the
same installed pipeline, plus a pure-mathematics authority control. Each real
case needs a useful positive, a plausible scientific negative, independent
observations and domain review, and a scientist authoring trial. The assurance
plan separates code verification, solution verification, validation, uncertainty,
and adequacy for the stated use. New disciplines cannot grant themselves proof
authority or require a fork of the trusted core.

Prepare these domain cases concurrently with Earth work. PP01–PP09 provide the
existing typed interfaces and evidence methods; PP10 assigns separate data,
source/producer, and independent-reference paths and integrates the results.
Acceptance consumes the required evidence without introducing a whole-project
preparation barrier. These are mandatory delivery requirements, not claims that
all disciplines are already supported.

The [second science-coverage review](reviews/2026-11-13-science-coverage-review.md)
requires support for **18 submission routes, 20 verification aspects, 14 scientific
mechanism controls, and six cross-route controls**. The [coverage contract](../specification/scientific-solution-coverage.json)
includes derivations, proofs, symbolic answers, existing code/notebooks, supplied
results, services, learned models, measurements, experiments, inverse explanations,
designs, syntheses, qualitative arguments, negative/partial results, streams,
restricted evidence, and combinations. Users need not rewrite these submissions
in native SciCert source. An admitted interpretation and typed evidence route
must preserve their actual meaning and scientific limits.

Every case must resolve its applicable verification aspects from the claim,
methods, operations, and evidence dependencies. A different file format cannot
remove scientific obligations. Valid impossibility or counterexample results
can be certified without inventing a feasible solution. An imported result can
receive an independent numerical certificate without fabricating its execution
history. Qualitative and synthesis claims use an explicit evidence-assessment
form, without invented numerical predictions.

W51 delivers adapters and evidence boundaries; W52 consumes installed route,
mechanism, and interaction demonstrations; W54 independently reviews them; W55
requires their actual semantic closure. The existing type, language, numerical,
statistical, observation, policy, and runtime owners provide their interfaces.
Prepare the shards concurrently with independent references. Aggregate completion
gates consume shard evidence and must not become prerequisites for those shards.

Keep the existing first real end-to-end demonstration on its current delivery
path. Use that adopted case to exercise native, external-workflow, and
supplied-result intake first, while other routes prepare concurrently. Reuse
the case to check format consistency, without counting its copies as independent
scientific observations. Broad portfolio acceptance remains a separate final gate.

The [application-boundary review](reviews/2026-11-13-application-boundaries-review.md)
adds six controls under the same owners: relativistic causal/coordinate semantics,
discovery significance and identification, exact formal challenge targets,
transport from validation conditions to intended use, honest capability/authority
reporting, and measured RSI gain. These controls also correct conflicting-constraint
handling so an infeasibility proof remains a valid scientific result. They prepare
concurrently and feed the existing acceptance gates; they do not create another
whole-package start dependency.

Lean remains the formal proof foundation within GeoLean. SciCert supplies the
scientific interpretation, evidence, runtime, uncertainty, qualification, and RSI
evaluation infrastructure around it. Pure theorem checking can already use Lean
with a suitable secured evaluator. SciCert is a required project implementation
of broader scientific certification, not a uniquely necessary logical foundation
or a guarantee of scientific progress. Claims of domain support must expose
representation, execution, formal evidence, empirical support, and use-specific
qualification separately.

**The project is incomplete without the full scientific programming language.**
This is a required implementation track, not a later usability improvement.
[contracts/scientific-language.json](../contracts/scientific-language.json) fixes
the scope; the canonical ledger adds **16 open LANG checks across 14 existing
W-items, with 48 planned positive/negative/reference acceptance scenarios**.
No implementation or scientific qualification status is advanced by this plan.

The language must express scientific values and physical units/frames/time;
fields, states, equations, constitutive laws, boundary conditions and multiscale
coupling; datasets, calibration, missingness and observation operators; functions,
modules, branching, iteration and parallel experiments; probability laws,
sampling/inference, selection/stopping and risk; independent validation and scoped
claims. General computation needs explicit effects and bounded/termination/resource
contracts. This is a usable programming language for the required scientific
portfolio, not a promise to certify arbitrary computations or every physical theory.
Normal scientific authoring must not require hand-written certificate JSON or Lean.

| Required check / owner | Concrete deliverable | Acceptance prerequisites |
| --- | --- | --- |
| W38-LANG01 / PP01 | Scientific type/effect system and Lean denotations: arrays/tensors, fields, units/frames/time, datasets, laws and scientific functions | None; start immediately |
| W39-LANG01 / PP02 | Versioned grammar, parser/AST, name resolution, formatter and source diagnostics | None; start immediately |
| W39-LANG02 / PP02 | Operational/denotational semantics, executable reference interpreter and type/effect safety proofs | W38-LANG01 |
| W39-LANG03 / PP02 | Verified source-to-IR-to-execution/claim compilation, with pass proofs or proven translation validation | W38-LANG01, W39-LANG01, W39-LANG02 |
| W40-LANG01 / PP08 | Versioned modules, extension admission, imports and explicit historical compatibility | W38-LANG01 |
| W43-LANG01 / PP04 | Executable equation/model/coupling bindings with numerical/model correspondence and error obligations | W38-LANG01, W39-LANG02, W40-LANG01 |
| W44-LANG01 / PP05 | Executable statistical/inference procedures with law, dependence, risk and total-procedure bindings | W38-LANG01, W39-LANG02 |
| W46-LANG01 / PP07 | Executable observation/calibration/validation programs retaining empirical authority and historical ambiguity | W38-LANG01, W39-LANG02 |
| W49-LANG01 / PP08 | Workflow effects, all-attempt provenance, concurrency/retry/resume and RSI holdout custody | W38-LANG01, W39-LANG02, W40-LANG01 |
| W50-LANG01 / PP09 | Bounded runtime, cache/checkpoint/schedule semantics and independent-host replay | W39-LANG02, W49-LANG01 |
| W51-LANG01 / PP10 | Typed foreign interfaces to real models, solvers and services, including OneStrata | W38-LANG01, W39-LANG02, W40-LANG01 |
| W48-LANG01 / PP02 | Installed source authoring → compilation → execution → certification → explanation/replay workflow | W39-LANG03, W40-LANG01, W43-LANG01, W44-LANG01, W46-LANG01, W50-LANG01, W51-LANG01 |
| W53-LANG01 / PP10 | Language reference, examples, diagnostics/tooling and complete compiler/runtime distribution | W48-LANG01 |
| W52-LANG01 / PP10 | Real source programs and fresh-input certification for all nine pilot branches and required links | W53-LANG01, W52-PIL02 |
| W54-LANG01 / PP10 | Independent language/compiler/native-proof and real scientific usage review | W39-LANG03, W50-LANG01, W52-LANG01, W53-LANG01 |
| W55-LANG01 / PP10 | Semantic full-language completion gate consumed by W55-PIL01; every W55 obligation evaluated nonrecursively | W54-LANG01 |

The prerequisites above govern **acceptance**, not task start. Existing package
CORE/REFERENCE and case tasks implement their assigned language integrations;
six additional PP02 tasks split syntax, semantics and compilation into build and
independent reference work. Detailed tests and future output paths are in each
[package dispatch](parallel-work-plan.md#parallel-scientific-language-track) and
the canonical check's `planned_test_files` and `acceptance_tests`.

### Syntax, execution and compilation acceptance

**Syntax (W39-LANG01):** parse and format scientist-authored programs for every
required construct family; preserve AST meaning and deterministic import
resolution. Exercise precedence/scope, affine units, Unicode confusables,
malformed quantities, duplicate bindings, import cycles/path escapes and resource
limits with source-position diagnostics. Compare an independent grammar/AST
oracle and fuzz corpus. GeoLean must prove parser soundness and bounded
completeness for the admitted grammar; round-trip tests alone do not close this.

**Execution (W39-LANG02):** run pure functions, data transformations, bounded loops,
conditional/parallel simulation ensembles and an adaptive statistical procedure.
Compare independently derived small-step traces and exact tractable probability
laws; kernel-check semantic safety/correspondence. Reject or explicitly classify
dependent-write races, omitted failed draws, success-conditioned sampling, repeated
holdout access, hidden scheduling effects and exhaustion/cancellation. A repeated
seed is a replay check, not proof of the required distributional semantics.

**Verified compilation (W39-LANG03):** bind original source bytes and module closure
through AST, typed/effect-checked IR, execution plan and certificate roots. Every
admitted transformation needs a GeoLean-checked semantic-preservation/refinement
proof, or per-compilation translation evidence checked by a proven validator.
Retain units/frames/time, physical targets and boundaries, probability laws,
selection/stopping/effects, numerical error, empirical assumptions and source maps.
Mutate IR, laws, loop bounds, holdout paths and proof bindings; attempt unsupported
floating-point reassociation and direct host-check bypass. These must fail or
remain explicitly unqualified. Independent interpreter/compiled comparisons,
analytical references and native proof replay are all required; differential tests,
matching hashes and proofs about emitted JSON alone are insufficient.

### Fast first source-to-certificate demonstration

Pin provisional AST/type/effect/trace/proof interfaces immediately. Build the
smallest scientific source program that includes actual data/observations, a
model/producer call, a statistical procedure, validation and a claim. Integrate
it through the installed interface as each component arrives; use the earliest
data-ready pilot with supported required methods. A small tractable example can
test the interpreter and compiler while real pilot acquisition proceeds. It
cannot replace a real demonstration or close the portfolio.

For every branch, the required future entry point is
`examples/pilots/<case>/language/main.sci`, with a dedicated
`tests/test_language_case_<case>.py` suite: OneStrata, flooding, carbon, oil
excavation, minerals, wildfire, HAB, river formation and reservoir formation.
The `.sci` extension is a planned artifact convention; W39 must still freeze the
grammar. Programs expose scientific intent and the executed protocol; hiding the
investigation in one opaque script call is insufficient. Existing positive,
adverse-control, fresh-input, required-regime, linked-physics and independent
review criteria remain. A new user must author/modify a program and replay its
certificate without editing generated JSON, receipts or Lean.

### Completion evidence and preserved scope

LANG-CONTRACT, LANG-EXECUTE, LANG-VERIFY, LANG-USE and LANG-COMPLETE are scoped
evidence milestones, not serial package barriers. W55-LANG01 consumes the entire
language dependency closure and is required by W55-PIL01. The P0 semantic
acceptance-engine repair must validate these actual artifacts, including W55's
own language obligation, without recursively requiring its terminal decision.
Labels, signatures and empty artifacts cannot establish compilation or usage.

The full existing PIL/SCI/RSI/E2E/USE, scientific regime/linkage, historical
inference and release requirements remain. GeoLean proves the formal language
and compilation claims inside SciCert; model fidelity, empirical validation and
training/production eligibility retain their separate gates. `make plan` checks
planning coverage, ownership, dependencies and hostile plan mutations only.
It does not establish a working language or verified compiler.

## SciCert system and GeoLean subsystem

**SciCert is the full scientific certification system. GeoLean handles Lean
formal verification within SciCert.** SciCert integrates simulation verification,
empirical validation, statistical evaluation and uncertainty, mathematical
evidence, provenance, evidence composition and intended-use qualification.
GeoLean supplies the Lean definitions, theorem libraries, source-to-claim
correspondence, numerical/statistical/mathematical proofs, proof composition,
kernel replay and proof-environment/axiom audits used by that system.

The [architecture](architecture.md#scicert-and-geolean) and the completion
contract's `architecture` section define the boundary. A formal theorem retains
its assumptions; observations, calibration, sampling/selection and physical
adequacy require their own evidence. GeoLean does not independently admit
profiles, validate physical models or authorize qualification, training or
production. The public `scicert` package/API/CLI, certificate formats and
`SciCert.*` Lean namespaces remain unchanged.

W38–W55 now have explicit `architecture_responsibilities` in the canonical
ledger, linked to their existing acceptance checks. W38/W39 bind shared scientific
types and source meaning to Lean; W41–W45 implement simulation/statistical/UQ
contracts and their formal proofs; W46/W47 retain empirical authority and
identification limits; W48 composes the complete evidence graph; W50 supplies
the qualified host runtime and GeoLean replay/audits. W40/W49 retain admission
and campaign policy, while W51–W55 integrate producers, real pilots, distribution,
review and full-system acceptance. No new work item or serial subsystem release
gate is introduced.

Keep the [46-task baseline plus six language tasks in the parallel dispatch](parallel-work-plan.md#maximum-concurrency-task-dispatch):
data, producer, observation, statistical, reporting and GeoLean tasks all begin
against existing versioned interfaces. Consume scoped formal handoffs as soon
as they arrive. Completing GeoLean is not a prerequisite to starting the rest
of SciCert; accepting an integrated formal claim still requires its actual
proof and all applicable empirical/statistical evidence. Existing owners, paths,
acceptance dependencies, readiness and qualification statuses are preserved.

Boundary acceptance uses the existing checks: reject a proof for changed
inputs/targets/assumptions; preserve conditional theorem scope when field or
sampling premises lack evidence; reject missing native evidence or unauthorized
proof environments; and require the full scientific pipeline even when all
applicable Lean checks pass. Naming this subsystem establishes no new capability.

## Completion means usable certification for every required pilot

The required deliverable is an installed **SciCert system, including GeoLean,
that can certify fresh scientific claims** for OneStrata, flooding, carbon cycle,
oil extraction, mineral excavation, wildfire, HAB, river formation and oil
reservoir formation within qualified model/data/regime and resource envelopes.
Prepared demonstrations, proof libraries, rejected candidates and a coverage
spreadsheet are necessary evidence but cannot alone complete this deliverable.

The [14 November pilot runs](../examples/pilots/README.md) exercised one installed
wheel across all nine branches. W52 records the measured endpoints and controls
under development progress. Scientific qualification and training eligibility
remain open.

The [capability review](../release/pilot-capability-gap-review-2026-11-12.json)
identified six gaps and assigned explicit closure. All nine case contracts now
require regime coverage, prediction/reconstruction origin, independent sampling
units, endpoints, controls, uncertainty and frozen decision rules. The original
five pilots have the same explicit requirements as the four additions.

### What a user must be able to do after completion

1. Install the released package on a clean host, provision the documented data,
   producer and GeoLean runtime dependencies, and inspect the qualified capability
   catalogue: exact claim types, models, regimes, scales/horizons, data support,
   version identities, useful tolerances, resource limits and intended use.
2. Supply a previously unused real input and a precise claim through the public
   API/CLI. The workflow checks applicability, executes or binds the real producer,
   constructs witnesses and runs the complete applicable verification chain.
3. Receive both a machine-readable certificate and an explainable report of
   simulation/numerical, formal, statistical and empirical evidence, assumptions,
   uncertainty, unmet obligations and intended-use qualification. These layer
   verdicts stay separate. A conditional theorem can be valid while physical
   qualification remains unmet; full scientific success needs every required layer.
4. Independently replay the certificate from original inputs and pinned assets.
   A different target, model/service version, calibration, regime or trust state
   triggers dependency-aware invalidation and revalidation where required.
5. Obtain useful failures for a scientifically wrong but well-formed prediction,
   corrupted evidence, unsupported input, missing observation/statistical premise,
   unavailable service or exhausted resources. None is converted to success.

For **every case**, a fresh independent user must produce at least one useful
positive scientific certificate on an independently prepared real input cohort,
plus the adverse controls, through the installed workflow without manually
editing witnesses or receipts. This is a minimum usability check. Scientific
validation additionally requires the domain-adopted independent sample size,
power/calibration and uncertainty criteria across **every required regime cell**.
The frozen case protocol determines meaningful numerical values before
confirmation; placeholder thresholds, excessively broad intervals and inadequate
independent data leave capability unestablished.

### Five capability closeout gates

| Check and owner | Concrete deliverable and acceptance | Acceptance prerequisites |
| --- | --- | --- |
| W40-PIL02 / PP08, with case DATA and method owners | Versioned support charters and profile schema for all nine cases; quantitative claims/regimes/data/criteria and measured witness/proof feasibility at representative sizes. Reject placeholders, missing mandatory regimes or a producer unable to generate its required witness. | W40-PIL01, W52-PIL01 |
| W48-PIL02 / PP02 | Public fresh-input certification and layered verdicts; exact claim/proof/data bindings, independent replay and rejection of scientifically wrong valid-format candidates. | W48-PIL01, W40-PIL02 |
| W49-PIL02 / PP08 | Certificate/capability invalidation and revalidation after dependency or trust changes; confirmation-custody and revoked/exposed RSI reward controls. Historical proofs retain their original scope. | W49-PIL01, W40-PIL02 |
| W53-PIL02 / PP10 and all case DELIVERY tasks | Fresh independent user/clean-host qualification for every case and a release capability matrix linking every regime/profile to real producer, native, statistical, empirical, reference and review evidence. | W53-PIL01, W52-PIL02, W48-PIL02, W49-PIL02 |
| W55-PIL02 / PP10 | Semantic final acceptance that validates actual evidence and all required check roots, including W55's own nonrecursive obligations. Authentic signatures, hashes and `ESTABLISHED` strings alone cannot pass. | W54-PIL01, W48-PIL02, W49-PIL02, W53-PIL02 |

W54-PIL01 requires W53-PIL02. W55-PIL01 requires W55-PIL02.
Evaluate the lower-level evidence first. Derive W55's own results before authenticating the final decision.
An earlier evaluator returned `COMPLETE` for an empty JSON artifact and an unmet W55-PIL01.
Retain this case as a regression. The current evaluator checks W55's row.
The unimplemented validators and missing field evidence still block release. [Current repair](#next-deliverables-and-their-exit-tests)

The machine-readable contract is
`contracts/pilot-support.json#/capability_acceptance`. Its planned capability
matrix is `release/pilot-capability-matrix.json`; each case owns
`data/support-charter.json`, `data/fresh-input-protocol.json` and a
`delivery/certify.py` example client of the shared installed API. These are
required future artifacts, not claims that the files or certification commands
already exist. Keep OneStrata's black-box service/uncertainty semantics explicit;
validating exported predictions does not establish unobserved network internals.

### Immediate P0 fix: semantic completion checking

AR01–AR05 below specify the original acceptance repair in W55-PIL02. The
graph evaluator, selected semantic validators, release binding and CLI exist.
Resume from the [19 November handoff](#next-deliverables-and-their-exit-tests)
to reproduce the combined A02 and pilot replay. Continue with the remaining validator coverage. Full
qualification consumes the existing pilot prerequisites.

| Stage | Implementation and owner | Required exit |
| --- | --- | --- |
| AR01 | PP10 retains the signed-empty-artifact/unmet-W55 regressions and rejects unvalidated evidence; PP02 REFERENCE supplies independent cases. | The reproduced false-completion path is blocked with an explicit reason; a legitimate positive path remains. |
| AR02 | PP02 implements a typed acceptance-evidence schema/dispatch. PP03–PP09 supply actual numerical, coupled, statistical/UQ, empirical, admission/trust and runtime validators concurrently. | Every check uses an admitted host-selected validator and source-bound result; unknown validators, caller code and echoed verdict fields cannot establish a check. |
| AR03 | PP10 evaluates the complete check graph with PP02's bindings and independent graph audit. | Every W55 A/PIL/SCI/RSI obligation is derived or blocked. Only the terminal acceptance/assurance reports are excluded from prerequisite inputs; W55 itself is not skipped. |
| AR04 | PP10 binds the derived semantic result to immutable evidence and current candidate; PP08/PP09 provide current trust/runtime checks. | Release authorization covers the semantic-result/evidence closure; signatures cannot override failed semantics or stale bindings. |
| AR05 | PP10 integrates installed CLI, version compatibility and atomic reports; PP02/PP09 references audit and replay them. | Exit 0 means authorized semantic completion, exit 1 means incomplete, and exit 2 means invalid input. No stale success can masquerade as a failed run's current report. |

Maintain the existing host dispatch in `scicert/evidence/semantic_validators.py`,
the evaluator in `scicert/evidence/final_acceptance.py` and the CLI in
`tools/check_project_acceptance.py`. Reconcile the originally planned schema
and dispatch paths with these interfaces when completing AR02. Host policy
selects the expected candidate, contract, ledger and registry. The scientific
validators consume the source evidence for the selected claim.

W55 evaluation has a nonrecursive order: validate lower-level evidence, evaluate
its own predicates and independent engine-validation evidence, derive the
semantic prerequisite result, authenticate project authorization, then write
`release/project-acceptance.json` and `release/assurance-case.json`. The final
report and signature do not prove themselves. Old records remain inspectable
at their original scope; metadata-only inputs cannot qualify under the current
contract. Preserve existing empirical/domain and technical-review policies.

The ten named regression cases **AR-T01–AR-T10** cover signed empty evidence,
unmet W55 checks, unknown/duplicate validator inputs, wrong claim semantics,
missing premises/cyclic dependencies, stale bytes/trust, a legitimate
nonrecursive positive, legacy/authorization failures, CLI/report failures and
the complete nine-case consumer. Run them through actual validators and the
installed caller, with independent expected results. They extend the existing
W55-PIL02 scenarios and do not create another serial release gate. W55-PIL02
stays open through the full set of qualified validators, installed replay and
independent review on the same candidate.

### Parallel delivery and remaining scientific risk

Keep all **46 baseline tasks**, alongside the six language tasks (52 total). PP08 starts support charters and lifecycle contracts;
PP02 starts capability selection and verdict composition; PP10 implements the
semantic acceptance consumer early, using scoped handoffs from each case.
Every case DATA/PRODUCER/DELIVERY triple prepares fresh-input qualification in
parallel with GeoLean, numerical, statistical and empirical method work.
Independent REFERENCE tasks develop wrong-candidate and change-impact controls.
Probe expensive witness/proof workloads early to expose feasibility blockers.
Final portfolio dependencies never become whole-package start barriers.

No paper plan guarantees that all scientific or numerical research will succeed.
Missing data, unachievable useful bounds, unavailable witnesses, inadequate
statistical evidence or an unresolved correctness finding keeps the required
capability open; it cannot be renamed unsupported and counted complete. The
policy `earth_scientific_solutions_required=0` avoids declaring Earth questions
solved by administrative acceptance; it does **not** waive any of these nine
pilot capabilities. Qualification applies to the declared claims and supported
regimes. Production authorization remains a separate decision.

## Required pilot physics, models and data

**OneStrata, flooding, the carbon cycle, oil/mineral extraction, wildfire
prediction, harmful algal blooms (HAB), river formation and oil reservoir
formation are required.** These are eight domains and nine case branches:
oil extraction and mineral excavation remain separate, and reservoir formation
has its own acceptance gate alongside extraction.
The [pilot support contract](../contracts/pilot-support.json) adds **27 acceptance
checks with 81 test scenarios across 17 existing W-items**, with the same ten
package owners. It extends the existing method baseline with **15 explicit model
families** and requires the full physics, model, data and linkage dependency
closure for each adopted pilot. The small E2E and OneStrata USE examples remain
early delivery milestones; they do not define the system's full scope.

| Required branch | Physics and models to support | Data and independent consequences |
| --- | --- | --- |
| OneStrata / Earth history | Chronology, fossil observation/preservation, sedimentation/burial/tectonics, historical inference, and the adopted climate/carbon/geological links; learned and conventional model alternatives. | Raw fossils, taxa and collection genealogy; uncertain independent dates; sections, geology and proxy observations. Validate chronology and observable historical consequences with ambiguity preserved. |
| Flooding | Rainfall/snow/soil/groundwater and catchment routing; nonlinear river/floodplain/urban/coastal flow; wetting/drying, shocks, structures and sediment/morphological feedback; relevant atmospheric and terrain response. | Datum-consistent terrain/bathymetry and infrastructure; issue-time forcing; gauges, groundwater, high-water marks and inundation imagery; independently measured depth, hydrograph, timing and extent. |
| Carbon cycle | Atmosphere-land-ocean transport and exchange; energy/climate/cryosphere feedback; vegetation, soil, microbial/nutrient and disturbance models; carbonate chemistry, rivers/wetlands, sediments, weathering, burial and deep sources. | Independently calibrated stocks and gross/net fluxes, atmospheric/ocean observations, land inventories, tracers and geological constraints. Close budgets without inventing unobserved reservoirs or hiding compensating errors. |
| Oil extraction | Basin/geophysical characterization; multiphase compositional and thermal porous/well flow; reactions, fractures and geomechanics; changing controls and water/carbon consequences. | Seismic/log/core/PVT/SCAL inputs; independent wells, phase rates, pressure, temperature, tracer, deformation and operating/environmental records. Validate joint consequences under withheld operating schedules. |
| Mineral excavation | Geological/resource geometry and grade; staged excavation, rock/soil plasticity, damage, contact, support and changing topology; groundwater/dewatering, reactive transport and waste/tailings consequences. | Drillholes/assays with sample support; stress/material tests and excavation histories; deformation, water/chemistry and resource reconciliation. Prospectivity or oil-flow success cannot substitute for excavation evidence. |
| Wildfire prediction | Ignition/holdover, fuels and moisture, surface/crown/ground combustion, heat transfer/spotting, fire-atmosphere feedback, smoke and post-fire land/water/carbon response. | Issue-time weather/lightning/fuels, independent timed perimeters/arrival/intensity and smoke; whole fires, seasons, regions and no-fire periods. Score occurrence and conditional spread separately. |
| Harmful algal blooms | Freshwater and coastal circulation/mixing, nutrient/light/temperature/salinity controls, species growth/loss, toxin production/transport/decay, sediment recycling and claimed oxygen/hypoxia response. | Independent species and toxin assays with detection limits and latency, nutrient/flow profiles and optical observations; harmless blooms and no-bloom controls. Chlorophyll is not a toxin measurement. |
| River formation | Channel initiation and evolving networks, hillslope supply, bedrock incision, grain-resolved sediment transport, bank migration/avulsion/capture, tectonics/base level and moving-domain morphology. | Pre-change and repeat terrain/bathymetry, dated terraces/channels, sediment/grain/provenance budgets and independent network changes. Fixed-channel flood routing does not establish formation. |
| Oil reservoir formation | Source/organic and reservoir-facies deposition, pore/diagenetic evolution, burial/thermal maturation, generation/expulsion/migration, trap/seal/charge timing, leakage and preservation. | Cores, stratigraphy, ages, maturity/geochemistry/fluid fingerprints, pore and seal properties; blind wells and dry holes. A production history match cannot establish formation history. |


The shared model catalogue covers chronology, hydrology, free-surface flow,
atmosphere/ocean/energy/cryosphere dynamics, carbon/biogeochemistry, multiphase
porous flow, reactive transport, mechanics/fracture/excavation, basin evolution,
geophysical observation/inversion, learned/surrogate models, fire dynamics,
harmful species/toxin ecology, landscape/network evolution and petroleum-system
formation. P01–P07 stay
mandatory, but the current coercive elliptic P1 and small affine-history examples
cannot discharge hyperbolic/wet-dry, reactive, multiphase or excavation obligations.
PP03/PP04 start those missing families now; they are not deferred behind OneStrata.

The reference inventory draws on the governing-equation interfaces in
[HEC-RAS](https://www.hec.usace.army.mil/confluence/rasdocs/hecras/latest/technical-reference/hydraulic-equations),
[CESM land](https://www.cesm.ucar.edu/models/clm/model-description) and
[ocean biogeochemistry](https://docs.cesm.ucar.edu/models/pop/sci/),
[CLIMBER-X carbon-cycle research](https://gmd.copernicus.org/articles/16/3501/2023/gmd-16-3501-2023.html),
[PFLOTRAN reactive transport](https://documentation.pflotran.org/theory_guide/mode_reactive_transport.html)
and [MOOSE PorousFlow](https://mooseframework.inl.gov/modules/porous_flow/).
The new model references include the primary [WRF-SFIRE formulation](https://gmd.copernicus.org/articles/4/591/2011/index.html),
[NOAA bloom observation guidance](https://coastalscience.noaa.gov/science-areas/habs/hab-monitoring-system/more-information/),
the [SPACE landscape model](https://gmd.copernicus.org/articles/10/4577/2017/gmd-10-4577-2017.html),
[RiverBedDynamics](https://gmd.copernicus.org/articles/18/3427/2025/index.html)
and [USGS petroleum-system modeling](https://pubs.usgs.gov/of/2006/1024/of06-1024.html).
These references motivate proposed verification obligations; none alone covers
all adopted regimes.
These are candidate reference/producer families, not automatic dependencies or
qualification. Select and pin actual model versions, equations, closures and
independent comparators with the domain owners; existing excluded dependencies
remain excluded.

### Separate new-pilot acceptance gates

`W52-PIL03` (wildfire), `W52-PIL04` (HAB), `W52-PIL05` (river formation)
and `W52-PIL06` (reservoir formation) each require positive, hostile and independent
reference tests. Each depends on `W52-PIL01` case adoption, `W51-PIL01` actual
producers and `W53-PIL01` installed full-pipeline delivery; `W52-PIL02` consumes
all four gates in addition to the previous portfolio obligations. These are final
acceptance dependencies. Adapters, references, data acquisition and report
construction start immediately and use scoped handoffs before portfolio closure.

For every new pilot, freeze prediction origin, permitted input availability,
independent sampling units, endpoints, controls, uncertainty model and decision
rule before confirmation. Choose meaningful tolerances, lead times, useful
interval widths, calibration requirements, sample-size/power criteria and
multiplicity/stopping rules with domain owners. Too few independent events or
missing assays/ages/dry-hole controls means insufficient evidence. No overall
score can compensate for failure of a required physical or observation endpoint.

- **Wildfire:** first run a whole archived fire season with original issue-time
  inputs, independent arrival/perimeter observations and no-fire periods. Test
  occurrence separately from spread conditional on a known ignition. Expand to
  the required fire/spotting, weather/suppression and post-fire regimes. Reject
  post-event weather or burn-map leakage and omitted necessary feedback.
- **HAB:** first use a lake or coastal series with independent species and toxin
  assays, harmless blooms and non-bloom samples; acquire the other water-body
  regime concurrently. Score species, toxin exceedances, onset/extent/duration
  and claimed hypoxia separately. Reject chlorophyll-as-toxicity, future assay
  results and deletion of non-detects.
- **River formation:** first use a repeat-survey reach/network with pre-change
  terrain, a withheld channel-change event, no-change reaches and an independent
  sediment budget. Validate evolving pathways/topology and dated changes across
  event and geological scales; reject future geometry, nonconservative remeshing
  and unbounded morphological acceleration.
- **Reservoir formation:** first use a basin transect with frozen blind-well and
  dry-hole partitions, dated burial/thermal observations and an independent
  charge/trap chronology. Test maturity, reservoir quality, source-fluid
  relationship, charge presence/absence and preservation. Reject production-only
  validation, missing migration, impossible retention timing and post-drilling
  leakage; retain alternative geological histories when observations cannot
  distinguish them.

Each first real demonstration must run the **entire** pipeline: raw-data adoption,
actual producer and independent reference, numerical/coupling checks, observation
and uncertainty models, the registered statistical procedure, complete native
verification and installed reporting. Retain a useful positive, a scientific
negative and corrupted-evidence rejection. Preparatory fixtures and partial
native graphs remain development evidence. First cases do not discharge the
full adopted regime matrix; all new acceptance statuses remain `NOT_ESTABLISHED`.

### Complete graphs and linkage requirements

Every model node records governing equations and constitutive laws, regime and
parameter domain, geometry/topology, phases/species/units, initial and boundary
conditions, horizon/scales, numerical/error obligations, observation operators,
uncertainty, exact source revision and owner. Every data edge preserves raw asset
and license, source family, spatial/temporal support, units/epoch/CRS/vertical
datum, quality/censoring/missingness, calibration covariance, transformations,
assimilation/training ancestry and confirmation custody. Adopt the actual raster,
gridded/chunked-array, mesh/field and tabular containers used by each pilot. Bind
variable/cell coordinates, packed scale/offset and missing-value semantics;
certify decoding, regridding and aggregation correspondence/errors. A file hash
alone does not prove that the correct scientific field was extracted.

Every physical coupling records exchanged quantities and signs, geometry/support,
conservative transfer, interpolation and time schedule, lag, bidirectional
feedback and iteration, stability/splitting/accumulated error, shared uncertainty,
source receipts and regime-switch/failure behavior. Merely passing files or
checking matching units does not verify the coupled model. Tests must preserve
mass, elements/charge, energy, momentum and other applicable invariants; control
numerical and statistical error separately; and meet useful output bounds over
the declared horizon.

Seven required cross-pilot links get their own perturbation and balance tests:

1. Uncertain stratigraphy and chronology → geology/material/stock histories used
   by carbon and subsurface models, with explicit geological-to-present inference.
2. Water, inundation and sediment → carbon/nutrient/redox exchange, with land and
   wetland feedback and consistent temporal aggregation.
3. Extraction/excavation and dewatering → pressure, deformation, drainage,
   chemistry and carbon consequences, with feedback to operating conditions.
4. Temperature/reactions/mineral changes ↔ porosity, permeability, strength and
   flow, preserving stiff kinetics, hysteresis and accumulated coupling error.
5. Fire/vegetation/soil change → atmosphere/carbon, runoff, sediment and nutrient
   delivery, with recovery feedback and independently observed consequences.
6. Evolving rivers/floods and carbon/nutrients → lake/coastal circulation, harmful
   species and toxins, preserving concentration/load, light and temporal support.
7. Chronology/sediment/organic burial → reservoir/source rock and petroleum
   charge/trap history → present reservoir states consumed by extraction models.

The pilot matrix must include a linked basin/history-water-carbon-subsurface
scenario, plus linked fire-water-carbon, river-nutrient-HAB and
source-to-reservoir runs exercising all seven interfaces with independently
observed consequences. They need not be forced into one artificial mega-model.
This does not require integrating geological history and a flood on one uniform
timestep: validated scale transitions, observation supports and historical-to-
present assumptions are part of the graph. Test local event responses and
long-horizon behavior at their own appropriate resolutions and error budgets.

### Parallel implementation and full-support acceptance

Use the [pilot priorities and scope counts](implementation-plan.md#pilot-priorities-for-20-november-2026) to select the next field or shared-method task. The counts trace the installed capability and the final pilot-support gate to the work ledger.

The [task-level dispatch](parallel-work-plan.md#maximum-concurrency-task-dispatch)
defines **46 baseline immediately startable preparatory tasks** (plus six language tasks, 52 total): 27 per-case tasks, 18
shared implementation/reference tasks and one integration steward. Launch every
ready task that fits worker, path-ownership and compute limits. The ten packages
are ownership groups, not a concurrency cap. Every case has disjoint DATA,
PRODUCER and DELIVERY paths, and all ten whole-package start lists stay empty.
Use the existing shared verifier and admitted methods across all nine cases.
Register active workers before assigning new ones; never duplicate an existing
writer. Keep integration capacity available and consume the earliest complete
real case while the remaining cases progress.

`W52-PIL01` and `W38-PIL01` publish the complete pilot inventory and shared
contracts. W40–W47, W49 and W51 deliver reusable methods, observations, campaigns
and actual producers; W48 joins the native graphs; W50/W53 qualify runtime and
installed delivery; W52-PIL03–06 close the four added pilots and W52-PIL02
consumes the full matrix and linked scenarios;
W54 independently reviews it; W55-PIL01 requires the complete closure alongside
all original SCI/RSI/project obligations. The JSON contract gives exact check-level
dependencies and concrete positive, adversarial and reference acceptance tests.

Each case can publish its own incremental result as soon as its own inputs and
applicable proofs are ready. A shared acceptance check covering all pilots can
remain open while a scoped consumer uses an explicitly bounded case handoff.
This preserves early delivery and parallel development without awarding full
support prematurely. Report data access, producer execution, native closure,
statistical procedure, empirical validity, intended-use qualification and training
eligibility separately for every case and regime.

Full support requires every material mechanism, model family, dataset dependency
and linkage in the adopted pilot/regime matrix. Domain reviewers must justify an
omitted process and quantify its effect on the claim before confirmation. Missing
required physics stays a blocker; it cannot be renamed unsupported to close the
pilot. A simple benchmark, one real event or five disconnected demonstrations do
not establish support for the full matrix. Preserve all existing Earth case
meanings, real GC031/GC042 obligations, SCI/RSI gates and December commitments.

## First complete end-to-end example

**Early delivery milestone: one installed command that executes the entire verification
and statistics pipeline and produces a reviewable result.** The
[demonstration contract](../contracts/e2e-demonstration.json) and **16
`Wxx-E2Exx` acceptance checks across 15 existing W-items** define this milestone.
The [parallel assignments](parallel-work-plan.md) make these checks every package's
next handoff, alongside the eight [real usage checks](#real-usage-demonstrations)
and their assigned full-pilot checks.
Broader SCI/RSI requirements remain mandatory follow-through.

**12 November checkpoint:** the retained installed candidate `66aba3fb` executes
all 16 stages, but its native graph covers only four bounded-IID statistical
nodes. Newer separate native/installed slices exist for temporal conversion,
historical UQ, identification and forced dynamics. They have not yet been joined
into one fully verified scientific run. The contract records their exact source
candidates and limits; none of the 16 acceptance checks is established by stage
counts. Reuse the implemented harness and close these specific gaps.

The first example is deliberately small enough to independently check: a
nonconstant two-cell diffusion field supplies an uncertain forcing to a coupled
two-reservoir environmental history; uncertain dates and censored/classified
fossil counts constrain a continuous forcing parameter and two alternative
histories. It must compute the field, multistep trajectory, observation
likelihood, forward uncertainty, inverse inference and statistical report from
the same source/model/target context. Existing components are reused, but their
unrelated example outputs cannot be concatenated into a purported proof.

Use controlled generated observations and an independently integrable reference
for the positive case. Also execute the retained GEUS/PROMICE real-data negative
control through the ingestion/observation/validation interface. That control must
remain rejected; it is a separate real-measurement diagnostic, not confirmation
of the synthetic fossil history. This gets every pipeline stage working without
waiting for all five new Earth datasets. Actual fossil/climate field adoption,
the five Earth demonstrations and RSI learning updates remain separately gated.

### Required execution and acceptance

Use the original source protocol to reproduce the diagnostic preview from the
repository root with the project environment active. Use a fresh scratch
directory for each attempt.

```sh
preview_dir=$(mktemp -d)
python examples/e2e_geoscience/run.py \
  --protocol examples/e2e_geoscience/protocol.json \
  --output "$preview_dir"
```

At the 19 November audit this preview exited 1 with four completed stages,
ten failures and two missing stages. Start with the raw-ingestion
`INPUT_SOURCE_IDENTITY` result. To prepare an execution copy, add
`--prepare-execution-copy` with a fresh path beside the frozen protocol.
The command binds the new harness bytes and records both protocol identities.
Changes to inputs or policies require a new frozen protocol.

For candidate development PP09 runs the
installed driver below in the project environment. Set the wheelhouse and
host-approved Lean variables using the [development guide](development.md#lean-and-host-configuration).
Select a clean commit containing the code to be tested. The driver archives
that commit and derives the execution copy from its original frozen protocol.

```sh
mkdir -p build
replay_parent=$(mktemp -d build/scicert-replay.XXXXXX)
python tools/replay_e2e_installed.py \
  --source-commit "$(git rev-parse HEAD)" --output "$replay_parent/replay" \
  --wheelhouse "${SCICERT_WHEELHOUSE:?set the offline runtime wheel directory}" \
  --lean "${SCICERT_TEST_LEAN:?}" --environment-root "${SCICERT_TEST_ENVIRONMENT_ROOT:?}" \
  --environment-manifest "${SCICERT_TEST_ENVIRONMENT_MANIFEST:?}" \
  --environment-digest "${SCICERT_TEST_ENVIRONMENT_DIGEST:?}"
```

The two-pass driver checks the installed replay. PP10 must expose the supported installed
user workflow and preserve explicit missing-proof obligations. Completion requires the real implemented
stages, native proofs and useful positive result. No importing test fixtures as
the producer, hand-editing JSON between steps, fabricated receipts, host fallback,
or all-OPEN/all-rejection run can satisfy the milestone.

For a fitted campaign, the report includes an independent target comparison for
fit, calibration and confirmation. It checks the conserved diffusion output,
derives terminal reservoir intervals from the frozen equations, and decodes
each shared history word against the fitted cutoff. The comparison uses the
registered upstream forcing enclosure. It records failures and disagreements
alongside completed records. Coverage and field validation have separate
acceptance requirements.

The producer control shifts both initial reservoir states by fixed rational
amounts and adjusts the affine drifts to preserve the translated equations.
The producer and independent reference rerun on that changed input. The
standalone reviewer checks the change at every recorded time and each
multirate step, including the corresponding observation-channel shifts.
The verifier rejects a baseline witness carrying the translated source digest.

The fitted fixed-N replay reads the original procedure and the canonical
confirmation rows. It checks the fixed count, all four coverage packets and
the sampler law against the proof design. Each outcome must match the seven
identity fields in its registered slot. The slot's source and campaign must
belong to the original protocol's confirmation partition. Each completed row
supplies one word that determines both reservoir midpoints, the conserved
diffusion value and the history indicator.
Failed and aborted rows supply a full unit interval and stay in the denominator.
GeoLean connects the decoded slots to the tally used in the joint coverage
theorem. The four intervals are identical for every assignment of words to the
failed and aborted slots. The campaign host checks signed custody, and the
coverage theorem assumes the registered product word law. Installed replay
checks the report and tally proofs, the frozen procedure file digest and the
canonical confirmation roster digest.

The native confirmation registration also checks the frozen stopping rules,
the ordered candidate roster and the zero-risk policy for reporting every
predeclared candidate and target. Two rejection proofs change fields in the
decoded originals. One permits early success and the other selects the best
observed candidate. Each proof verifies that the replacement succeeds and the
same slot checker rejects the changed policy with the signed roster intact.
Installed review checks both proof statements and binds the control digests to
the original procedure and signed confirmation records.

The current native graph has separate records for forward UQ, inverse UQ and
identification. Each declares its original result files and upstream stages.
The installed replay checks the same file identities against the graph and
the available scoped native receipts in both passes. Independent installed
replay remains outside the graph it reviews.

The chronology proof reads the published scientific context and the original
date roster together. It checks the versioned 1950 epoch, reversed BP
orientation, exact CE and kiloyear supports, and the unchanged nominal-age
target key. It proves the calendar mean of the registered uniform integer
age draw. The dyadic acquisition clock uses the same decoded roster and the
registered time-per-year scale. The CE differences produce the same
dimensionless reading times used to fit the observations.

For the dyadic shared-age study, the inverse and identification receipts bind
the same readout fit projection. Each history has its own outer continuum
cells. A unique readout fit requires a trajectory witness and exclusion of
the other registered history. Two witnesses at the original forcing establish
that both histories fit the readouts. The fit uses the fit and calibration
groups, and the fossil posterior keeps its own disposition.

GeoLean also replays each registered candidate's possible age windows from
the original dating group, readout group and reading IDs. The shared window
is their intersection on the registered age grid. A native control uses the same
calculation with two exact linear readouts. The individual windows contain
101 and 100 years BP respectively, yielding an empty shared window. Installed
review checks the original group and reading IDs, age grid, window contents
and control against the archived proof. A per-reading window bounds compatible ages.
For both registered trajectories, the native support theorem puts every
physically compatible shared age in the corresponding published intersection.
An empty intersection therefore excludes a common age under the original
model. Closure matrix version 10 requires this theorem and the split-age
control on the same proof object for its chronology obligation. Older
matrices can still be reviewed, with this obligation shown as missing.

The dyadic replay also encloses each history's joint fitted readout and fossil
count likelihood at the original forcing. It records exact zero, strict
positivity, or unresolved support separately from the prior and any available
posterior probability. A zero or unresolved normalizer still permits this
scoped proof when the original fitted counts are within the native profile.
If a fitted count is outside that profile, the independent physical and
readout proof remains available. The installed inverse and identification
receipts bind the same fitted likelihood proof. GeoLean reconstructs the
fitted fossil product directly from the original protocol and archive. Each
fitted observation contributes one factor per named history. Changing the
order of the enclosure roster preserves that product. An oversized
confirmation count can remain unresolved while the original fitted factors
retain their bounds.

The inverse and identification results publish the per-history outer cells
for positive joint fitted likelihood before applying history prior weights.
A zero upper likelihood removes a cell. The proof places the actual FEM
output in the published union whenever that history has positive likelihood.
A history can be the only one with positive fitted likelihood even when its
prior is zero. The probability report retains its own normalization status.

The comparison of two registered histories encloses their signed likelihood
difference within each shared continuum cell. It reports a strict preference,
equal fitted likelihood, both likelihoods zero, or an unresolved comparison.
With positive prior weights and a positive normalizer, a strict preference
raises the favored history's posterior weight. Equal fitted likelihood
preserves the prior weights. Both histories remain in the support whenever
their joint likelihoods are positive.

With a positive fitted normalizer, a connecting theorem applies the posterior
weights to actual terminal values of both original reservoir equations at the
same continuum FEM output used to fit the readouts. It establishes per-history
forward bounds and the fitted mean bounds for those terminal values. The
forward-to-inverse edge in the matrix requires the connecting theorem.

| Pipeline component | Owner / check | Required handoff and acceptance |
| --- | --- | --- |
| Protocol, raw inputs and reference target | PP10 / W52-E2E01 | Freeze equations, fields/units, laws, likelihoods, candidate histories, partitions, thresholds, risk and resource budgets before confirmation. Publish independently checked reference formulas and golden inputs immediately. |
| Shared scientific meaning | PP01 / W38-E2E01 | One source/context/target identity; physical time, uncertain age, BP/CE, observation support and dimension/scale maps. Reject target or epoch substitutions. |
| Actual producer execution | PP10 / W51-E2E01 | Run source ingestion, solves, sample generation and likelihood calculations with build/input/seed/command provenance. Produce actual witnesses; changed inputs cannot return cached fixture answers. |
| Numerical/PDE verification | PP03 / W42-E2E01 | Check actual solver/FEM/QoI, relevant discretization and transfer errors; pass its forcing enclosure downstream. Compare independent reference and refinement controls; replay exact native inputs. |
| Coupled physics | PP04 / W43-E2E01 | Check nontrivial unequal-step coupled evolution, lag/exchange/closure and horizon error. Meet a frozen useful bound and check the chosen full trajectory; a different canonical one-step proof is insufficient. |
| Chronology, fossil likelihood and measurement uncertainty | PP07 / W46-E2E01 | Compute dated-control and preservation/detection/classification likelihoods from raw records. Fix covariance PSD and allowance binding; test censoring, shared errors and leakage. |
| Forward and inverse UQ | PP06 / W45-E2E01 | Compute the selected continuous integral/normalizer and multimodal posterior/predictive or robust bounds, including actual solver/integration errors. Use a tractable independently integrable case; no arbitrary general posterior is needed first. |
| Identified scientific conclusion | PP07 / W47-E2E01 | Retain ambiguous histories; narrow only from registered discriminating evidence. Separate mathematical implications, realized observations and empirical/causal authority. |
| Frozen evaluator | PP08 / W40-E2E01 | Bind task, checker, profiles, assumptions and reward policy to independently controlled generation authority; mutation, self-activation and stale withdrawal reject. |
| Actual campaign and exposure ledger | PP08 / W49-E2E01 | Record access before feedback, all attempts/failed runs, separate sampling streams, partitions, stopping and source/checkpoint lineage. Retry cannot create new independent samples or duplicate credit. |
| Entire statistical procedure | PP05 / W44-E2E01 | Verify actual sampling, fitting/calibration, uncertainty propagation, held-out confirmation, dependent-event/risk composition, stopping and realized report. Derive and replay the coverage theorem for the actual chosen procedure and inputs. |
| Native verification and training export | PP02 / W48-E2E01 | One existing public DAG joins every branch and preserves original bytes, law/target, errors, risk, assumptions and authority. Every required mathematical/statistical leaf and edge needs actual native evidence; export a reasoned, scoped eligibility decision. |
| Native runtime, costs and clean replay | PP09 / W50-E2E01 | Provision native execution at the start. Measure the complete frozen run, retain timeouts/unsupported outcomes and replay on a clean approved host. Stale cohorts or weaker backend success reject. |
| Real-data validation diagnostic | PP10 / W52-E2E02 | Bind retained GEUS source bytes/cells/units and reproduce the rejected prediction. A post-outcome allowance increase cannot turn it into success. |
| Installed one-command delivery | PP10 / W53-E2E01 | Run all stages without source-tree/test imports or manual interventions. Save intermediates, proofs, statistics, exposure, resources, positive/negative results and a readable report; support exact replay. |
| Independent demonstration review | PP10 / W54-E2E01 | Review and replay the same candidate against independent reference calculations. Require a useful complete positive plus mutation rejections and the real-data control. Demo completion grants no broader SCI/RSI/project or production qualification. |

The statistical target is **at least 19/20 simultaneous model-conditional coverage**
with **at most 1/20 total justified failure risk** for the declared procedure.
Derive fixed sample count N before observations from the proved bound, useful
width and run budget; register candidate comparisons in advance. Begin with
fixed-N evaluation so optional stopping is not a prerequisite. Include a changed
stopping/selection negative test; accepting adaptive use requires its own valid
protocol/theorem. Account for shared chronology, calibration and specimen
dependence. A deterministic numerical enclosure is propagated as error rather
than assigned an invented failure probability. Bayesian credible probability,
frequentist coverage and empirical validation must have distinct conclusions.

Require an independent coverage/reference calculation and a preregistered
simulation check with its own Monte Carlo uncertainty. The simulation is a
diagnostic, not a substitute for the coverage proof. The retained fixed-N
bounded-IID replay is useful scoped evidence. PP05 must bind those statistical
targets to the actual numerical, observation and inference branches and justify
the applicable sampling premises; independent seeds alone do not prove that
real observations are independent.

### Fast parallel execution

1. **Next work session:** PP10 packages the existing installed preview, opens both
   real-data intakes and publishes case/reference contracts. PP02 publishes the
   missing-native-branch matrix; PP09 preflights the exact candidate and second
   host. All ten packages start against pinned fixtures. No team waits for the
   complete E2E milestone before preparing real data or consumer integration.
2. **Concurrent component work:** PP03/PP04 build field-to-history verification;
   PP07 builds observations and validation; PP05/PP06 build the statistical and
   inference calculation; PP08 builds generation/exposure controls. Each supplies
   a local positive, hostile mutation, independent reference and required native
   adapter with its slice. Consumers can use pinned fixtures while producers work.
3. **Continuous integration:** PP02 merges one tested slice at a time into the
   public DAG, and PP10 runs the installed harness after each accepted handoff.
   PP09 executes actual native/source-cohort checks throughout. Do not wait for
   ten completed packages or a final integration week. Interface changes carry
   versions, impact lists and affected consumer reruns.
4. **Close the full run:** join the actual source/producer, observation/inference,
   statistics and campaign branches; run the complete native graph, real-data
   control, clean-host replay and independent review. The JSON deliverable DAG
   specifies integration dependencies. Local starts remain independent.

The remaining critical path is actual numerical-forcing receipt → producer-bound
two-stage history and native observation likelihood → continuous UQ nested inside
identification → complete native graph → independent installed replay/review.
PP05 checks statistical correspondence and PP08 binds actual exposure/authority
in parallel. Retain existing PSD and allowance regressions rather than scheduling
already-fixed bugs as new work. Empirical data and calibration assumptions stay
explicit even when their conditional mathematical implications are proved.

PP02 keeps sole ownership of shared API/registry/import edits; mathematical
owners prepare adapter patches and fixtures in their own handoff directories.
PP10 splits protocol/data, producer/reference and packaging/report work across
disjoint subpaths, with one steward editing aggregate ledgers. Freeze the intended
dirty work into an agreed checkpoint and use separate worktrees before dispatch.
These instructions organize future implementation; this plan update itself does
not launch workers or establish any of the 16 checks.

Physics, meshes, material laws, nonlinear/stiff methods and horizon controls
needed by the required pilot matrix start now alongside this selected example.
Generalization beyond that matrix can follow its first useful runs. The five
broad Earth demonstrations remain mandatory. Prepare all pilot data, external
producers and the no-update consumer now; actual weight updates still require
the existing RSI-TRAIN gates. Every selected verification/statistics stage remains
required.

Check the updated ledger, dependency closure, priority dispatch, disjoint lanes
and anti-shortcut tests with `make plan PYTHON=.venv/bin/python`. Passing these
planning checks does not execute or complete the demonstration.

## Real usage demonstrations

The 12 November update adds **eight `Wxx-USExx` checks and 24 acceptance
scenarios** to the existing ledger. It also strengthens 13 existing E2E checks
with specific native composition, producer, statistical and replay controls.
This work turns the existing engineering run into useful, independently
reproducible applications without relabeling it scientifically complete.

| Deliverable | Owner / acceptance dependency | Observable result |
| --- | --- | --- |
| Installed preview and runbook | PP10 / W53-USE01; starts immediately | A new user installs, preflights, runs, changes a supported input and replays outside the checkout. JSON/HTML distinguishes execution, native closure, scientific validation and training eligibility. Missing native support is actionable. |
| Adopted real-use card | PP10 with domain/data owners / W52-USE01; starts immediately | Exact raw sources/licenses, units/dates, observation errors, candidate/baseline, independent source-family partitions, useful tolerances, risk/stopping and budget are frozen before confirmation. |
| Actual producer and independent calculation | PP10 / W51-USE01 after W52-USE01 | Raw records produce source-bound witnesses; an independent calculation and changed-input run detect cached fixtures, lineage loss and corrupt witnesses. |
| Scoped OneStrata native graph | PP02 / W48-USE01 after producer and installed workflow | Native replay of every declared chronology/statistical obligation and composition edge; frozen scope, actual response bytes and independent empirical premises. |
| First useful real result | PP10 / W52-USE02 after intake, producer, installed workflow and W48-USE01 | A preregistered narrow positive and wrong-candidate rejection on real evidence, independently reproduced. Failure is retained and does not close the positive-use check. |
| Real fossil/chronology/history result | PP10 with PP06/PP07 / W52-USE03 after producer, installed workflow and W54-E2E01 | Uncertain dated fossil/proxy observations constrain competing histories; held-out sections/intervals and preservation sensitivity remain explicit. Climate measurements alone cannot satisfy this case. |
| Actual downstream consumption | PP08 / W49-USE01 after first real result and W48-USE01 | A configured trainer/dataset loader imports real exported records in no-update mode; scope, exposure, duplicates, withdrawals and eligibility survive. Unqualified rows stay quarantined. |
| Independent usage review | PP10 review steward / W54-USE01 after both real cases, import and W54-E2E01 | Independent users reproduce the exact candidate and report useful quantities, uncertainty, adverse controls, resource costs and unresolved scientific claims. |

The first OneStrata result depends on a scoped chronology/statistics native graph,
not on unrelated PDE or coupled-physics completion. Its claim-to-obligation map
is frozen before confirmation and must be completely discharged for the claimed
result; removing obligations after outcomes is forbidden. This supplies an early
real application while the full pipeline below continues in parallel.

The full E2E native closure matrix must cover solver/FEM, coupled history, chronology,
fossil likelihood, forward UQ, inverse UQ, identification and statistics, including
every consumed composition edge. Each entry names its owner, original input and
request, source candidate, theorem root, native environment, command/result,
upstream receipts, unsupported scope and consumer test. Separate successful
fixtures cannot be combined into a claim of full verification. Data provenance
and adopted observation assumptions are separate empirical obligations.

The wheel and source distribution include `scicert-e2e-geoscience`. Install
SciCert with its `crypto` extra, then run the command from outside the source
checkout against an approved case bundle. The bundle retains the original
contract under `contracts/` and the frozen protocol and input paths under
`examples/`, including the source bytes for the three packaged implementations.
Use the independently approved file digests and source revision.

```sh
scicert-e2e-geoscience --case-root "$case_bundle" \
  --protocol "$case_bundle/examples/e2e_geoscience/protocol.json" \
  --protocol-sha256 "$protocol_sha256" --contract-sha256 "$contract_sha256" \
  --source-commit "$source_commit" --output "$fresh_output"
```

The command checks the packaged implementation bytes against the bundle and
keeps the frozen files read-only. It writes an execution protocol, JSON and HTML
reports, and the stage artifacts in the separate output directory. An approved
native environment enables native stage replay. Supply external pass-1 evidence
with `--installed-replay-evidence` to attempt the installed replay stage. Exit 0
means every stage completed. Scientific acceptance still requires independent
review and the evidence listed in the closure report.

Review the output from an installed distribution with the separately approved
report and manifest digests. The original case bundle and report directory
can be relocated together for this check.

```sh
scicert-review-geoscience-report --case-root "$case_bundle" \
  --protocol "$case_bundle/examples/e2e_geoscience/protocol.json" \
  --protocol-sha256 "$protocol_sha256" --contract-sha256 "$contract_sha256" \
  --source-commit "$source_commit" --report "$study_output/report.json" \
  --report-sha256 "$report_sha256" --artifact-manifest-sha256 "$manifest_sha256"
```

For a completed installed replay, also supply the external pass-1 file with
`--installed-replay-evidence` and its `--pass1-replay-sha256`. Use both campaign
digests for a run that reuses retained outcomes. The reviewer checks the
originals and archived evidence, including the packaged Lean method sources,
and returns the findings without running Lean or writing to the artifacts.

New native runs retain `native_graph_inputs.zip` in the report directory.
It contains every original graph input, including the preliminary report,
manifest, and obligation records that the final report replaces. To recheck
the proofs, add `--fresh-native` and select the independent Lean installation
with `--lean`, `--lean-dependencies`, `--proof-environment-root`,
`--proof-environment-manifest`, and `--proof-environment-digest`. The installed
verifier regenerates the proofs from the original bytes and compares their
sources, axiom audits, and closure scopes with the retained run. The fresh
receipt records the selected environment and each new proof object digest.

For a registered fitted sampler, an independently witnessed campaign takes
`--confirmation-word-approval` and `--confirmation-word-approval-sha256`.
The approval document uses format `scicert-confirmation-word-approval/1` and
contains the host-selected `issuer`, `source_sha256`, `trust_snapshot`, `now`,
and `max_age`. The installed runner writes one `confirmation_word_request`
JSON line after registering every slot. The independent source returns one
JSON line on standard input with an `attestation` and hex-encoded `attachments`
keyed by SHA-256. The signature uses purpose `origin` and the canonical
SHA-256 of the request as its subject. Its attached transcript uses format
`scicert-confirmation-word-origin-transcript/1` with `request_sha256` and the
ordered `words`, including `null` for an unavailable slot.

Pass a host-approved authority file and digest to the installed reviewer to
recheck a witnessed campaign. It verifies the sealed ledger, signed request,
and recorded outcomes. Fresh native replay also uses that authority to rebuild
the fitted sampling proof. The issuer's signature establishes word origin.
Statistical coverage remains conditional on the declared uniform product law.

Find the current eight-branch inventory under `native_closure_matrix` in
`native_graph_logs_and_receipts.json` within its graph receipt. It identifies
the checker, registry, proof environment, stage artifacts and audited roots.
Each scoped native link names the proof object that contains its required
roots. Missing roots remain visible even when the corresponding host stages
complete. The installed reviewer reconstructs each obligation and composition
edge from the original graph and the proof audit records. It checks the common
proof environment, rebinds the statistical proof inputs, and compares the
entire reconstructed matrix before accepting its digest. The matrix binds the
source revision and inventory from the retained pre-native runtime record.
The installed reviewer matches those records to the selected committed
archive. Branches and links name the digests of their upstream stage receipts.
Each replayed theorem entry identifies its native profile, compiler digest,
arguments and exit code. The command uses placeholders for temporary proof
paths. Each installed pass publishes `native_proof_artifacts.zip` with the
generated Lean sources and compiled proof objects named by the graph receipts.
The archive includes each owned library manifest and its Lean sources and
compiled imports. The manifest maps module names to the archived digests and
records the compiler output used for method audits. The reviewer checks the
archive inventory, individual digests, method origins and axiom audits against
the same candidate and approved environment. The pass-2 report binds the
separate pass-1 archive through its prior replay evidence. Full native
composition and independent scientific review remain open.

Closure matrix `/3` introduced the fitted likelihood and inverse target
composition theorem for their shared-age edge. The theorem uses the same
decoded model documents, acquisition roster, continuum FEM output, and two
trajectories for the readout and fossil likelihood, posterior weight, and
deterministic target bounds. The installed reviewer checks that the source
and object digests match in the fitted likelihood and inverse target
receipts. Historical matrices retain their recorded scope and the review
reports the missing composition theorem for those matrices.

Closure matrix `/4` also requires the shared-age signed coverage theorem.
This theorem uses one reporting function for the simultaneous coverage event
and the four published intervals. When the retention mask and all retained
words agree with the signed confirmation rows, that function returns the
archived report. The probability bound uses the declared product law on the
same original fitted model. Runtime word independence and the original
signature checks retain their separate evidence requirements.

Closure matrix `/5` also requires the named-history inverse cell proofs. For a
fitted registered history at the original continuum FEM output, GeoLean uses
one closed cell that contains the output and belongs to both that history's
published cells and the inverse outer region. The witness theorem supplies the
same result for each witnessed history. Installed review identifies these roots
as missing from older matrices. Exact continuum attainability still requires
separate evidence.

Closure matrix `/6` links the calendar frame to signed coverage. GeoLean
evaluates each reading at its CE-shifted acquisition time and proves that this
preserves the set of accepted integer ages in each fitted group. The group
probabilities and the paired likelihood are unchanged for every admissible
pair of trajectories at the original FEM output. The same fitted normalizer,
target bounds and simultaneous coverage theorem therefore apply in calendar
coordinates. Older matrices expose this link as missing during review.

Closure matrix `/7` also links the original physical trajectories directly to
the signed coverage event. The theorem takes a diffusion solution and both
reservoir solutions for each registered history on the same horizon. The
reservoirs share that diffusion solution and the original FEM forcing
transfer. The conserved mean and actual terminal state values replace the
analytical target representatives inside the single simultaneous event, with
the same calendar likelihood and signed report. The product word law remains
the premise for the probability bound.

Closure matrix `/8` also requires solution existence on the frozen, nonempty
diffusivity and forcing-amplitude ranges. GeoLean constructs the diffusion
contrast and the four reservoir responses from closed-form affine solutions
and checks their differential equations and initial values. Every pair of
registered coefficients has a shared diffusion solution and four driven
reservoir solutions for which the same signed coverage theorem applies.

Closure matrix `/9` also requires a coherent fitted age assignment for each
history with positive joint readout and fossil likelihood. GeoLean proves
that positive readout likelihood is equivalent to an age assignment that
passes every fitted reading on the same trajectory. The joint proof uses the
original count product, retains the history's readout fit and places the FEM
output in a cell shared by the named readout and global inverse enclosures.
An outer likelihood bound can still leave history support unresolved.

Closure matrix `/11` adds the link from history identification to signed
physical coverage. For every registered diffusivity and forcing amplitude,
the proof uses the same decoded readout trajectories and fitted likelihood
in both claims. Each history with positive joint likelihood has one integer
age per acquisition group that passes every reading in both clock frames.
The original FEM output lies in that history's named inverse support. With
a positive normalizer, a history with no coherent age assignment has zero posterior
contribution, so all four target mixtures reduce exactly to the other
history's targets. The signed coverage statement retains the declared word
law. The installed reviewer reports a missing link for older matrices.

Closure matrix `/12` also requires native replay of the published inverse fit.
GeoLean decodes the original `inverse_uq.json` fit section and connects its
outer cell union, per-history masks, retained histories and witnessed fits to
the original trajectory proof. Three controls change the cell union, label
the enclosure as an exact attainable set, and mark the held-out confirmation
as used in fit. Each altered section still decodes, then fails comparison
with the verified projection. Installed review reconstructs the publication
and the controls from the approved artifacts and checks their archived proof.

Closure matrix `/13` links held-out prediction to signed physical coverage.
Both conclusions use the same original trajectory pair at the registered
FEM output, the same calendar age coordinates, and the same fitted posterior.
The prediction reads the confirmation partition while the posterior uses
the fit and calibration partitions. A count archive uses the registered
dependent-event bounds. Unresolved rows keep their unit marginal enclosures
and an explicitly partial theorem. The typed confirmation quantities identify
the proof that connects their scope to the signed four-target coverage.

Closure matrix `/14` binds the original affine model document to the source
embedded in the trajectory used by the FEM forcing proof. GeoLean compares
the parsed documents, ignoring JSON object member order and preserving array
order. The host checks the registered SHA-256 against the original bytes.
The companion control changes the slow initial condition while keeping
the FEM registration and trajectory fixed. Installed review reconstructs
the changed source and checks the original bytes, control bytes, and
theorem audits in the retained proof archive.

Closure matrix `/15` reads the continuous affine fit nested in the original
identification report. GeoLean reconstructs the separate age-mode integrals
from the registered readouts and chronology, checks that the fitted fossil
factors come from the original observations, and encloses the positive
normalizer and the history and mode probabilities. It also reconstructs the
reference series remainder arithmetic from the registered affine source.
The continuous age density and the integer BP acquisition law share an
observation archive and candidate roster. Each has its own conditioning law.
Installed review checks four substitutions of the prior density, normalizer,
count factor, and series remainder in the retained identification proof.

Closure matrix `/16` applies the published multirate trajectory enclosure
to the primary solution in the fitted and signed trajectory pair. GeoLean
matches the primary candidate document to the original FEM-driven trajectory
and uses its terminal and readout enclosure on that same solution. The
theorem retains the original continuum FEM output, registered diffusion
and reservoir solutions, and any paired held-out prediction. Installed review
checks the selected candidate, original trajectory, and exact proof cohort.

Closure matrix `/17` reads the original statistical publication in
GeoLean. It checks all four reported intervals against the signed tally,
reconciles the risk allocation with the frozen protocol, and applies the
published coverage bound to the same fitted physical targets. The
deterministic draw and transport errors remain separate from failure risk.
Installed review reconstructs changes to the total risk and one interval
endpoint and checks their rejection in the proof archive. The review clears
the mutation requirement when it has verified every prescribed control.

Closure matrix `/18` derives the selected case's composition status from
one GeoLean theorem and the original artifact digests. The theorem links
the published inverse, continuous identification, and signed coverage
on the same fitted trajectory pair. Each history with positive fitted
likelihood belongs to the original inverse report's retained set, and the
original FEM output lies in its published outer region. The matrix requires
every native branch and edge, including the separately registered
bounded-IID leaf proofs. Missing or unresolved required results keep the
claim open. Independent replay and scientific acceptance remain separate gates.

Closure matrix `/19` binds the original forward report to the same
selected-case proof. GeoLean reconstructs the conserved mean, the common
FEM forcing shift and both reservoir bounds for each history. The proof
checks the declared outer-enclosure semantics and the separation from
observational fitting. Installed review ties the proof to the original
numerical report and checks separate changes to a terminal interval,
the shared forcing shift, and the enclosure semantics.

Closure matrix `/20` checks the original inverse report's fitted posterior.
The same registered trajectory pair supplies the readout and count likelihoods.
GeoLean checks the published evidence enclosure and applies each reported
history probability band when the normalizer has a strictly positive lower
bound. An exact zero normalizer establishes zero evidence. A normalizer
enclosure that includes both zero and positive values leaves the history
probabilities unset. Installed review binds the inverse and identification
reports to the proof archive and checks independent changes to the normalizer,
probability table, and status.

Closure matrix `/21` binds the original fitted acquisition-age differences to
the same selected-case proof. The verifier checks the signed BP orientation,
fit and calibration axes, and signed age bounds within each retained continuum
cell. It reconstructs the outer integer union and keeps its gaps. Each reported
witness supplies one compatible age assignment across all fitted groups. A
witnessed ordering at the original FEM output requires coverage of every
registered continuum cell. Installed review checks changes to the orientation,
integer union, and reported witnesses.

Closure matrix `/22` binds the published ordering and lag probabilities to the
same fitted readout and count likelihoods. The verifier checks the registered
lag windows, per-history bands, cellwise mixtures, and continuum envelope.
Local probabilities can remain available when the overall normalizer is
unresolved. Conditioning on a lag window supplies new history bounds only
where the window has a strictly positive probability lower bound. The
selected-case proof includes the lag-conditioned physical targets when
available. Installed review checks changes to the probability, registration,
and fit partition.

Closure matrix `/23` checks the original identification decision and its
physical interpretation. The verifier reconstructs the registered histories,
fit masks, and retained continuum cells. A unique published fit requires
an original trajectory witness and fit exclusion of the alternative. Exact
zero fitted evidence suppresses the unique history field. Held-out exclusion
rules out a coherent assignment to every readout group on one trajectory.
It leaves the fit-only decision intact. Installed review handles both dyadic
identification schemas and checks changes to the outcome, unique history,
and held-out fit policy.

Closure matrix `/24` binds the declared pre-fit age law to the original dated
records and clock alignment. Each named group contributes one integer age to
the joint law. The fit and confirmation likelihoods count assignments that
satisfy every reading in each applicable group on the same physical trajectory.
The group covariance uses the exact uniform-grid variance on the diagonal and
zero between distinct groups under the registered product law. The fitted
posterior can induce dependence. Empirical covariance and independent field-age
validation remain open. The native proof checks rejection of an unregistered
dependence law.

Each verified installed `replay.json` exposes `report.demonstration_review`.
It binds the reviewed candidate and closure-matrix digest and lists unfinished
harness stages, missing branch obligations with their Lean theorem roots, and
missing composition edges with their required roots. A legacy replay without
a matrix identifies the eight unreviewed branches. The report records the open
requirements for native composition, host-bypass mutations, independent
second-host replay, and scientific review even if all sixteen stages finished.

The standalone installed reviewer recomputes the PROMICE negative control
from the registered CEN and DY2 CSV cells and the retained temperature
polynomials. It checks the station split, frozen observation operator, zero
allowances, source digests and publisher checksums when supplied. The reviewer
binds the source and report digests to the real-control graph stage and checks
that both installed passes agree. The review includes the two held-out
temperature discrepancies in degrees Celsius under
`demonstration_review.real_negative_control_review`. This is an empirical
disagreement check with separate publisher provenance and native proof scope.

The native graph also derives the two held-out DY2 discrepancies from the
registered CSV header and original rows, the frozen observation operator,
and the candidate's weighted temperature polynomial. GeoLean checks that the
published discrepancies are strictly positive under the frozen zero allowances.
Installed review reconstructs the archived proof from the same original files
and compares its conclusion with the independent station and polynomial
calculation. Calibration rows, publisher provenance and physical validity
retain their respective host and scientific review requirements.

For the signed shared-age positive case, the installed reviewer independently
recounts the first-history hits, misses and failed slots using the frozen
sampler. It recomputes the four reported intervals and compares their widths
and risk with the original protocol. It checks the individual native packet
identities and the graph-bound independent reference and simulation diagnostic.
The result appears under `demonstration_review.controlled_positive_confirmation_review`.
Each installed pass has its own signed rows and realized intervals. The review
reports whether a realized interval contains, overlaps, or is disjoint from
its proved fitted expectation enclosure. The coverage bound remains
conditional on the declared word law.

The FEM host-bypass control replaces both copies of the published quantity
enclosure with one value above the verified upper bound. The numerical proof
reads the original and altered report bytes. It checks that the alteration
preserves the model, request and solver witness and proves that the published
numerical check rejects the altered body. The installed reviewer reconstructs
the alteration, checks its archived proof source and theorem audit, and records
its digest in `demonstration_review.verified_host_bypass_controls`.

The chronology controls replay two changed scientific context documents against
the original date roster. One changes the BP reference epoch from 1950 to
1900. The other substitutes the first nominal-age target ID in all four
published conversions while preserving its support and units. GeoLean decodes
each changed document before the chronology checker rejects it. The installed
reviewer reconstructs both changes and binds their proof audits and digests to
the verified control report.

The signed confirmation controls alter one field of an archived row at a
time. The registration checker must reject a substituted record identity,
even on a failed slot. The row decoder must reject a changed retained target
value. When a retained word has an alternative in the same history bucket,
the changed word still decodes with the same target values. GeoLean checks
that this decoded trace differs from the original signed trace. The installed
reviewer rebuilds each applicable alteration from the original roster and
compares its proof and digest on both hosts. The word authority and campaign
ledger supply signature verification.

The installed replay tool supports a cold and warm comparison with
`--warm-owned-imports`. Pass 1 builds the owned method libraries. Pass 2
restores those exact library manifests and objects into a read-only catalog
and compiles every input proof again. The reviewer checks the complete recipe
roster and records the warm catalog digest separately from the pass-1 archive
digest. A warm `--resume-pass2` also takes the independently retained
`--pass1-replay-digest`.

Each candidate-bound native run writes `native_compiler_measurements.json`.
It retains the argument vector, working directory, compiler and environment
identities, exit status, timeout, wall time, user and system CPU time, and peak
resident memory for each Lean method and input compilation. The installed
reviewer checks the measured invocation against each fresh method and input
proof. A timeout record carries no proof object. The harness command retains
its own resource totals in the separate command ledger.

The final harness report also binds `stage_resource_measurements.json`.
It records monotonic wall intervals, harness CPU, CPU charged when children
were reaped, and the harness process RSS high-water readings at each attempt
boundary. Preliminary outcomes and later native or installed completion
attempts are retained. Native derivation includes typed reward export. The
installed reviewer checks the phase order, elapsed times and final outcomes.
Each signed installed origin binds its own stage measurement digest. The
compiler transcript supplies per-invocation RSS separately.

`tools/check_runtime_closure.py --consume-e2e-runtime` reads the retained
`e2e-runtime.json` and `host-attestations.json` from `--artifact-root`.
The separate `--e2e-approval` file supplies the exact approved runtime digest,
the two registered host identities and signer keys, and the trust evaluation
time. Each host signs the body from `e2e_runtime_host_statement` with purpose
`origin` and the canonical body SHA-256 as the subject.
The evidence file carries the two envelopes by execution kind and their
hex-encoded attachments by digest. The checker verifies both signatures and
requires matching input, output and reference identities for every accepted
stage. Each registered host must have its own identity and signing key.

For an exact-input installed replay, pass `--retained-campaign` with the
directory containing the original `controlled_procedure.json` and
`controlled_outcomes.json`. Supply their independently retained byte digests
via `--retained-procedure-sha256` and `--retained-outcomes-sha256`. Both passes
read a read-only copy of those files and verify that their own frozen
procedure matches. The replay retains the original rows, including failed or
aborted slots, and creates a fresh local audit of their verification. The
harness report, campaign ledger and evidence graph identify the inputs as
retained. The two-host origin statements stay separate from this input replay.

Both installed passes bind a digest inventory for the retained scientific
results. It covers the original campaign files, producer and reference
outputs, numerical and inference results, statistics, and the real-data
control. It also records the comparable named native proof scopes and
confirmation quantities. Scientific inventory version `/2` also binds the
independently recomputed positive and real-data verdicts, the producer input
perturbation and each verified native mutation. A missing or changed control
appears by name in the comparison. The inventory checks that each verdict
refers to the same scientific result file as the replay. Each execution
retains its own command ledger, compiler measurements, proof archive and
environment identity. Use
`tools/check_runtime_closure.py --compare-e2e-installed-replays FIRST SECOND`
with `--replay-sha256 FIRST_DIGEST SECOND_DIGEST` to compare the approved
`replay.json` files. The comparison identifies changed stages and files.
For signed comparison, supply `--e2e-approval` and
`--e2e-host-attestations`. The installed scientific host approval uses
`scicert-e2e-installed-scientific-host-approval/1` and pins both
`approved_replays` file digests, the `approved_hosts` identities and signers,
the `trust_snapshot`, `now` and `max_age`. Assign the first file to
`campaign` and the second to `installed_replay`. Each approved host prepares
its exact canonical statement using `--prepare-e2e-installed-origin REPLAY`,
the same approval and its own `--e2e-execution-kind`. The host signs the statement
with purpose `origin` and the statement's byte SHA-256 as the subject.
Use the same envelope and hex-encoded attachment format as the runtime
checker. The signatures bind the completed replay files, retained inputs,
scientific result digests and separate execution transcripts. A signed
scientific match establishes replay of those results across the approved
hosts. The origin checker verifies that the reported stage mismatches agree
with the comparison status. Full measured runtime closure uses its existing
evidence gate.

The installed command `scicert review-e2e-replays CAMPAIGN_REPLAY SECOND_REPLAY
--approval APPROVAL --attestations HOST_ATTESTATIONS` performs the same signed
comparison. `scicert.api.verify_retained_e2e_replays` accepts the original
report bytes and independently selected approval and trust inputs. Both routes
recompute the comparison from the approved bytes before checking host origins.
Retained scientific inventory version 3 also compares the native closure gaps
and remaining demonstration requirements. A difference prevents a scientific
match even when the stage outputs and named proof scopes agree. A signed match
returns the shared findings under `retained_demonstration_review` and clears
the second-host scientific replay requirement.

A matching pair also emits `scientific_review_subject` and its canonical byte
SHA-256. The subject binds both replay files, their authenticated origins and
the shared closure findings. Independently selected mathematical, numerical,
statistical and domain reviewers sign a `scicert-e2e-scientific-review-statement/1`
with purpose `review`. The signed body carries `format`, `role`, `subject_sha256`,
`decision` and `findings`. Use `APPROVED` or `CHANGES_REQUIRED` for the decision.
Each finding carries `id`, `severity` and `statement`. A request for changes
includes a `BLOCKING` finding. Scoped limitations use `LIMITATION`.

Supply those four role-keyed attestations and their hex-encoded attachments
with `--scientific-reviews`. Pin the separate authority file with
`--scientific-review-authority` and `--scientific-review-authority-sha256`.
The file contains `format` set to `scicert-e2e-scientific-review-authority/1`,
`reviewers` mapping roles to trusted signer IDs, and `producer_identities`
mapping the host-selected producers to their public keys. Use the `review`
purpose in the host trust snapshot. The checker rejects reused keys or
identities across the reviewers, producers and replay hosts. An approved
scoped review leaves the candidate's open requirements in the report.

The project acceptance command accepts an independently pinned
`--geoscience-review-approval` with `--geoscience-review-approval-sha256`.
The `scicert-project-e2e-review-approval/1` document selects the release
`candidate`, `approved_replays`, `approved_hosts` and `scientific_review_authority`.
The project command supplies current trust and the evaluation time.

W54 evidence uses `release/e2e-scientific-review.json` with format
`scicert-project-e2e-review-evidence/1`. Its `candidate` names the same source,
build and registry. Its `artifacts` map records the exact SHA-256 of each
input by role. Under `release/e2e-scientific-review/`, the required roles are
`campaign` (`campaign.json`), `installed_replay` (`installed-replay.json`),
`origins` (`host-attestations.json`) and `reviews` (`scientific-attestations.json`).
Complete review also consumes the original installed execution's `native_graph`
(`native_graph_logs_and_receipts.json`), `native_proofs`
(`native_proof_artifacts.zip`) and `native_compiler`
(`native_compiler_measurements.json`). The adapter rechecks these against the
authenticated replay and requires complete branch and composition proof
coverage. It leaves `W54-E2E01` open while any scientific requirement is open.

PP10's DATA, PRODUCER and DELIVERY lanes retain disjoint paths. PP08 owns the
consumer import; PP02 owns shared API/registry integration; mathematical owners
deliver native adapters in their own handoffs. All ten package start dependency
lists remain empty. Acceptance dependencies are enforced when merging and
reviewing results, so real-data preparation does not wait for native closure.

In the next work session, publish the installed preview/runbook, both data-intake
cards, a branch-by-branch gap matrix and a candidate/environment preflight.
Integrate one consumer-tested slice each work session. The preview targets a
single workstation and at most 15 minutes after provisioning; measure this
before promising it. Freeze separate cold/warm native and scientific-run budgets
before confirmation. Record missing data, model access, independent reviewers or
second-host provision with an accountable owner and next action. Calendar targets
depend on those inputs; the existing December commitments are unchanged.

After the existing RSI-TRAIN prerequisites pass, reuse the real producer,
verified export and consumer for **W52-RSI02 / W54-RSI02**: two actual checkpoint
updates, a frozen compute-matched baseline, unseen source/model-family
confirmation, all attempts/costs and an independent promotion decision.
Improved certificate acceptance alone is not scientific improvement. A failed
improvement experiment is valuable evidence and does not authorize promotion.

### OneStrata pilot

OneStrata is an early real chronology application within the required eight-domain
pilot programme. Its authors describe
a learned probabilistic chronology from stratigraphic observations in the
[GSA abstract](https://gsameetings.secure-platform.com/connects26/solicitations/103015/sessiongallery/schedule/items/96256/application/19884).
The evaluation below is a proposed test of exported claims, not an endorsement
of the published reconstruction or formal verification of the entire neural model.

The [endpoint inspection](../release/usage-geoscience/onestrata/endpoint-inspection-2026-11-12.json)
records a reachable user-supplied service, ready metadata, advertised release
`ones_260722_ckpt25200_v11` and one precomputed 90-position section. The observed
API prefix is `/onestrata/_api_proxy`; `/v1/metadata` directly on the service root
returns 404. No prediction request or scientific accuracy evaluation was run.
The advertised release/code identifiers still need a model digest or service
attestation and training/tuning lineage.

1. **Adapter and bounded replay — PP10 / W51-USE01.** Use the observed
   `POST /v1/profile-time-range/predict` schema: `fossils`, `return_positions`,
   optional `heights` and `time_windows`. Pin request/response bytes and model
   revision before and after inference. The saved section is an adapter fixture,
   not an independent validation set. Separate online predictions from batch
   precomputed records; use documented live inputs after the protocol is frozen.
2. **Chronology test — PP01/PP05/PP07 with PP02/PP10 / W48-USE01 and W52-USE01–02.** Select a small
   independently dated section/interval and freeze held-out dates, shared
   calibration uncertainty and matched-information baselines. Test interval
   score, coverage and useful width, event-order uncertainty, source integrity
   and stratigraphic consistency under the declared orientation/hiatus/reworking
   assumptions. Unknown pretraining or prior overlap blocks independent
   generalization claims. Withheld ages must not re-enter through time windows,
   species envelopes, taxonomic aliases or the comparison chronology.
3. **Interpretation controls — PP06/PP07.** Preserve `time_raw_ma`,
   `time_mono_ma`, bounds, quality flags and imposed window/linear-age priors.
   Compare raw and adjusted predictions and preregister prior/window ablations.
   Enforced monotonicity cannot demonstrate learned chronological accuracy.
   Metadata reports `interval_alpha=0.99`; obtain its definition and the meaning
   of `profile_range_ci_ma` before claiming any confidence or coverage level.
   The 0.1 Ma output grid is a numerical setting, not demonstrated age resolution.
4. **Fossil/history extension — W52-USE03.** Test one registered turnover
   contrast against held-out collections/regions and independent chronology.
   Propagate dating, synonymy, preservation and sampling alternatives and compare
   preservation-only rivals. Score observable consequences; OneStrata's own
   reconstructed diversity curve cannot serve as ground truth. This retains the
   existing GC064 and broader scientific obligations without claiming a whole
   challenge or extinction narrative settled.

DATA owns case cards and independent evidence; PRODUCER owns
`examples/usage_geoscience/adapters/onestrata.py` and
`tests/test_usage_onestrata.py`; DELIVERY owns installed execution and reports.
PP02 integrates applicable native receipts, PP08 tests the consumer import, and
PP09 measures reproducibility. These components can be developed concurrently.
If OneStrata inputs or model provenance are unavailable, continue the controlled
pipeline and real climate control, and report the exact missing input. Such work
earns no OneStrata accuracy credit.

## Parallel implementation assignments

The plan is divided into [ten concurrent work packages](parallel-work-plan.md),
with a dispatch document for each implementer. The
[assignment manifest](../release/parallel-work-packages.json) gives every W-item
one primary steward, reserves edit paths, and defines shared interfaces and
integration gates. All ten can begin their listed immediate tasks; final
admission/acceptance still obeys the canonical W dependencies. Use these
assignments for execution and the batches below for integration order.

The [geoscience RSI management proposal](geoscience-rsi-management-proposal.md)
describes source data, generated scientific examples and workload-specific
compute accounting for GeoGPT-Research, GeoGPT-Verification, OneTokenizer,
GeoGPT-Extension Models, the 021 Science Foundation Model vision and the
100 Question Earth Challenge. The [sizing note](geoscience-rsi-workload-sizing.md)
derives illustrative resource ranges from problem scale, execution costs and
completion windows, including separate extension-training and 021-integration
workloads. These consume the scientific interfaces and qualification work
below; their data-production scenarios do not replace W55 or the existing
delivery commitments.

## Reliable geoscience RSI training

The 9 November 2026 design review adds **18 open acceptance checks to 12 existing
W-items**, with the same PP owners. The canonical requirements and their status
are the `Wxx-RSIxx` entries in
[`release/work-items.json`](../release/work-items.json); the
[`rsi_training_plan` contract](../contracts/project-completion.json) indexes their
priorities and use gates. This section specifies implementation order. It does
not create another status ledger, narrow W01–W55, or move the December dates.

The immediate objective is to make a scientifically meaningful reward safe to
consume in one narrow real geoscience training loop. Certificate acceptance,
mathematical correctness, empirical adequacy, training eligibility and model
promotion remain separate decisions. Mathematical exercises can earn explicitly
mathematical credit without claiming physical evidence. Agents may explore new
models and methods within the adopted task; they cannot change the criterion
used to score the same attempt.

### Priorities and implementation order

| Priority / order | Owner and canonical checks | Concrete implementation and required evidence |
| --- | --- | --- |
| P0 / 1 — close known validation gaps | PP07: W46-RSI01, W46-RSI02 | Retain failing regressions for indefinite covariance and allowance inflation. Implement checked PSD validation with explicit singular-matrix handling. Bind measurement/discrepancy allowances, tolerance and thresholds to adopted pre-outcome evidence and deterministic/probabilistic meanings. Preserve the original rejected prediction as a negative control. |
| P0 / 1 — freeze evaluation authority | PP08: W40-RSI01 | Extend existing admission with a generation manifest binding checker/build, profiles, evaluator, reward policy, task, producers and trust policy. Learner proposals cannot activate themselves. Current withdrawal overrides a frozen snapshot; upgrades receive a separately reviewed generation identity. |
| P0 / 2 — preserve exposure and training ancestry | PP08: W49-RSI01, W49-RSI02; PP05: W44-RSI01 | Record access before serving feedback, including scores, debugging, corrections, retrieval and checkpoint selection. Track transformed/derived source families through training releases and checkpoint descendants. Bind a valid cross-generation selection/holdout protocol and deployment-appropriate geographic, event, instrument and temporal splits. Rehearse crash/retry and withdrawal propagation. |
| P0 / 2 — define useful scientific outcomes | PP07: W46-RSI03, W47-RSI01; PP10 with Earth/model/dataset owners: W52-RSI01 | Adopt one real pilot task, observation operator and uncertainty model; implement its required vector/nonlinear/missing/censored semantics or block the affected scope. Define meaningful credit for predictions, identified sets, falsification and justified abstention, with controls against blanket abstention and vacuous intervals. Adopt source-family confirmation and a frozen baseline before outcomes. |
| P0 / 3 — enforce reward eligibility | PP02: W48-RSI01, W48-RSI02 | Implement `contracts/rsi-reward.json` and one consumer in `scicert/policy/training.py`, integrated through existing API/CLI/SDK. Bind exact task/request/root, authority, assumptions, ceilings, resources and generation. Export a reasoned eligibility decision plus bounded exploratory feedback; preserve unsupported, inconclusive, resource-limited and internal-error outcomes. |
| P0 / 4 — qualify the selected training interface | PP10: W53-RSI01, W54-RSI01 | Test the installed scoped artifact with actual required native/runtime evidence and independently controlled host authority. Review the evaluator boundary with authority-flattening, task-substitution, covariance, inflation, hidden-feedback, duplicate-reward and source-alias attacks. Obtain separately accountable scientific adoption of empirical assumptions. |
| P1 / 5 — measure cost and independent transfer | PP09: W50-RSI01; PP10: W51-RSI01 | Measure witness generation, checking, p50/p95 latency, memory, cold/warm cache, unsupported cases and timeouts on the pilot workload. Audit common simulator/code/data ancestry; retain independent observations or a justified independent implementation. Synthetic curriculum alone cannot establish physical transfer. |
| P1 / 6 — evaluate two actual learning updates | PP10 with Imbra/Mixle and model/dataset owners: W52-RSI02, W54-RSI02 | Retain initial checkpoint and two actual updates, dataset ancestry, every attempt and fresh or validly reused confirmation for each generation. Compare scientific utility at matched inference/tool budgets and report training cost. Separate weight gains from harness/tool changes. Retain independent promotion/rejection decisions and a withdrawal/rollback rehearsal. |
| P2 / 7 — close full-project evidence | PP10: W55-RSI01 | Consume the above evidence with every existing W01–W54 obligation for the exact release. Pilot success, model promotion and full-project completion do not grant production authorization. |

P0 prevents invalid rewards and compromised confirmation; it comes before trusted
scientific-reward training. P1 blocks promotion and claims of RSI improvement.
P2 is mandatory full-project closure, not an optional cleanup task. Work on
independent artifacts can proceed concurrently; each RSI acceptance check records
its prerequisite checks in `depends_on`. These are scoped deliverable dependencies,
not replacements for the broader W-item qualification graph. In particular,
W54-RSI01 is the pretraining boundary review and W54-RSI02 is the later promotion
review, avoiding a requirement for training results before training can begin.

### Concrete contracts and ownership

The reward contract must bind the externally adopted task and target; admissible
candidate/model changes and assumptions; requested evidence authority; observation
and uncertainty policy; risk/accuracy/usefulness thresholds; compute and attempt
limits; feedback/scoring version; deduplication identity; and evaluator/generation
manifest. An eligible receipt must retain the exact conclusion and remaining
obligations. A proof of a weakened claim, a wider uncertainty allowance, duplicated
certificate, `CONTRACT_ACCEPTED` flag, or human preference cannot substitute for
the contracted scientific outcome. Bounded intermediate scores remain exploratory
unless their own authority is established.

PP08 implements `contracts/rsi-lineage.json` and
`scicert/campaign/training_lineage.py` using the existing recorder, admission and
withdrawal lifecycle. Record source/derived-source families, access and feedback
events, protocol/risk consumption, task/run/receipt identities, curation decisions,
dataset releases and parent/descendant checkpoints. Unknown prior exposure cannot
be relabeled clean. Rollback or retraining is an external model-owner action;
SciCert reports affected ancestry and eligibility, never asserts automatic
unlearning. Confirmation data later used for training loses its independent role
for those descendants unless an applicable reuse theorem/protocol justifies it.

Earth/domain and dataset owners (E02) adopt the scientific objective, observation
model, split unit and thresholds. Imbra/Mixle and human-led model/dataset teams
(E03) own execution, training, dataset/checkpoint releases and promotion actions.
Runtime owners (E04) supply actual native/isolation/capacity evidence. SciCert
owns verification and evidence contracts. Missing external inputs keep the
affected check open. The existing literature-and-proof technical-review option
remains available; it does not replace empirical task adoption by the accountable
scientific authority.

Implementation/test and evidence paths are reserved to their existing owners
in the parallel manifest. The 10 November checkpoint below distinguishes
implemented portions from still-planned outputs using each check's
`development_progress`. Neither a reservation nor a local implementation is
qualification. Reuse the common types, receipts and policy machinery.

### Use gates and pilot protocol

1. **RSI-TRAIN:** all 13 referenced P0 checks must have actual evidence for the
   selected scope before consuming scientific rewards as trusted training data.
   Isolated development rehearsals may proceed with explicit unqualified labels.
   A scoped pilot needs its applicable profiles/native/runtime qualification;
   it does not require every unrelated general profile to be complete.
2. **RSI-PROMOTE:** RSI-TRAIN plus the four P1 checks permits assessment of each
   exact checkpoint against the adopted improvement/regression criteria. A valid
   experiment may find no improvement; retain that result and reject promotion.
   Two completed updates or a higher certificate pass rate is not an improvement
   criterion. A later checkpoint must never validate an earlier checkpoint's
   deployment retroactively.
3. **RSI-RELEASE:** both earlier evidence gates plus W55-RSI01 feed full-project
   acceptance alongside the unchanged G01–G07 completion gates. Production
   authorization remains separate. Passing the plan checker establishes none of
   these use decisions.

Before executing the pilot, W52-RSI01 must freeze the held-out family definition,
sample/attempt budget, metrics and justified thresholds with domain/model owners.
Measure useful scientific accuracy or decision utility, uncertainty calibration
where applicable, identified-set/abstention behavior, failures, supported-task
coverage and cost. Choose statistical inference and repeat counts appropriate to
the source-family unit with W44; do not invent a universal sample size or target
improvement percentage. Keep a frozen baseline and controlled comparisons of
weights, harness/tools and compute. Use independent observations or justified
independent references, and keep training-time feedback outside confirmation.

The pilot family is an accountable external selection, not a renaming of the
historical GC031/GC042 cases or December demonstrations. Existing required real
replays remain required. Retain the actual pilot at
`release/rsi-pilot-evaluation.json` and its decisions at
`release/rsi-promotion-review.json`, with immutable candidate-specific source/run
artifacts beneath the existing PP handoff directories. A failed promotion is
evidence about the experiment; it does not close an improvement claim.

### First regression work and planning verification

The original W46 regression fixtures record two acceptance errors. The old
covariance check accepted `[[1,2],[2,1]]` despite its negative eigenvalue, and
an unsupported increase to structural discrepancy could change the local
validation result. The host covariance check now uses exact symmetric
elimination. In the basic native validation profile, GeoLean reconstructs
covariances from original packet bytes and checks matrices through dimension
16 for one calibration and one held-out measurement. It proves nonnegativity
of the real quadratic form, proves strict positivity for positive definite
matrices, and checks a nonzero null direction for singular matrices. The
regressions include a three-channel indefinite matrix whose pairwise
submatrices pass. Empirical adequacy, adopted uncertainty allowances, and
qualification for physical use require their own evidence.

Native adopted scalar validation reads the original request, allowance bases,
observation cells and affine operator. Its CSV profile accepts bounded
unquoted ASCII tables and handles point readings, finite censored brackets
and missing observations. It checks a declared two-point calibration and
the exact three-channel allowance sum against the original threshold. A
missing held-out reading leaves the decision open unless an available
contradiction already warrants rejection. Host content addressing selects
the original bytes. The signed validation path retains the separately
checked ordering of adoption and held-out access.

The initial existing regression command is:

```sh
python -m pytest tests/test_quantitative_validation.py tests/test_campaign.py tests/test_federated_campaign.py tests/test_statistical_procedures.py -q
```

It exercises existing validation behavior. Eligibility tests now exist in
`tests/test_training_eligibility.py`; cross-generation lineage tests remain
planned. Owner handoffs must add applicable installed/native, empirical and
adversarial evidence; existing host passes do not satisfy the full RSI checks.

Validate this plan's coverage, dependency order and package ownership using:

```sh
python tools/check_work_plan.py --output specification/work-plan-review.json
python tools/check_parallel_work_plan.py --output release/parallel-work-plan-review.json
python -m pytest tests/test_work_plan.py tests/test_parallel_work_plan.py -q
```

## Scientific implementation track

The coupled Earth-science application adds **20 open `Wxx-SCIxx` checks across
14 existing W-items**, with **60 named acceptance-test scenarios** in the
[canonical ledger](../release/work-items.json). Each check records its exact
prerequisites, positive and negative outcomes, and planned test files. The
`scientific_implementation_track` in the
[completion contract](../contracts/project-completion.json) binds their stages
and five required case meanings to the current Earth corpus. Existing PP owners
retain responsibility; the dispatch manifest reserves their future outputs.

This track must demonstrate useful verification of representative claims linking
fossils, climate and Earth dynamics across declared scales and horizons. It does
not promise that all Earth problems are decidable or demand solutions to five
entire grand challenges. The existing 100-contract inventory, real GC031/GC042
pilots, December commitments, original W01–W55 requirements and production gates
remain in force. Scientific acceptance requires actual evidence; adding these
requirements establishes no method, physical conclusion or RSI improvement.

### Dependency order and scientific acceptance

The stages below are an integration order. Owners can develop independent
mathematics, audit sources and build fixtures concurrently. The check-level
`depends_on` graph is authoritative for these deliverables; broad W-item
qualification dependencies still apply. In particular, W52-SCI01 is early task
adoption and W52-SCI02 is later demonstration, so choosing cases does not wait
for the implementation those cases are intended to guide.

| Stage / check and owner | Required prerequisites | Implementation and decisive acceptance tests |
| --- | --- | --- |
| SCI-FOUNDATION: W38-SCI01 / PP01 | Existing scientific context | Type physical time, age, sediment depth, deposition events, reference epochs, uncertain chronology, spatial support/paleogeography and averaging maps. Converting BP/calendar units and frames preserves the claim and uncertainty; substituting nominal fossil age or an average for an instantaneous state rejects. |
| SCI-FOUNDATION: W52-SCI01 / PP10 + E02 | W38-SCI01, W40-RSI01 | Adopt all five case endpoints and one integrated investigation before confirmation. Bind data, task, profile, horizon/scale, useful-error/risk limits, owner, budget and source/model-family holdouts. Missing real data, a renamed toy case or a post-outcome threshold cannot pass. |
| SCI-METHODS: W42-SCI01 / PP03 | W38-SCI01 | Check conservative transfer on nonmatching meshes and evolving geometry, boundary fluxes and applicable mass/energy/carbon/sediment budgets, plus local/QoI accuracy. Independently integrable and actual producer cases must meet useful bounds. A conserved outlet total cannot hide cancelling local errors. |
| SCI-METHODS: W43-SCI01 / PP04 | W38-SCI01, W42-SCI01, W52-SCI01 | Admit required stiff nonlinear PDE/ODE/DAE and multirate coupling profiles with spatial/time, splitting, lag, interpolation and algebraic/event errors. A coupled reference and real-case QoI must be enclosed usefully. Changing lag, step ratio, constraints or resets invalidates stale component witnesses. |
| SCI-METHODS: W43-SCI02 / PP04 | W43-SCI01 | Connect resolved dynamics to averaging/reduced models, closures and memory with declared validity domains and output-error bounds. Compare resolved/reduced observables under refinement; reject an omitted slow variable, unresolved memory or extrapolated closure even when a fitted trajectory agrees. |
| SCI-METHODS: W44-SCI01 / PP05 | W38-SCI01, W44-RSI01, W49-RSI01 | Preserve shared chronology, proxy/calibration, specimen, site and model ancestry in joint uncertainty and effective evidence. Check a known dependent reference; duplicated fossils, dates or derived proxies cannot multiply independent information. |
| SCI-METHODS: W46-SCI01 / PP07 | W38-SCI01, W52-SCI01, W46-RSI01/02 | Implement source-bound age-depth and dating/calibration operators with reservoir/systematic bias, hiatus, mixing and reworking. Retain joint age uncertainty and independent dating controls. A nominal-age collapse or climate-tuned chronology reused as independent climate evidence rejects. |
| SCI-METHODS: W46-SCI02 / PP07 | W38-SCI01, W52-SCI01, W46-RSI01/02 | Model environment/biology through deposition, transport, preservation/diagenesis, exposure, collection, detection and taxonomic/classifier error. Recover a controlled generative case and test independent real observations. Preservation/sampling-induced turnover must not become biological turnover; absent recovery cannot automatically mean absence of life. |
| SCI-METHODS: W43-SCI03 / PP04 | W43-SCI02, W44-SCI01 | Distinguish finite trajectories, long-window distributions/statistics and event/transition targets. Test a useful long-horizon observable with accounted spin-up, dependence and approximation errors. Reject unjustified mixing/stationarity across a regime shift and trajectory claims after enclosure growth becomes useless. |
| SCI-METHODS: W45-SCI01/02 / PP06 | SCI01: W46-SCI01/02, W44-SCI01; SCI02: W45-SCI01, W43-SCI03 | Jointly infer chronology, physical state and observation parameters; then certify continuous/multimodal historical inverse and robust bounds. A tractable reference must retain separated age/history modes and calibrated target uncertainty. Reject mean-age overconfidence, a dropped posterior mode or hidden model/prior sensitivity. |
| SCI-METHODS: W47-SCI01 / PP07 | W45-SCI02, W46-SCI02, W47-RSI01 | Compare compatible historical worlds and identified conclusions. Two tectonic/forcing/preservation histories with indistinguishable observations must remain ambiguous; independent distinguishing evidence may narrow the set. Temporal precedence or fit alone cannot establish a causal mechanism. |
| SCI-INTEGRATION: W48-SCI01 / PP02 | W43-SCI03, W47-SCI01, W52-SCI01, W48-RSI02 | Compose the actual source → coupled/reduced physics → uncertain chronology → fossil/proxy operator → joint inference → identified conclusion → reward graph. Preserve numerical, statistical and empirical conditions separately. Swapping a chronology, closure, target or source must invalidate the composed receipt. |
| SCI-INTEGRATION: W50-SCI01 / PP09; W51-SCI01 / PP10 | W50: W48-SCI01, W50-RSI01; W51: W52-SCI01, W51-RSI01 | Measure actual full-chain native cost, p50/p95 latency, memory, cache states, supported fraction and useful-bound fraction across declared scales/horizons. Supply replaceable physics, chronology and observation/inference producers; audit shared code/data/model ancestry. Easy-case-only timing or two wrappers around one model cannot establish capacity or independent corroboration. |
| SCI-INTEGRATION: W53-SCI01 / PP10 | W48/50/51-SCI01, W53-RSI01 | Replay through installed API/CLI and required native clean hosts. Original source/proof identities, chronology/observation semantics and empirical limits survive packaging, export and revalidation. No weaker fallback, missing evidence or lost exposure lineage. |
| SCI-EVIDENCE: W52-SCI02, W54-SCI01 / PP10 + E01/E02 | W52-SCI02: W52-SCI01, W53-SCI01; W54-SCI01: W52-SCI02, W53-SCI01 | Execute all five real endpoints and the integrated investigation, then review the exact candidate independently. Each needs a scientifically useful positive result and a negative/alternative-history control. Synthetic-only demonstrations, scalar toy substitution and all-unsupported output cannot establish the required capability. |
| SCI-RSI: W54-SCI02 / PP10 + E03 | W54-SCI01, W52-RSI02, W54-RSI02 | Evaluate two actual training updates across adopted coupled regimes, horizons and fossil histories at matched inference/tool budgets with recorded training cost. Measure independent scientific utility, uncertainty and identification/abstention behavior, not receipt counts. Separate weights from tool/harness changes, retain failed attempts and rehearse withdrawal. |
| SCI-ACCEPTANCE: W55-SCI01 / PP10 | W54-SCI02, W55-RSI01 | Require the complete scientific dependency closure with every original project and RSI obligation for the exact candidate. Omitting a case, proof, empirical adoption or independent transfer result blocks the corresponding acceptance claim. Production authorization remains separate. |

The new suites include `tests/test_multiscale_transfer.py`,
`tests/test_multirate_coupling.py`, `tests/test_model_reduction.py`,
`tests/test_long_horizon_dynamics.py`, `tests/test_chronology_observations.py`,
`tests/test_fossil_observations.py`, `tests/test_chronology_inference.py`,
`tests/test_historical_uq.py` and `tests/test_historical_identification.py`.
The ledger names the remaining integration, distribution, evidence and RSI tests.
Some suites now run against bounded local profiles; others remain planned.
The ledger's dated `development_progress` records actual source/test evidence
and the remaining scope for each check. Complete them with the method profiles
and original-byte proof/axiom checks they exercise. Synthetic
known-truth tests establish numerical/inference behavior; independent field or
laboratory evidence supports empirical adequacy for the adopted domain.

### Required Earth demonstrations

W52-SCI01 must select concrete datasets and task endpoints with chronology,
paleontology and Earth-domain owners. Their definitions must preserve these
corpus meanings; a replacement problem requires an explicit contract review.

| Earth case | Required representative claim and control |
| --- | --- |
| GC008 — Climate response and feedback across forcing patterns/timescales | Verify an adopted response or feedback observable under coupled, reduced and horizon-appropriate dynamics; test a changed forcing/regime where the old closure or stability evidence fails. |
| GC033 — Reconstructing past climates | Infer a climate target jointly with chronology and proxy uncertainty; compare alternative chronologies/histories and independently dated or otherwise independent observations. |
| GC035 — Abrupt past climate shifts | Bound an event/transition quantity under age uncertainty; distinguish a genuine supported transition from alignment artifacts, assumed stationarity or chronology-induced ordering. |
| GC051 — Tectonics, climate, erosion and mountain evolution | Compose conservative landscape/solid-Earth/climate transfers over adopted scales; compare competing uplift/forcing/erosion histories against independent constraints. |
| GC064 — Biodiversity through fossilization, preservation and sampling | Infer a declared biodiversity/environment target through an explicit fossil observation process; challenge preservation/detection changes that imitate biological change. |

Also require **one integrated investigation**: test whether an adopted
tectonic/forcing and weathering history explains independent climate proxies and
fossil observations across an explicitly chosen interval. Carry chronology,
transport/preservation/sampling, numerical/reduction error, dependence and
alternative mechanisms through the same checked graph. This may reuse audited
components from the five cases, but must add a composed scientific conclusion and
an adversarial alternative; five disconnected demonstrations do not satisfy it.
A legitimate conclusion may be a useful identified set, a bounded prediction or
falsification. A unique reconstruction of the unknown true Earth history is not
an acceptance condition.

Before inspecting confirmation results, register each target's useful-error or
risk limits, horizon/scale grid, null/baseline, accepted assumptions, scientific
decision, coverage expectations, split unit, compute/attempt budget and protocol
for repeated evaluation. Use source/site/section/taxon/event/model families as
appropriate; random splits of correlated rows are insufficient. Include admitted
in-domain cases and shifted regimes, and report failures and unsupported
fractions. Review numerical enclosures separately from empirical calibration and
model discrepancy. No universal tolerance, sample size or improvement percentage
is imposed without the adopted task and evidence needed to justify it.

### Evidence, RSI scope and handoff

Reserve the adopted endpoints in `contracts/earth-scientific-track.json`, actual
case results in `release/earth-scientific-demonstrations.json`, independent review
in `release/scientific-track-review.json`, and training-transfer evidence in
`release/scientific-rsi-transfer.json`. PP10 owns these future aggregate artifacts;
each implementer retains exact candidate/source/request/task/law/chronology,
producer/build/environment and command/result identities in its existing handoff
directory, with unresolved premises and actual native/empirical evidence.

The existing RSI-TRAIN gate continues to govern the narrow pilot. Before using a
new scientific task's rewards as trusted training data, qualify its applicable
method/evidence dependency closure and obtain independent pretraining review;
narrow pilot approval is not broader scientific authority. Qualification data
must be exposure-tracked and separated from subsequent model confirmation.
W54-SCI01 is required for the track's broader scientific-capability claim;
W54-SCI02 additionally requires independently demonstrated learning transfer.
Running two updates without improvement records a failed experiment and cannot
close the improvement claim. W55-SCI01 makes this follow-through mandatory at
full-project acceptance without granting production authority.

E01 supplies technical review; E02 supplies real sources, chronology/paleontology
and domain adoption; E03 supplies actual producers, datasets, checkpoints and
training/promotion actions; E04 supplies approved native/runtime hosts. Missing
inputs remain explicit blockers. Their delivery and compute needs must be
scheduled by the existing owners rather than inferred from this plan's addition.
The planning commands above validate coverage, dependencies, test definitions,
case identity and dispatch ownership only. All 20 checks remain
`NOT_ESTABLISHED` until their actual evidence is reviewed.

## Historical execution checkpoint — 10 November 2026

The [development audit](../release/progress-review-2026-11-10.json) examines
HEAD `5511c8ec42b8d609da08b3a25e350cd47bae3b02` plus the current working tree.
It records current source hashes, historical handoff/source comparisons and a
fresh full host run: **2,025 passed, 612 environment-dependent skips, no failures
or errors**. This run preceded the planning-only edits and did not perform fresh
native qualification. The broader specification still fails **39 of 288** checks;
these failures concern retained evidence, source/runtime bindings and capability
closure. Historical reports keep their original candidate identities.

| Measure | Current state | Interpretation |
| --- | --- | --- |
| Original W01–W55 development | 21 IMPLEMENTED_LOCAL, 33 PARTIAL, 1 OPEN | Local components exist; work sizes differ, so this is not a percentage complete. |
| Scientific track | 11 of 20 checks have direct partial implementations; 9 remain open at their scoped deliverable | All 20 full acceptance checks remain NOT_ESTABLISHED. |
| RSI track | 5 of 18 checks have direct partial implementations; 13 remain open at their scoped deliverable | All 18 full acceptance checks remain NOT_ESTABLISHED. |
| Qualification | 0 of 55 W-items qualified | No full-project, broad scientific-capability or RSI-improvement claim. |

The implemented scientific portions include nested FEM/operator/functional
transfer; affine multirate coupling; projection/reduction and finite-horizon
observable bounds; dependent proxy accounting; finite age/history mixtures;
dated-control and fossil observation operators; compatible historical worlds;
and a composed host science-to-reward route. These are useful foundations, but
finite tables, affine examples and declared source digests do not satisfy the
general stiff, continuous, empirical and multiscale requirements.

The latest retained dynamics handoff adds literal-canonical original-byte
single-step vector-quadratic stage, defect, Lipschitz and Gronwall replay. Its
source/proof/tests have further dirty edits in this checkout. Treat the retained
run as evidence for its recorded source, and obtain fresh affected native replay
before crediting the changed implementation. General multistep/native trajectory
support remains open. Admission immutability, recorder identities, capacity-record
validation, producer-run intake and candidate-bound technical-review guards also
have local implementations; restart from these rather than repeating the old
R01 fix or rebuilding already-present consumers.

### Broader scientific integration order

The first complete end-to-end example above now takes execution priority. This
audit's broader scientific follow-through remains required after that milestone.

All ten packages retain independent starts and exclusive write ownership. Their
[current assignments](parallel-work-plan.md) and dispatch documents now specify
one concrete next handoff each. Sixty newly added source/test/contract files now
have explicit reservations. PP02 owns shared public dispatch, registry and the
top-level Lean import file; PP10 owns canonical ledgers and aggregate evidence.
Method owners submit scoped integration patches to these owners while continuing
work in their own modules. Freeze the intended dirty work into a reviewed common
checkpoint before distributing branches/worktrees; this audit does not create
those execution branches or authorize competing edits in this checkout.

1. **Start foundational work together:** PP01 implements shared time/age/depth
   semantics; PP07 fixes PSD and adopted-allowance checks; PP08 implements frozen
   evaluator/exposure lineage; PP10 obtains real task/data/threshold adoption.
   The covariance counterexample `[[1,2],[2,1]]` still receives
   `LOCAL_DECISION_VERIFIED` despite determinant −3. No physical qualification is
   asserted, but this remains a P0 training blocker.
2. **Extend scientific methods concurrently:** PP03 handles conservative
   component transfer; PP04 handles stiff/native multistep and useful-horizon
   bounds; PP05 handles procedure-level dependence; PP06 handles continuous
   historical inverse inference; PP07 handles empirical chronology/fossil warrants.
   Use pinned local fixtures while external adoption is pending. Final useful
   thresholds and evidence acceptance still depend on that adoption.
3. **Integrate and measure incrementally:** PP02 composes each admitted slice;
   PP09 measures exact current native/runtime cohorts; PP10 builds installed
   candidates and obtains actual producer witnesses. A method need not wait for
   every unrelated package to finish before offering a scoped consumer fixture.
4. **Retain final gates:** execute five real Earth endpoints plus the integrated
   investigation, obtain independent review, then assess actual learning updates
   with protected confirmation. Narrow RSI training and broad scientific claims
   retain their separate acceptance boundaries.

The five-case endpoint contract, integrated scientific demonstration, scientific
review/transfer artifacts, training lineage contract/implementation and actual
RSI pilot/promotion records are still absent. Generic capacity and producer
record consumers do not fill those gaps. External data, domain adoption, approved
runtime hosts and model-owner training actions remain explicit deliverables.
The December dates below are unchanged commitments, not completion forecasts.

## Historical execution checkpoint — 9 November 2026

The following records the earlier review and follow-up; its counts and findings
are historical. Use the 10 November audit and per-check development records for
current implementation progress.

The [review of the new work](reviews/2026-11-09-kimi-review.md) covers
`5bd788e..8a14a27` and identifies the additional uncommitted model-graph work.
The series adds scientific declaration/request replay, finite joint-calibration
coverage, restricted compatible-world witnesses, typed affine transport,
reviewed method dossiers and cross-recorder identity. These are substantial
local components. They still need consolidation with the existing actual
PDE/measure/statistical semantics and installed certificate roots.

Two findings come first: admitted method/profile records retain mutable caller
state (R01), and a historical throughput report was rebound to a new source hash
without new measurements (R02). Both reproduce despite the green host suite.
The [review evidence](../release/plan-review-2026-11-09.json) records 1,424 host
passes with 550 skips, five representative fresh Lean checks, exact source
subjects and the limits of those runs. At that review, the uncommitted graph's
README-named native report was absent and its claimed results were not credited.

The G00 follow-up freshly generated that report: 187 modules, 39 axiom audits,
64 cases and 25 graph cases pass, with six fully hash-confirmed graph
acceptances and one intentional hash-pending forgery. The retained G00 full
host run has 1,440 passes and 549 explicit skips. The parallel-plan tests pass
24 cases and the canonical plan rejects 24 adversarial mutations.

PP10 retired the historical review-artifact template generator: its replacement
is side-effect free, exits with an error, and leaves the authored work,
research, profile and rendered-specification ledgers untouched. Four obsolete
development-status guards were repaired against current reports and commands.
The live specification checker now records a missing retained W27 object as a
failed check instead of crashing. Its complete post-repair report fails 41 of
288 checks: 38 unresolved original evidence/source/runtime failures plus three
previously masked checks for the absent W27 object, its evidence path and the
rendered link to that path. W53/W54 must resolve each remaining failure against
the correct subject; none is waived by this update.

Development remains **21 IMPLEMENTED_LOCAL, 33 PARTIAL, one OPEN**; all 55 items
remain **NOT_QUALIFIED**. Existing installed checkpoints cover their frozen
subjects only. The interrupted unit-scale installed qualification is unfinished.
Follow the [next implementation batches](#next-implementation-batches), rather
than starting another set of independent declaration or proof runners.

## Earth Challenge December delivery

The original SciCert delivery directive targets five GeoGPT scientific
demonstrations on 12 December. The Earth owner's
`docs/discovery_update_plan.json#/release_delivery` at `c4020c024` schedules
public reference recovery on 12 November, independent splits on 20 November,
scoring qualification on 27 November, release rehearsal on 4 December and
public release on 8 December (Asia/Shanghai). Its milestone list ends on
8 December. Treat 12 December as the earlier SciCert demonstration target
pending a current Earth owner record. PP10 records each source commit and
date when updating the cross-project handoff. The table below retains the
SciCert integration targets. [Scope crosswalk](reviews/2026-11-19-work-plan-review.md#4-distinguish-portfolio-inventory-from-delivered-scientific-capability)

SciCert supplies the full scientific certification workflow and source-bound
certificates and profiles, with GeoLean providing its Lean formal verification.
Profile qualification still requires the applicable evidence and review. Earth owns scientific task adequacy,
admission and adjudication; Mixle supplies replaceable numerical/statistical/UQ
producers; Imbra executes Programs and comparisons; GeoGPT owners supply the
language, vision, seismic and other specialist models. Generalist comparisons
include Claude, ChatGPT, Kimi and Qwen in separately recorded native-system and
capable public-tool agent tracks. A receipt's mathematical/numerical scope cannot
be strengthened into physical validation or a scientific advance.

| Due in 2026 | Work and owner | Required handoff |
| --- | --- | --- |
| Nov 6–9 | W48/W51/W52 maintainers with Earth and component owners | Name accountable reviewers; inventory currently admitted profiles, installed checker and actual producer evidence. Mark unsupported or unqualified capabilities explicitly. |
| Nov 12 | W52 case owner with disciplinary reviewers | Map all 100 current task meanings and the 8–10 demonstration candidates to required profiles or blockers. Record exact task/claim hashes, current coverage lineage and justified fidelity/uncertainty requirements. |
| Nov 20 | W38–W48 owners as consumed; W51 producer owner | For the five selected cases plus reserves, deliver the needed source-bound types, witnesses and positive/negative fixtures, qualified profiles and pinned producer interfaces. No synthetic replacement for unavailable physical evidence. |
| Nov 27 | W48/W51/W52 with Imbra | Execute development integration and reject wrong task versions, units, grids, model regimes, covariance/assumptions and leaked references. Preserve unsupported and conditional decisions. Earth-runner admission remains required. |
| Dec 1 | W48/W53 owners | Lock installed checker/build, registry, applicable profiles, producers and task bindings for confirmation. A narrow campaign distribution declares exactly which profiles are available. |
| Dec 4 | W52/W53 with Earth release owners | Supply the frozen, installed evidence bundle and the scoped outcomes at the Earth release rehearsal. Record blockers against the selected cases. |
| Dec 7 | W52/W53 and independent reviewers | Retain clean-host installed replay, scoped receipts, revocation/current-trust checks and all relevant review evidence for the exact confirmation candidate. |
| Dec 8 / 12 | Interface and case owners | Release replay/interface documentation and support the evidence-backed demonstrations. Publish only the verification strength actually established. |

The historical GC031/GC042 near-term cases and GC006/GC025/GC076 stretch cases
are **engineering selections, not the five demonstration problems**. Preserve
their original contracts and results. Reconcile them with the revised Earth
parent and active task before reuse; in particular old GC042 F3/well or synthetic
inverse-case receipts do not certify a mantle-heterogeneity development. Stable
IDs alone are insufficient. The 324-identity coverage baseline (100 tasks, 161
components, 63 subtests) also needs an explicit versioned mapping to the current
Earth contracts; it does not replace Earth's 70 source-requirement traceability.

Each handoff includes task/claim hashes, dataset/reference/split identities,
producer/build and checker/registry versions, scientific types and units,
uncertainty channels, exact certificate authority, rejection outcomes, resource
measurements and replay instructions. Candidate cards and qualifying outcomes
remain with Earth; this plan does not select or qualify five cases.

Only profiles necessary for a selected case gate that case. W55 still requires
every full-product obligation; a narrow campaign release must not be called full
SciCert completion. Missing required profiles block the affected claim. A
replacement verification route requires a reviewed scientific contract change
before confirmation, never a silent downgrade after failure.

## Full-project coverage

The original 37-item plan was expanded because feasibility experiments and the
core package gate did not cover generalization, integration or full scientific
acceptance. The table below records that coverage obligation, not a claim that
each component still needs implementation from scratch. Current remaining work
and acceptance checks are in the W38–W55 ledger.

| Gap | Required resolution |
| --- | --- |
| Working codecs/proofs in several experimental formats, with host binding still open | W38–W40: one scientific type system, exact source-to-claim correspondence and an executable extension/admission lifecycle |
| Numerical foundations plus normalized 1D/fixed-fan examples | W41–W43: rigorous arithmetic/solver certificates, general 2D/3D FEM and validated nonlinear/time/coupling methods |
| Finite stopping/change-of-measure/posterior examples | W44–W45: general measurable statistical procedures and non-finite-law forward/inverse/robust UQ |
| Synthetic discrepancy/identifiability experiments | W46–W47: measurement-aware quantitative validation, nonvacuity, authority effects and scientific target transport |
| Research runners outside the shipped public checker | W48: all required profiles through one installed frontend/API/CLI, common proof DAG and receipt model |
| Local campaign/origin and worker experiments | W49–W50: production federation/sampling evidence, hard resource limits, native platforms and reproducible runtime trust closure |
| Producer API maps and data-only qualification contracts | W51: actual retained producer source/tests, code verification and independently qualified replaceable adapters |
| Earth coverage and synthetic/archived diagnostics without real pilot completion | W52: reviewed coverage for all requirements and actual GC031/GC042 cross-project acceptance cases |
| Historical 0.2 packaging and core review mistaken for a complete new system | W53–W55: full scientific distribution, integrated independent review and authenticated final acceptance |

The original W01–W37 IDs, statuses and implementation evidence remain intact.
Each now names the later work that closes its generalization/integration
obligations. Eighteen new items, W38–W55, have local development implementations
and scoped evidence commands; their external scientific, native-platform,
real-data and independent-review gates remain explicitly unqualified. Each has
an owner role, dependencies, planned artifacts, execution steps, acceptance
obligations, rejection cases and links to applicable research/discovered work.
Local contract checks do not establish completion.

## Required scientific baseline

The system cannot decide every scientific statement. It must support extension
under a fixed, audited kernel/registry contract and report unsupported claims
honestly. That extensibility does not permit removing the baseline below simply
by renaming a difficult required method as unsupported.

| Required family | Minimum delivered behavior |
| --- | --- |
| Scientific language | Dimensions/units and affine quantities, frames, domains, spaces/norms, model/QoI/law/procedure contexts; actual target existence or set-valued semantics; typed equality/transport, refinements and authority/information effects |
| Exact source meaning | Bounded original-byte decoding and graph resolution through scientific typing, source-indexed denotation and actual common certificate/report/process-root proofs; explicit version adapters and migrations |
| Arithmetic/solvers | Checked exact or outward-rounded witnesses, operator identity, stability/inverse bounds, true residuals and QoI bounds; explicit data, roundoff, solver and other error channels |
| FEM | Coercive second-order elliptic P1 problems on admitted general shape-regular simplicial meshes in both 2D and 3D, with physical integral/Sobolev interpretation, boundary/geometry/quadrature checks, computable reliability/QoI bounds and refinement/convergence contracts |
| Dynamics/coupling | Validated finite-dimensional nonlinear solves, actual ODE discretization/defect-to-trajectory bounds and stable typed interface composition; unresolved chaotic/long-horizon growth remains visible |
| Statistics | Bounded real-valued iid coverage; filtration/stopping-valid sequential inference; an explicit dependent-law profile; exchangeability-based conformal coverage; support/weight-checked rare-event inference; simultaneous numerical/failure/selection budgets |
| UQ | Non-finite-law forward bounds, continuous posterior normalization/approximation transport and continuous-domain robust/global dual witnesses; surrogate, distribution, sampling and numerical uncertainties remain separate |
| ASCI validation | Code verification and solution verification distinct from physical validation; PIRT/hierarchy, measurement operators/covariance/bias/censoring, independent calibration/validation, quantitative discrepancy and intended-use decisions |
| Scientific inference | Conservative assumption/authority effects, compatible nonempty worlds where qualification requires them, identified sets and explicitly assumed causal/target/domain transports |
| Supported product | One installed checker/frontend/API/SDK/receipt pipeline, versioned profile admission, qualified runtime/caches, external-producer conformance and current-trust incident replay |

The source-bound numerical/statistical examples remain useful regressions, but
the required methods must work beyond their saved instances. Manufactured
solutions and convergence plots support code verification; they do not replace
a checked error bound for an arbitrary admitted instance. A conditional theorem
about a model/law is not a proof of acquisition validity or physical adequacy.

## Execution sequence and critical dependencies

Milestones are dependency gates, not calendar promises. Existing work W01–W37
supplies foundations, experiments and core infrastructure. Do not wait to finish
every research family before making progress on language/runtime integration.

| Phase | Work | Exit needed for the next use |
| --- | --- | --- |
| M6 | W38 scientific types; W39 common source correspondence; W40 profile lifecycle | Stable scientific meaning and an implementable independently controlled admission contract |
| M7 | W41 arithmetic/solvers; W42 FEM; W43 dynamics/coupling | General numerical certificates with source-bound, computable error witnesses |
| M8 | W44 statistics; W45 UQ | Law/procedure theorems and uncertainty transport beyond finite enumeration |
| M9 | W46 quantitative validation; W47 scientific authority/transport | Evidence-aware qualification with explicit physical, causal and nonvacuity obligations |
| M10 | W48 unified checker; W49 federated protocols; W50 hardened runtime; W51 producer qualification | General profiles available through one installed system with qualified infrastructure/producers |
| M11 | W52 real acceptance cases; W53 complete distribution | Reviewed real cross-project replay and a reproducible complete release candidate |
| M12 | W54 integrated literature-and-proof validation; W55 final project acceptance | All mandatory gates satisfied for the same exact candidate, scope and current trust; production authorization remains separate |

The main scientific path is W38 → W39/W41/W44/W46 → W42/W43/W45/W47 → W48.
W50 can advance from existing runtime foundations independently of this path.
W49 follows the admission/campaign foundations; W51 follows numerical method
qualification. W52 and W53 converge at W54. W55 depends on **every W01–W54 item**.
The canonical JSON dependency graph is authoritative and is checked for cycles.

### Next implementation batches

These batches refine the existing W-items; they do not introduce a separate
status system, relax dependencies or replace the December handoffs. Every batch
retains exact candidate identities, positive/adversarial evidence and unresolved
qualification obligations. A development slice can run before every broad
family is qualified; it cannot admit missing profiles by doing so. The dated next handoffs above and in each package specify the current starting point; these batches retain the broader integration obligations.

| Order / owners | Concrete work | Required exit evidence |
| --- | --- | --- |
| 1 — W40/W50/W54 | Retain the implemented R01 immutable-state and mutation regressions; extend current-trust/lifecycle controls into frozen evaluator generations and durable exposure lineage. Resolve R02 by preserving the measured historical subject and producing new current-source measurements; audit other metadata refreshes. | Regressions that mutate input charters/manifests, nested fields, receipts and lifecycle views cannot alter active retained state. A report with relabeled source hashes but no new execution evidence rejects. Actual fresh reports retain source, command, environment and result bindings. |
| 2 — W38/W39, consumed by W42/W44/W48 | Adopt one resolved scientific semantic contract. Map every new constructor to the existing rational SI dimensions, affine point/difference semantics, unit scales, actual measures/Dirichlet/variational spaces, model solution sets and statistical laws. Implement checked version adapters and graph resolution. | Constructor-to-denotation/root matrix; universal interpretation/identity/substitution/effect theorems; wrong-kind, dangling/cyclic/conflicting references reject. H1 labels, chart coefficients and nominal model IDs cannot discharge actual space, change-of-variables, PDE or target-membership obligations. |
| 3 — W39/W42/W44/W47/W48 with W40/W50 | Deliver one composed path through the installed public interface: original declarations/request → actual weak problem and model-defined integral QoI → solver/FEM error → continuous-law mean coverage → unit reading → explicitly scoped report/validation decision. Consume actual target membership for affine transport; connect finite joint calibration and compatible-world witnesses where applicable. Reuse the implemented graph and composed-chain paths; obtain current-source native evidence for each added or changed leaf before strengthening its receipt. | One exact installed candidate with source-bound mathematical roots, conditional realized-report roots and separately scoped intended-use decisions. Host-bypassed changes to task/model/material/boundary/unit/chart/law/assumptions/selector/risk/root/digest reject or leave explicit unmet obligations. Independently check every graph node, including unselected native nodes. No supplied ideal target scalar replaces the model target. |
| 4 — W41/W42/W43 | Extend existing numerical certificates: variable/coercive tensor materials, mixed/inhomogeneous boundaries, quadrature/geometry/reconstruction channels, dual QoIs and checked refinement/convergence; then broader nonlinear/time/coupling profiles under explicit stability/domain contracts. | General admitted 2D/3D meshes and non-manufactured candidates with computable instance bounds; actual coordinate/measure/gradient/operator transport where used. Bad coercivity, interfaces, refinement transfers and unresolved stability constants reject. Existing constant-scalar P1/RT0 foundations are reused. |
| 5 — W44/W45/W46/W47 | Extend joint-law/risk composition beyond finite examples; complete required dependence, sequential, conformal, rare-event and non-finite UQ families. Bind calibration/selection/measurement risks and shared bias to the actual study. Extend identified sets and explicit scientific transports without raising authority. | Marginal risks and procedure hypotheses have source-bound proofs/evidence; correlated events do not acquire product coverage. Real calibration/validation splits and observation operators are checked; unsupported empirical/causal/extrapolation claims remain explicit. Existing real negative control remains rejected until a scientifically different contract is warranted. |
| 6 — W49/W50/W51/W52–W55 | Consolidate governance and authenticated federation; qualify actual replaceable Mixle producers, native runtimes and clean-host installed builds. Reconcile all Earth task meanings and run reviewed real cases, then distribution, integrated review and final acceptance. | Actual producer source/runs and witness conformance; current-trust lifecycle and authenticated recorder evidence; candidate-bound native/resource/source-rebuild evidence; reviewed Earth coverage/cases. Declared-scope completeness stays distinct from global hidden-study completeness. All full-product gates remain required. |

For batch 3, begin with the existing fixed-reference numerical/mean chain and
explicit acquisition/execution premises. A mathematical coverage theorem can be
established while a realized physical report remains conditional. Completing
that vertical slice must reduce integration gaps, rather than add a separate
format or admit an empirical premise as mathematical truth. The batch's result
does not by itself complete general FEM, statistics, validation or W55.

## Build versus reuse

SciCert owns the common scientific type/denotation system, certificate codecs,
proof composition, authority/effect rules, registry/admission lifecycle, verifier
interfaces, evidence qualification and conformance suite. These cannot remain a
loose collection of mutually trusting producer libraries.

GeoLean implements the Lean formalization, source-bound theorem checking and
proof-runtime/library audits within those SciCert contracts. Its proofs are
composed with separately supported empirical and statistical evidence. Reuse
Lean/Mathlib through pinned, audited GeoLean environments. Qualify narrow useful
Physlib/SciLean modules individually or omit them when incompatible. Mixle owns
models, numerical/statistical/UQ producers and corresponding source/test assets;
Imbra owns general agent execution/evaluation. SciCert owns certified protocol
state and checks their versioned records. External producers remain replaceable
and untrusted until their witnesses and evidence pass the applicable contracts.
Dakota, UQTk, EasyVVUQ and PSUADE remain excluded dependencies.

| Retain/reuse | Consolidation or new work owned by SciCert |
| --- | --- |
| `core/scientific_types.py`, `General/ScientificTypes.lean`, `General/ScientificTypeSource.lean` and the new original-byte/request constructor checks | Resolved context adapters to actual denotations and roots; preserve historical wire meaning without maintaining a second scientific type theory |
| `Scientific/Dimensions`, `UnitScales`, `Measures`, `VariationalTransport`, `FEMContext`, `TypedFEM`, `UnitFEMMean` | One rational-dimension/unit/context contract; actual coordinate/measure/operator transport and physical calibration remain separate work |
| Existing solver, general P1/RT0 FEM, integral/continuous-law mean, risk and common proof-program components | Broader material/boundary/refinement/statistical/UQ families and their installed common-root integration |
| New finite joint calibration, linear joint-world witnesses and typed affine target theorem | Measurable joint-law integration, actual target membership/correspondence, justified marginal risks and real study/observation evidence |
| `core/profile_registry.py`, new `core/method_governance.py`, shared attestations/current trust | Fix mutable admission state; one dossier/profile identity and lifecycle, persistence, migration and actual method qualification |
| Existing canonical run/outcome ledger plus new recorder aliases | Authenticated recorder evidence and production assessment; external chronology/completeness assumptions remain explicit |
| Actual retained Mixle producers and individually reviewed Lean/Mathlib/Physlib/SciLean assets | Minimal replaceable adapters and verified witnesses; code-verification, solution-error, UQ and physical-validation evidence are separate obligations |

W51 must inspect actual retained upstream API/test sources and run qualification
experiments. An API map or producer `passed=true` record is not completed reuse.
W50/W53 must ship/reproduce the assets and prove the public artifact actually
contains the admitted profiles, rather than only rebuilding the old package.

## Research and outside inputs cannot disappear from the plan

All B01–B12 research gates and N01–N12 discovered obligations map to explicit
follow-through owners in the completion contract. Passing a bounded experiment
does not establish its broader method. A failed feasibility result is retained
and keeps a required capability blocked. Any baseline reduction requires a
versioned, explicitly authorized scope change.

The 0.2 acceptance revision permits technical soundness review through
candidate-bound primary literature, authoritative books, published/formal proofs
and executable mathematical, numerical, statistical and domain checks. Source
content digests and exact proof-artifact digests are mandatory; a bibliography or
self-generated approval is insufficient. Signed independent review remains an
optional alternative. Domain owners, Mixle/Imbra maintainers and native runtime
hosts still supply the applicable external inputs. Missing real data, unadopted
thresholds or unavailable native isolation cannot be replaced with synthetic
success or an assumed sampling law.

Earth acceptance means coverage decisions for all 100 tasks, 161 components and
63 subtests, plus two reviewed real cross-project cases GC031/GC042. The stretch
cases GC006/GC025/GC076 require named profile/blocker owners and follow-up work.
This is verification-system acceptance, not a promise to solve 100 scientific
problems. Existing GC031/GC042/GC043 archive pilots and the GC042 synthetic
rehearsal remain valuable scoped evidence; they do not close the real pilot gate.

## Completion is a separate evidence-backed decision

W34 remains the **core** package gate, W36 the literature-and-proof core review,
and W37 the ecosystem contract/integration work. None is the full-project
completion gate. W53 builds the complete scientific product, W54 validates that
integrated candidate, and W55 verifies all final evidence and the
host-authenticated project release decision.

Final acceptance must check exact source/build/registry/profile identities,
mandatory capabilities and methods, native runtime and installed-distribution
qualification, candidate-bound technical validations/finding resolutions, real
data/protocol/domain decisions and current trust/withdrawal state. Missing,
stale, blocked or self-approved evidence leaves completion unestablished.
Production authorization is a separate later decision and is never implied by
technical validation or project completion.

`IMPLEMENTED_LOCAL` remains development metadata. The plan checker deliberately
reports `project_completion_established=false` when structural checks pass.
The evidence-verifying runner exists. The [remaining W55 work](#from-these-deliveries-to-final-acceptance)
covers semantic validators, candidate qualification, independent evidence and
the authenticated decision.

## Check the plan

```sh
make plan
.venv/bin/python -m pytest tests/test_work_plan.py -q
make render
make specification
make inventory
```

`make plan` validates capability/method coverage, all work/research/discovered
links, ownership, deliverables, the dependency graph and final-gate reachability.
It runs adversarial plan mutations, including removed FEM/statistical
scope, missing nonvacuity/federation owners, cycles, fictitious commands,
self-qualification, a synthetic replacement for real pilots and an early core
release presented as full completion. The scoped result is retained in
[`specification/work-plan-review.json`](../specification/work-plan-review.json).
These are tests of the work plan, not scientific soundness or completed methods.
