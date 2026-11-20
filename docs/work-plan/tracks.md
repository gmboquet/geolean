# Integration tracks and release gates

The [SciCert completion contract](../../provenance/scicert-plan/contracts/project-completion.json)
defines the gates and exact check sets. Use the [acceptance index](acceptance-index.md)
for the ledger entries. PP10 coordinates delivery on a single installed
candidate, with each GeoLean proof slice matched to the versioned consumer.

## Controlled end-to-end demonstration

Reproduce the frozen controlled diffusion-to-history study and the separate
real validation negative control. The retained four-node bounded-IID replay
and joint confirmation are useful reference evidence for distinct scopes.
The new candidate must supply all eight native branches and the composition
edges from actual candidate inputs.

The native run order starts with solver/FEM, coupled dynamics, then
chronology. Fossil likelihood uses chronology. Forward UQ uses dynamics and
chronology. Inverse UQ uses dynamics and fossil likelihood. Identification
uses the two UQ results. Joint statistical coverage uses their bounds, the
identification result and the campaign record. Branch scope and reference
work can start independently. `E2E-COMPOSE` and `E2E-HOST-CONTROL` consume
the branch replay and changed-input evidence on one installed candidate.

| Native branch | Owner and formal implementation | Independent reference and failure to exercise |
| --- | --- | --- |
| `solver_fem` | PP03 and W42-E2E01. Reconstruct the two-cell SPD diffusion solve, source/assembly, QoI and error enclosure. Bind the QoI to the history forcing. | Independent two-cell solve and integral. Swap the operator, forcing input, mesh or error certificate. |
| `coupled_dynamics` | PP04 and W43-E2E01. Check the actual unequal-step reservoir histories, initial state, exchange and cumulative error. | Independently integrated history and balances. Change exchange, timestep, model or omitted amplification. |
| `chronology` | PP07 and W46-E2E01 with PP01. Reconstruct dated controls, age-depth relations, uncertain epoch and joint dependence from raw records. | Independent chronological support/calibration calculation. Change epoch, shared-date dependence or raw date. |
| `fossil_likelihood` | PP07 and W46-E2E01 with PP05. Reconstruct the raw count, censoring/classification, observation support and likelihood under the registered model. | Independent tally and probability calculation. Alter censoring, taxon, count, classification or sampling support. |
| `forward_uq` | PP06 and W45-E2E01. Derive the forcing-integral/forward enclosures from the verified physical path and actual law. | Independent integral and perturbed producer rerun. Change the support, fitted inputs or numerical error. |
| `inverse_uq` | PP06 and W45-E2E01. Compute the normalized continuous/conditional law and bounds from the registered likelihood and both competing histories. | Independently evaluable likelihoods and normalizer. Substitute a prior, fit/calibration source or competing branch. |
| `identification` | PP07 and W47-E2E01. Bind predictive or set-valued conclusions to the same verified histories, law and premises. | Independent counterworld/reference. Assert point identification with unresolved alternatives. |
| `statistical_coverage` | PP05 and W44-E2E01. Bind actual sample and procedure, shared-history draws, the four target enclosures and the joint failure budget. | Independent frozen-reference calculations and retained tape. Change chronology, sample count, stopping or risk. |

1. Use W52-E2E01, W38-E2E01, W40-E2E01, W51-E2E01 and W49-E2E01 to fix original
   source/model/units, registration and risk, actual producer, and distinct
   fit, calibration and confirmation partitions before confirmation. Reuse
   retained tape only as a reference for replay.
2. For each branch retain the source revision and request digest, upstream
   receipt digests, theorem root/profile, approved environment, command,
   observed result, unsupported scope and the consumer test. Require the
   installed W48-E2E01 composition to prove the claimed edges from actual
   upstream results. Change a producer input, then independently try a
   substitution of the stale branch and the defined host-bypass controls.
3. Run the real data validation negative under W52-E2E02. Publish measured
   clean replay under W50-E2E01, installed delivery under W53-E2E01, and
   independent review under W54-E2E01. The exact [E2E contract](../../provenance/scicert-plan/contracts/e2e-demonstration.json)
   lists all 16 checks, including the application and report requirements.

## Real usage and pilot capability

For USE, deliver the registered OneStrata chronology or adopted narrow
measurement claim and a second distinct dated fossil/proxy section with a
reduced climate/history endpoint. PP07 and PP08 establish the consumer input
scope and independence. PP02 binds the original declarations and proofs.
PP10 demonstrates the installed workflow, actual downstream import and
independent replay. Follow all eight USE checks through W54-USE01.
The [pilot implementation plan](pilots.md) gives the additional nine-branch
formal workload, 36 regime cells and seven cross-pilot links.

## Scientific implementation track

Implement the shared context and observation foundations, then close each
scientific slice under the declared physics, resolution, observation,
dependence and uncertainty scope. PP10 must preserve the contracted cases
and end-to-end evidence.

| Required case | GeoLean work to deliver |
| --- | --- |
| GC008 | Verified climate response/feedback under admitted coupling and closure, with separate finite-horizon and long-window targets and dependence. Exercise a changed forcing or regime. |
| GC033 | Source-bound chronology observations and continuous posterior/robust reconstruction with transported uncertainty. Check alternative admissible past histories. |
| GC035 | Event/transition bounds and historical identification under dating uncertainty. Separate mechanism ambiguity from an identified result. |
| GC051 | Conservative spatial/scale transfer and coupled tectonic/climate/erosion evolution. Propagate uncertainty and retain identification hypotheses. |
| GC064 | Fossil/proxy observation and generative preservation model, dependence, verified inference and identified alternatives. |
| Integrated investigation | Compose physical histories, scale/mesh transforms, chronology, proxy/fossil likelihoods, statistical procedure, uncertainty, and historical conclusions under one source-bound root. |

The project contract's `scientific_implementation_track` lists each case's
required checks and six stages. Use W48/W50/W51/W53-SCI01 for the installed
root, representative capacity and replaceable producers. Use W52-SCI02 and
W54-SCI01/02 for real evidence, independent review and the separate scoped
RSI handoff. Feed those results into W55-SCI01.

## Scientific language and cross-science support

- Under PP01/PP02, implement the typed core, syntax and AST/formatter,
  operational/denotational semantics, and verified lowering into executable
  plans. Under PP08/PP09, supply admitted extensions and effect identities,
  immutable plans, and trace-preserving execution, cancellation and resume.
  Under PP04–PP07 and PP10, supply the required physical, law/statistics,
  observation/data and typed producer bindings. Review exact language
  semantics and authority using W54-LANG01 and W55-LANG01.
- Work through all six existing syntax/semantics/compiler BUILD and
  REFERENCE tasks and the 16 named LANG checks. Use the
  [language specification](../../provenance/scicert-plan/docs/scientific-language.md),
  [grammar](../../provenance/scicert-plan/specification/scientific-language.ebnf),
  [conformance matrix](../../provenance/scicert-plan/specification/scientific-language-conformance.json)
  and [dogfood cases](../../provenance/scicert-plan/examples/language_dogfood/acceptance.json).
  Tie each implemented construct to its positive, adverse and independent
  reference cases and replay through installed interfaces.
- Preserve the nine source-authored pilots and required links, all 100
  Earth tasks, 161 components, 63 subtests and eight evaluation families
  from the [Earth language coverage matrix](../../provenance/scicert-plan/specification/scientific-language-earth-coverage.json).
  Use the same typed and formal core for the real astronomy, biology and
  chemistry demonstrations and the pure-mathematics authority control in
  the [cross-science contract](../../provenance/scicert-plan/specification/scientific-language-cross-science.json).
- Bind original/adopted meanings, required verification aspects, mechanisms,
  and composition across all required submission routes. Run the required
  cross-route, application and frontier controls in the
  [solution coverage specification](../../provenance/scicert-plan/specification/scientific-solution-coverage.json).
  GeoLean proves the propositions the adopted routes produce and preserves
  the remaining premises and interpretation scope. SciCert evaluates actual
  scientific evidence for the applicable nonformal aspects.

## RSI and formal reward evidence

For the SCI/RSI consumers keep the frozen generation, evaluator and method
versions, task/claim, actual witness, law, assumptions, audit and proof scope
bound to the same source. Support verified negative, conditional,
identified-set and warranted abstention results with their precise meaning.
Exercise reward substitution, stale data or request, selection/exposure
conflicts, and divergence between the proposed reward and actual verified
root. Supply measured replay at representative capacity and independently
reproducible typed export.

The project contract defines RSI-TRAIN, RSI-PROMOTE and RSI-RELEASE and their
18 checks. The independent evaluator and domain and model teams supply
trusted exposure, actual training/update lineage, utility comparisons and
promotion decisions. The formal proof artifacts are inputs to those
decisions.

## Independent review and completion

| Gate | Evidence GeoLean supplies |
| --- | --- |
| G01 | Exact source-to-claim denotations, compatible interfaces and checked method obligations under W38–W40. |
| G02 | The audited numerical, statistical, UQ and composed proof roots selected from W41–W45. |
| G03 | Model-conditional validation/transport theorems, nonvacuity, identifying assumptions and unresolved empirical premises from W46/W47. |
| G04 | Exact-candidate proof graph, approved/runtime/source and witness identities, measured replay and installed release under W48–W51 and W53. |
| G05 | W52 case, regime, requirement and source coverage records linked to the actual checked proofs and appropriate independent evidence. |
| G06 | W36/W54's independent literature, statement, source/axiom, correctness, mutation and native replay review, with declared scope. |
| G07 | W55's consumption of checked artifacts and prerequisites on one current installed candidate, with actual rejection and open/partial outcomes. |

PP10 applies W55-PIL02 and its existing AR01–AR05 repair plan and
AR-T01–AR-T10 controls to typed evidence
roots with host-selected validators. Consume W55's own nonrecursive
prerequisites and every required candidate-bound root. Verify the installed
command fails closed when a formal or other mandatory obligation is absent,
stale, or unsupported. Keep W55-A02 engineering checks, independent field
uses, formal obligation closure and production authority tied to the
applicable scope. The canonical gates retain the December 8 release and
December 12 demonstration candidate requirements recorded by W53-A04.
