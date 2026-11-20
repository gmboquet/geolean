# GeoLean implementation by SciCert work package

Use the [acceptance index](acceptance-index.md) to open the exact requirements,
prerequisites, and scenarios for the work item you are implementing. The
[execution plan](execution.md) defines the evidence to publish. The work below
covers GeoLean's portion of the existing assignments. The package references
preserve each owner's full SciCert assignment.

## PP01 · Scientific types and denotations

**W01, W04, W38 · I01.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/01.md)

1. Lock the protocol/schema revision and source inventory for the selected
   candidate. Map every admitted declaration and consumer to its typing rule,
   source-indexed denotation, checked adapter and named soundness theorem.
   Implement the missing cases using [Scientific](../../lean/GeoLean/Scientific)
   and [ScientificTypes](../../lean/GeoLean/General/ScientificTypes.lean).
   Keep rejection behavior aligned with the installed SciCert type checker
   with differential golden cases for ill-typed and cross-platform inputs.
2. Define model targets independently of numerical witnesses and tolerances.
   Represent nonunique values as sets and require a witness to nonempty worlds
   before drawing a physical conclusion. Cover expressions, records, arrays,
   tensors, fields, operators, laws, experiments, procedures and effects in
   the typed source/IR contract. Spell out canonical unit, quantity and frame
   identities. Provide separate theorems for fixed-reference unit conversion
   and actual coordinate, measure and operator transport.
3. Formalize physical versus nondimensional time, calendar/BP/CE and deposition
   events, uncertain dates, frame, support and scale maps, and quantity/chemical
   bases used across pilot interfaces. Connect these to the actual mesh, field,
   chronology and observation declarations in the controlled study and the
   pilot model/data/coupling contracts.

Deliver the constructor-to-root coverage matrix, audited denotations and one
installed round trip for each added constructor family. Rebuild the claim from
its original declaration and reject wrong units, frame, epoch, support, model or
law. Check that changing a solver output or tolerance leaves the target fixed.
Keep the unresolved constructor cases visible in the W38 handoff.

## PP02 · Scientific language, source correspondence and proof composition

**W02, W03, W06, W07, W14, W21, W35, W39, W48 · I02.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/02.md)

1. Reuse [Wire](../../lean/GeoLean/Wire), [Proof](../../lean/GeoLean/Proof)
   and [SourceCorrespondence](../../lean/GeoLean/General/SourceCorrespondence.lean).
   Connect strict, bounded canonical decoders to exact rational parsing, the
   role-typed object graph and derivation roots. Prove decoder soundness and the
   bounded completeness claimed by the admitted grammar. Exercise malformed
   bytes, duplicate/unknown fields, unresolved and wrong-role references,
   out-of-budget input, noncanonical rational text and altered graph roots on
   both file and in-memory ingress. Retain byte and digest golden vectors.
2. Carry original bytes, requested claim, declaration identities and unresolved
   assumptions through substitution, migration and proof composition. Audit
   every old-to-new interpretation step. The resulting proof DAG consumes
   witnessed numerical/statistical denotations and exact target identities.
   Test migrated historical certificates and the sparse numerical/statistical
   fixture from W21 against the installed compatibility boundary.
3. Under the existing syntax, semantics and compiler BUILD/REFERENCE tasks,
   implement the versioned grammar/AST/formatter, source spans, name/module
   resolution and import locks. Compare with the independent grammar/AST
   oracle and fuzz corpus. Extend [Language](../../lean/GeoLean/Language) with
   typing, denotational and operational semantics, explicit traces and effects,
   and typed IR and plan lowering. Prove each admitted pass or check a
   translation witness with a proved validator. Test unsupported constructs,
   reordered or shifted traces, changed source maps, illegal effects, altered
   imports and resource failures. Cover independent import/interpretation
   evidence for externally supplied material.
4. Use the three bounded-iteration reference cases for the first installed API
   and CLI replay, then select the next source construct used by a required
   pilot. Quantify over the admitted executions and preserve remaining
   premises in each receipt. The installed path must bind exact source,
   request, compiler, profile, imported proofs and outcome. Re-run the same
   public commands against unauthorized environments, disconnected DAGs and
   reported proofs without a kernel check.
5. Connect I03–I10 when each formal result is ready. Supply the exact native
   graph to the E2E, OneStrata USE and pilot fresh-input paths. Supply scoped
   success, partial, negative and resource records to W48's language and
   reward consumers. Ensure a formally valid claim under missing empirical
   premises remains conditional in both machine and human output.

Deliver the decoder/reference evidence, an audited source-to-theorem
round trip, per-pass proof/validator coverage, and independently replayable
installed graphs for the W48 cases. Do not change SciCert's existing public
entry points or historical receipt format as part of this integration.

## PP03 · Arithmetic, solver and spatial certificates

**W08, W09, W10, W12, W23, W25, W41, W42 · I03.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/03.md)

1. Rebuild the original sparse/dense operator, RHS, candidate and QoI from
   exact encodings. Verify dimensions, index/CSR invariants and conversions.
   Implement independently checked outward-rounded interval or exact
   witnesses, including exponential witnesses where used. Reuse
   [MatrixBounds](../../lean/GeoLean/MatrixBounds.lean) and
   [SolverCertificates](../../lean/GeoLean/General/SolverCertificates.lean).
   Prove the stability/conditioning bound needed to turn a residual into an
   error. Require an explicit zero proof or unresolved result for each omitted
   error component. Account for non-SPD, nonlinear, stiff and switching
   systems through admitted profiles with appropriate hypotheses.
2. In [FEM](../../lean/GeoLean/FEM) and [Geometry](../../lean/GeoLean/Geometry),
   connect actual mesh, material, boundary conditions, test functions, loads,
   measures and QoI to a weak problem and error estimate. Cover a nonmanufactured
   admitted problem using computable witnesses. Carry assembly, quadrature,
   discretization, transfer, refinement and algebraic solve errors through
   the common claim. Add conservation and admissible geometry mappings for
   moving meshes and actual component-grid transfer.
3. Select and qualify the spatial profiles the adopted regimes require.
   Add applicable finite-volume/DG or justified alternatives for free-surface
   and transport, multiphase/reactive and thermo-mechanical problems from the
   pilot contract. Run manufactured and independent convergence tests
   alongside actual source-bound certificate checks. Build the two-cell
   diffusion/QoI handoff from actual inputs for W42-E2E01 and preserve the
   forcing and residual error when handing it to PP04.

Deliver an operator-to-QoI certificate and reusable spatial/transfer
witnesses, with positive source-bound, higher-resolution reference and
wrong operator/mesh/load/condition/QoI controls. Measure representative
sparse/witness sizes in tandem with PP09.

## PP04 · Validated evolution and coupling

**W26, W29, W43 · I04.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/04.md)

1. In [Dynamics](../../lean/GeoLean/Dynamics),
   [Coupling](../../lean/GeoLean/Coupling) and
   [Nonlinear](../../lean/GeoLean/Nonlinear), connect actual solver stages to
   the continuous model, initial/boundary data and forcing in the trusted
   context. Implement a posteriori residual/defect and validated stability
   bounds over the admitted intervals. Retain unresolved well-posedness,
   instability or excessive long-horizon amplification when applicable.
2. Prove matched exchanges and conservation across unequal component time
   grids, spatial/temporal transfer, accumulated interface error, lagged or
   iterated coupling and restart/event handling. Bind the coupled transfer
   to both endpoints, orientation and error budgets. Implement separate
   finite-trajectory, long-window response/flux and event claims. For adopted
   coarse graining, approximations and closures, prove the stated error or
   refinement at the actual scale, horizon and parameter range.
3. Close the controlled two-reservoir history using PP03's actual forcing,
   independent balance/time-refinement references and source-bound
   trajectories. Help PP01/PP02 type physical model declarations and bind
   named equation/effect semantics. Extend the bidirectional coupling
   contracts to the applicable W43-PIL01 regimes and all seven link
   interfaces, in coordination with the [pilot plan](pilots.md).

Deliver audited one-step, accumulated-history and exchanging-component
certificates at the appropriate bounds. Reject an omitted stage, wrong
timestep, incompatible restart, incorrect exchange sign and missing
interface amplification. Compare to independent conservation and refinement
results on actual producer output.

## PP05 · Statistical procedures and coverage

**W11, W13, W24, W30, W44 · I05.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/05.md)

1. In [Statistics](../../lean/GeoLean/Statistics), [EventBounds](../../lean/GeoLean/EventBounds.lean)
   and [RecordedRun](../../lean/GeoLean/RecordedRun.lean), formalize each
   admitted law, exact procedure and execution trace. Develop or qualify the
   bounded real-valued, dependent/sequential, conformal and rare-event
   profiles, including admissible importance weights/support. Audit the
   procedure-level coverage theorem and the trace-bound report computation.
2. Carry joint-law identity, dependence, stopping/selection, failure
   accounting, numerical error and sampling assumptions through one risk
   composition. Retain shared clocks, calibration curves, sites, samples,
   proxies, model ancestry and exposure. Bind actual sample and attempt
   counts to recorded outputs and derive coverage for the declared inference
   procedure. Keep posterior credibility, sampling coverage, and a realized
   interval report distinct in their formal types and receipts.
3. For W44-E2E01, freeze the registered partitions/law, procedure and risk
   before confirmation. Connect actual fits, forward mean, inverse/predictive
   targets and shared four-target coverage. For W44-PIL01 and W44-LANG01,
   supply the law and risk interfaces for the selected pilot and language
   programs. Supply the declared adaptive protocol obligations to W44-RSI01.

Deliver a calibrated reference using independent finite-law enumeration or
an analytical oracle, actual execution replay and negative changes to law,
dependence, stop, sample count, weights, reuse or risk. Prove composition from
its actual shared event space and check useful widths as specified by the
consumer.

## PP06 · Forward, inverse and robust uncertainty

**W31, W45 · I06.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/06.md)

1. In [UQ](../../lean/GeoLean/UQ) and [Transport](../../lean/GeoLean/Transport),
   connect the exact source law, support, likelihood, shared calibration,
   prior and model to continuous integral/normalizer and posterior
   enclosures. Verify forward mean and predictive errors with solver,
   discretization, model approximation and law error recorded once.
2. Build source-bound inverse and robust bounds across registered alternatives.
   Validate normalization, tail/support, numerical integration/refinement,
   and the asserted global bound or attainability witness. Retain nonunique
   histories and partial identification when the data allow them.
3. Use the controlled forcing integrals, age/state and history laws and both
   alternatives in W45-E2E01. Extend W45-SCI01/02 and W45-PIL01 to the adopted
   chronology, proxy/fossil observation, forward model and structural
   ensemble scope. Pass precise theorem roots and residual assumptions to
   PP02 and PP07.

Deliver independently evaluable integrals or bounds with useful contracted
width, replay from the original inputs, and tests changing a prior,
likelihood, calibration correlation, support, alternative or approximation.
Keep any open global/continuous obligation explicit after a finite fixture.

## PP07 · Observation semantics and authority

**W18, W32, W46, W47 · I07.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/07.md)

1. In [Validation](../../lean/GeoLean/Validation),
   [Historical](../../lean/GeoLean/Historical) and
   [AuthorityEffects](../../lean/GeoLean/General/AuthorityEffects.lean),
   formalize typed observations, sensor/site/time support, units, calibration,
   measurement uncertainty, structural discrepancy and selection/held-out
   partition identities. Verify PSD or justified stronger covariance
   witnesses and composable shared-bias/dependence claims.
2. Reconstruct dated-control/age-depth and fossil/proxy observation and
   censoring/classification contracts from original records and model
   declarations. Verify likelihood and discrepancy reasoning conditional on
   calibration, sampling and domain premises. Give unresolved or conflicting
   worlds scoped outcomes. Treat the real external validation control and the
   synthetic controlled observation model under their own declared claims.
3. Prove authority-preserving cuts and transport with source/destination
   membership, frame, units, law, support, error and risk. Produce explicit
   counterworlds or identified sets for observational equivalence. For a
   stronger point/causal conclusion require the stated identifying assumptions.
   Carry these results through the SCI historical graph, PIL scopes, the
   language-level observation interface and RSI reward boundaries.

Deliver calibrated and conflicting/missing-reference cases, exact
chronology and observation source replays, and negative changes to covariance,
support, epoch, observation operator, shared bias, premises or transport.
Report both the proven statement and its unestablished empirical conditions.

## PP08 · Admission and protocol invariants

**W15–W17, W19–W20, W37, W40, W49 · I08.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/08.md)

1. Bind each method obligation to the reviewed profile version, exact
   proposition class, allowed axioms, dependencies and permitted effects.
   Supply formal evidence for the applicable language modules, method
   extensions and pilot capability charters. Exercise independently
   implemented witnesses and rejection on changed, unknown, withdrawn or
   self-approved identities. Authority and revocation come from the
   consumer's current host configuration.
2. For applicable campaign/evidence protocol requirements, formalize allowed
   transitions and invariants for partitioning, commitment and exposure.
   Bind declared completeness, sample, attempts, duplicates and failures
   to the same law and procedure used in the theorem. Record the scope
   of what the supplied evidence actually establishes. Verify old replays
   are invalidated when models, calibration, policy or proof prerequisites
   change.
3. Supply the protocol facts consumed by RSI, E2E, USE and PIL ledgers and
   by executable language traces. Test alias/duplicate family, result
   reuse, conflicting heads, omitted failure or missing lineage. Verify
   the effect of authorized resume and re-execution on recorded law and
   scope. Expose remaining provenance to SciCert.

Deliver checked method obligations, scoped protocol evidence and change
impact tests for the selected candidate. SciCert owns the authenticated
registry, recorder custody, actual hidden-study/exposure evidence and
promotion decisions.

## PP09 · Compiler, runtime and proof inventory

**W05, W33, W50 · I09.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/09.md)

1. Run the [clean build and replay procedure](execution.md#clean-build-and-approved-replay).
   Automate toolchain and transitive lock capture, source and compiled object
   inventory and approved environment export/restore. Record platform
   and binary/source trust. Pin the approved digest independently of
   certificates and test exact source, compiler, object and inventory failures.
2. Reuse [owned_kernel](../../geolean/core/owned_kernel.py) and
   [owned_library](../../geolean/core/owned_library.py). Audit import closure
   and named method and input axioms. Build/review cache identities,
   invalidation, subset selection, interruption, race-safe publication
   and fresh per-input replay. Verify the installed host's isolation and
   resource failure handling with its existing hard-isolation controls.
3. Run cold/warm, parallel and second-host replays on representative
   W50-SCI/RSI/E2E/PIL workloads. Measure p50/p95 and peak memory by stage,
   coverage of useful bounds, and timeout/resource/failure counts. Bind
   results to candidate, command, host, budgets and actual process. Verify
   W50-LANG01's supported schedule/resume trace correspondence and
   isolation of authorized effects from proof processes.

Deliver versioned inventories, per-attempt records, a clean offline replay,
platform comparisons and independent same-candidate evidence. Diagnose
unsupported host isolation, absent cache data and historical measurements
as distinct outcomes.

## PP10 · Integration, distribution and review

**W22, W27, W28, W34, W36, W51–W55 · I10.** [SciCert assignment](../../provenance/scicert-plan/docs/work-packages/10.md)

1. Connect actual replaceable producer outputs and raw source bytes to
   verified witnesses. Retain independent code/solution references and
   use [upstream source and license notices](../../LICENSES) in module-level
   dependency review. Document alternative source-build and pin options
   for imported library modules.
2. Maintain installed exact-candidate evidence and its adverse controls.
   Cover the controlled E2E native closure, both distinct real USE runs,
   the required SCI endpoints and native/study graph, all pilot regimes
   and links, and the full language and Earth/cross-science obligations.
   Use the [track gates](tracks.md) and the [pilot matrix](pilots.md).
3. Build a reproducible SciCert artifact with the selected GeoLean
   library/runtime. Verify source and artifact identities, public API/CLI
   compatibility and imports from a clean installation. Require independent
   review of theorem statements, axiom closure, exact source/run evidence
   and declared limits. Publish closeout only from the same-candidate
   semantic gates, with every missing or skipped formal obligation visible.

Deliver the exact installed release, consumer tests, independent reproduction
and source-bound W54/W55 inputs. Ship scoped improvements through existing
dispatch while keeping full project and authorization decisions with SciCert.
