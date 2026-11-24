# Proof environment and replay

Lake provides the development build. If you already have compiled GeoLean and dependency objects on `LEAN_PATH`, `python3 tools/check_lean.py --lean "$LEAN"` runs the fixture and axiom checks with that compiler. The replay API in `geolean.core` also supports an independently pinned dependency environment for checking verifier-owned proof templates. It inventories the selected compiler and import closure, binds replays to their sources and outputs, and checks the named axiom reports. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Export and restore

Use a Lean project with the dependency tree populated in `.lake/packages`. Export the compiler and dependency environment with the following command. Set `LEAN` to the path of the actual Lean executable in its toolchain and `BUNDLE` to a new directory outside that project and toolchain.

```sh
python3 tools/proof_environment.py export --lean "$LEAN" --project . --destination "$BUNDLE"
```

Record the manifest SHA-256 in independent host configuration. Pass that approved digest as `APPROVED_SHA256` when verifying the bundle.

```sh
python3 tools/proof_environment.py verify --bundle "$BUNDLE" --expected "$APPROVED_SHA256"
```

The verifier also reads the original SciCert proof-environment version 0.2
inventory. Use the host-approved digest of its original manifest bytes.
GeoLean exports use the GeoLean format identifier.

The Python class `geolean.core.lean_bridge.LeanInstallation` uses the approved bundle's `data` directory, manifest and digest. Point it at the compiler in `data/toolchain/bin/lean` and dependency directory in `data/project/.lake/packages`. The function `geolean.core.owned_kernel.check_owned_source` checks a trusted template against that installation and returns source, compiler, object, and axiom identities. Trusted callers supply the Lean template and expected declaration names. Keep producer input as structured data when generating a proof.

Pass the owned root modules for the recipe. GeoLean resolves their owned
imports and binds the complete ordered cohort. Each input replay must name
at least one declaration to audit. Exported owned libraries become visible
after their proof-environment session has verified its closing inventory.

Run the three retained bounded-iteration fixtures through the owned replay
path with a host-approved bundle.

```sh
python3 tools/replay_bounded_iteration.py --bundle "$BUNDLE" \
  --expected "$APPROVED_SHA256" --destination /path/to/new/replay
```

The resulting directory contains each exact source, its retained reference,
the GeoLean proof input and compiled object, and a report. The report records
the fresh kernel checks and the rejection of changed source and an incorrect
execution result. This procedure covers the fixed original-source fixtures.

Replay the retained typed mathematical method corpus using the pinned Lake
project.

```sh
python3 tools/replay_scientific_methods.py --output /path/to/new/method-report.json
```

The command compares the executable Lean dispatcher with the pinned original
packets and reference expectations, including adverse objects and hash
requests. The standard Lean check audits the named soundness theorems.
Use `--lean "$LEAN"` with an existing compiled library on `LEAN_PATH` to
replay directly against restored imports.
Per-packet proof exports and installed release qualification use separate checks.

`GeoLean.Scientific.Methods.certifyRequestedMethodRoot` checks a selected
method root against the original statement request. It compares the complete
canonical statement, including its context. Its soundness theorem relates the
original packet, selected reference, and parsed request to the proved
proposition under the recorded assumptions. The host confirms selected object
digests using the reported canonical preimages.

## Original assumption receipts

`GeoLean.Scientific.Methods.certifyAssumptionReceipt` checks the public
`root`, `conclusion`, and `assumptions` fields against a proof reconstructed
from the original bundle. Supply the canonical JSON projection of those
three fields, the exact root selector and inventory paths, and the approved
environment. The verifier confirms the selected object hashes and the
dependency lock. The receipt theorem proves the selected conclusion under
the exact listed assumptions. A circular replacement retains its original
hypothesis. An alternate proof of the same statement carries its own
hypothesis identity, and an independent proof can discharge the cut.

```sh
"$LAKE" build +GeoLean.Wire.Scientific.Methods.AssumptionReceipt
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/AssumptionReceipt.lean
python3 -m pytest -q tests/test_lean_audit.py
```

The fixture reconstructs the seven W07 inputs from the pinned SciCert
recipe and checks them with Lean's executable evaluator. The following
command also retains a compositional kernel proof of the whole bundle's
original bytes, resource bounds, decoded graph, circular-cut root selection,
and the cut's method derivation. The cut proof independently checks its
witness, approved environment, declared premises, and conclusion before
reusing the conditional premise for both inputs. The command checks all
seven original receipts and six altered receipts through the proof builder
in dependency order.

```sh
python3 tools/replay_assumption_receipt_sources.py --lake "$LAKE" \
  --destination /path/to/new/w07-source-replay
```

The generated source and objects bind the archived circular-cut receipt to
its selected root, decoded conclusion, and exact singleton assumption
list in the Lean kernel. The 13 receipt outcomes also replay through the
executable verifier. The same run confirms all seven original graph
selections with independently measured object hashes and refuses a wrong
hash. `confirmedReceiptSource` connects that confirmation to the checked
receipt for the same selected root.
[W07 formal handoff](../release/formal-handoffs/GL-W07-A01/assumption-receipt-handoff.json)

`tools/bootstrap_dependencies.py` can populate a new dependency project from the checksum-pinned source archives in [the dependency lock](../provenance/lean-archive-sources.json). Its `--help` lists offline archive seeds and optional precompiled caches.

A replay establishes the formal proposition checked by Lean with the stated hypotheses and imported foundations. An empirical application still requires evidence for its premises.

## Controlled-study observations

The retained observation replay reads the archived protocol, temporal
context and original chronology and fossil CSVs. Add `--fitted` to check
that the eight fit and calibration entries in the retained publication
enclose the original count products. Lean checks that every fitted key is
present exactly once and that no confirmation term contributes to a fitted
key. Use a host-pinned bundle that contains the compiled imports for
`GeoLean.Statistics.E2EFossilPosterior`.

```sh
python3 tools/replay_e2e_observations.py --fitted --bundle "$BUNDLE" \
  --expected "$APPROVED_SHA256" --destination /path/to/new/fitted-replay
```

Replay the archived affine age-mode fixture in the pinned development
Lake project. It measures the original affine observations against the
frozen protocol, reconstructs the two age intervals and four history-mode
pairs, and checks the retrospective nominal normalizer against the
count-product enclosure. It also proves that the full count table cannot
be used as the fitted roster. The same run checks the original dimensionless
affine target, the four points on the model clock, and both readout channels
at each point. It rejects a different output dimension, a BP calendar label
in place of the model clock, and a changed readout under the same identities.

```sh
python3 tools/replay_e2e_affine_modes.py --destination /path/to/new/affine-replay
```

Add `--producer-context --seconds 480` to replay the pinned archive
through the same scientific context. The producer proof checks that the
same original maps evaluate at the four reported candidate states and
give both observations in each context row. The archive’s usefulness
decision stays open, and the proof rejects a substituted map offset or
a changed producer observation.

## Retained forced trajectory

Replay the exact archived 32-stage history in the pinned development Lake
project. Lean checks the original byte document, the staged recurrence and
all four published readout rows. The theorem retains the conditional
trajectory enclosure and refuses the `1/10` usefulness claim. The replay
places its largest radius in `(1/10, 6]` under the archived forcing law.

```sh
python3 tools/replay_e2e_retained_history.py --destination /path/to/new/history-replay
```

The driver applies a 180-second timeout and a 24,576 MiB Lean allocation
limit per compilation. Both limits are configurable for the development
replay. The [archived input record](../tests/fixtures/e2e_trajectory/README.md)
identifies the source and scope of the declared forcing law.

## Registered FEM and trajectory publication

Use the registered replay for an exact numerical report, separate FEM
request, forcing registration, affine source, forced history and published
trajectory. The host recomputes the custody digests. Lean checks the
continuum FEM quantity, every published stage and readout, and the declared
usefulness outcome. The upper and lower arguments are the exact requested
continuum bounds. A matching `OPEN` publication retains its conditional
enclosure and returns `useful: false`.

```sh
python3 tools/replay_registered_fem.py --bundle "$BUNDLE" \
  --expected "$APPROVED_SHA256" --numerical "$NUMERICAL" --request "$REQUEST" \
  --registration "$REGISTRATION" --affine-source "$AFFINE" --history "$HISTORY" \
  --publication "$PUBLICATION" --coordinate-radius "$COORDINATE_RADIUS" \
  --discrete-output "$DISCRETE_OUTPUT" --lower "$LOWER" --upper "$UPPER" \
  --destination /path/to/new/registered-replay
```

The [development inputs](../tests/fixtures/e2e_registered_fem/README.md)
use the frozen registration with a GeoLean-assembled numerical report and
trajectory publication. They use coordinate radius `1/6`, discrete output
`1/12`, lower bound `-47/24`, and upper bound `49/24`.

## Forward execution and confidence

`GeoLean.UQ.ForwardSource.replay` opens the exact `forward/v2` certificate,
separate request, input-law artifact and pushforward artifact. Supply the
digests measured from the original documents. Replay checks all six error
channels, the widened enclosure and both request ceilings.

`GeoLean.UQ.ForwardExecution.original_execution_coverage` applies that
certificate to an actual joint law. The application supplies a measurable
input map with the declared marginal law, a reference failure bound, an
execution failure bound and a trace with one increment per channel. Lean
adds the six radii once and bounds the union of the two failure events on
the joint law. The decoded certificate supplies the numerical and risk budgets.
The marginal and execution event bounds require application evidence.

The [continuous fixture](../tests/lean/accept/ForwardExecution.lean) uses the
uniform unit interval and two failure events on the same draw. All six
channel radii are nonzero. The reported output satisfies the requested
enclosure with probability exactly `7/10`. Multiplying the two marginal
success probabilities gives `18/25`, which exceeds the actual coverage.
The kernel also refuses a stale source identity, that product-based risk
ceiling and a report omitting one channel's expansion.

## Continuous posterior and global dual

`GeoLean.UQ.PosteriorSource.replay` and `GeoLean.UQ.RobustSource.replay`
read the original certificate, separate request, law artifact and likelihood
or dual artifact with verifier-measured digests. The posterior application
proof uses integrable likelihoods and weighted test functions, the four
declared integrals, and the approximate computation gap. It establishes
the two normalized probability laws and the requested expectation bound.
The global dual proof checks the residual over the entire compact domain,
proves the mathematical and requested upper bounds, and constructs a law
in the moment class that attains the feasible value.

```sh
"$LAKE" build +GeoLean.UQ.PosteriorSource +GeoLean.UQ.RobustSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ContinuousUQ.lean
```

The fixture integrates a nonconstant likelihood under a uniform prior
and obtains an atomless posterior with mean `32/63`. The robust example
has a fixed first moment, a feasible value of zero, an exact dual bound
of zero and a uniform-law objective of `-1/12`. The kernel refuses a zero
normalizer lower bound, a stale likelihood digest, and an endpoint-only
dual with a negative residual at the interior vertex.
Candidate applications supply their own likelihood and moment evidence.


`GeoLean.UQ.PartitionedDualSource.replay` checks a bounded request, an
ordered piecewise quadratic model, the fixed affine moment class, a
feasible support witness and the reported dual. The caller supplies
independently measured source identities and the approved candidate.
Adjacent pieces agree on every shared endpoint, including points where a
probability law can place mass. The theorem applies to every probability
law on the interval with the registered moment. The exact mathematical
upper bound and the requested numerical expansion are recorded separately.
A zero checked gap proves attainment of the optimal value.

```sh
"$LAKE" build +GeoLean.UQ.PartitionedDualSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/PartitionedDual.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/PartitionedDualControls.lean
```

Both fixtures use absolute deviation from `1/2` on `[0,1]` with mean
`1/2`. Half-weighted endpoints attain the optimum `1/2`. A second
certificate attains zero and retains a gap of `1/2`. Both report the
expanded boundary `11/20`. The controls include a dual whose residual is
zero at both endpoints and negative at the interior vertex.

## Guarded UQ requests

`geolean.core.uq_guarded_native.replay` takes the verifier-selected profile,
the four original byte arrays under `source`, `request`, `law` and `evidence`,
and the independently selected request SHA-256. Pass the selected
`LeanInstallation` and a new `.lean` proof output path. The kernel matches
the source and request to that profile and checks the original artifact
projections and error guards. The receipt includes the exact model family,
model premises, law and evidence assumptions, surrogate error basis, and
the theorem and compiled proof identities.

`forward/v2` establishes an enclosure for the declared affine pushforward.
Execution coverage uses the additional event evidence described in
[forward execution and confidence](#forward-execution-and-confidence).
`continuous-posterior/v2` establishes conditional expectation transport.
Apply the [posterior application theorem](#continuous-posterior-and-global-dual)
with the actual likelihoods and integrals for a concrete posterior result.
`robust-global-dual/v2` establishes the global upper bound on the stated
moment class, the feasible value and the requested padded upper bound.

Use the recorded complete development provenance to replay the controls.

```sh
python3 tools/replay_uq_guards.py --bundle "$BUNDLE" \
  --expected "$APPROVED_SHA256" --destination /path/to/new/uq-guard-replay
```

The runner records the original documents, generated source, compiled
object and named audits for each case. The rehashed controls exercise an
approximate posterior sample in place of likelihood evidence, a local
optimum, an unresolved surrogate channel, a mismatched model premise and
an enclosure overclaim. It also checks a request routed to the wrong
profile. Optimistic sampler diagnostics preserve the original conditional
scope. Kernel acceptance of a refusal proof records the adverse verdict
`refused`.

For the partitioned profile, add `--partitioned` and select a fresh output
directory. The command retains the independently measured fixture candidate,
the five originals, and the input proof objects. The two accepted proofs
expose the fixed moment and numerical padding. Each adverse proof names its
typed refusal. Use `replay_partitioned` and `prove_partitioned_refusal` on
independently selected application bytes.

## Coupled chronology mode and order approximation

`GeoLean.UQ.CoupledModeApproximationSource.replay` takes the original
fitted chronology, physical model, independently selected approximation
request, estimates and report. Provide the host-measured source identities,
the approved estimate warrant for each row, and the reopened physical
worlds and order tables. The checker reconstructs the ordered roster of
prior, mode and clock relation from the registered chronology. It
intersects the independently warranted numerical bounds with the original
mass enclosures, then uses the event and complement of the same labelled
mode as the normalizer. It issues a probability interval when the
normalizer's lower bound is positive.

```sh
"$LAKE" build +GeoLean.UQ.CoupledModeApproximationSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CoupledModeApproximation.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CoupledModeApproximationSource.lean
```

The replay fixture has two controlled physical worlds, two named priors
and two labelled chronology modes. The strict-before and strict-after
results remain separate. The two fitted readings share the same latent
physical assignment in each world. The fixture uses an independent
numerical radius of `1/64` on each mass estimate. Actual applications
supply authenticated calibration, proxy and fossil observations, and the
error theorem for their own approximation.

## Competing physical histories and priors

Replay `GeoLean.UQ.FamilyHistorySource.replay` with the approved common
target, ordered history and prior roster, and complete original dual
documents for each member. Then call
`GeoLean.UQ.FamilyHistoryEvidence.replay` with the selected execution and
six original signed-increment warrant identities per member. The application
interprets actual paths and error hypotheses under each admitted law. On
that premise the certificate bounds each expected output and any approved
convex mixture by the registered family ceiling.

```sh
"$LAKE" build +GeoLean.UQ.FamilyHistoryEvidence
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/FamilyHistoryEvidence.lean
```

The development fixture reopens three synthetic history and prior
combinations and eighteen stage warrants. It retains the worst-case upper
of `-27/40`, and separately constructs a synthetic baseline trace that
attains its member upper of `-7/5`. The recorded inventory identifies the
originals for the accepted fixture and all twenty-two typed controls.

## Coupled pilot uncertainty and precision

`GeoLean.UQ.PilotUtilitySource.replay` takes the original registration
and report with independently selected SHA-256 and byte counts. The
registration names each graph, target, space, time, history, prior and
mode, as well as its inverse target and order. Each row freezes the
coverage floor and separate forward and inverse width limits.

For each branch call `GeoLean.UQ.PilotBranchEvidence.replayRisk` on its
selected law, risk request and risk report. Use
`GeoLean.UQ.PilotUtilityEvidence.replayRow` for the original forward
source, request, input law, pushforward and the selected inverse order
entry. Pass branch proofs to `GeoLean.UQ.PilotUtilityEvidence.check` in
registration order, with rows grouped in that same order. Its forward
theorem requires an interpretation of the selected joint law and the
actual traces. Its inverse theorem requires the original approximation
warrants under the selected posterior.

```sh
"$LAKE" build +GeoLean.UQ.PilotUtilityEvidence
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CoupledModeApproximationSource.lean
```

The synthetic pilot retains a local-hour and whole-day result on the
early branch and a separate late alternative. The early branch has
fourteen event-role occurrences, three original failure events, and one
total risk of `3/10`. The early whole-day width `6/5` exceeds its frozen
limit of `1`, despite reaching the coverage floor. The opposite chronology
probabilities and the adverse row remain in the replayed report.

## Required worlds and shared systematic error

`GeoLean.Validation.SharedBiasSource.replay` uses the independently
selected original family request and report. Supply measured SHA-256 and
byte lengths for world, instrument group, unit, calibration, separately
selected model predictions and measured readings. Keep an explicit absent
slot when a selected reading or complete world is unavailable.

The kernel derives the allowable systematic bias from each original
observation and its bounded residual. It intersects those intervals with
the calibrated range and retains the original lower and upper witnesses.
Explicit contradictions persist even in a partial world. Compatibility
requires every enrolled world and the supplied calibrated measurement
premises.

```sh
"$LAKE" build +GeoLean.Validation.SharedBiasSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SharedBiasSource.lean
```

The original synthetic readings verify a contradicted world with
allowable intervals `[1, 3]` and `[-2, 0]`, a world that admits exactly
bias `1`, and an unavailable required world. A separate complete
registration exercises the compatible outcome. The independent audit
records each decisive original and retained absence.

## Conditional validation transfer

`GeoLean.Validation.DiscrepancyTransferSource.replay` accepts the
original frozen candidate, quantity, spatial and time frames, source
and target profiles, and ordered observed coverage. Supply independently
selected SHA-256 identities for the declarations and their evidence.
Each changed location, scale and regime has its own scoped original
warrant. Unchanged stages have zero radius.

```sh
"$LAKE" build +GeoLean.Validation.DiscrepancyTransferSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/DiscrepancyTransferSource.lean
```

The transferred bound is conditional on the mathematical interpretations
of the selected warrant originals. Empirical qualification has its own
selected actual evidence and decision. The synthetic fixture has a
location beyond observed support, a changed averaging scale and an
unobserved target regime at that scale. Its exact upper of `6/5` meets
the original tolerance of `6/5` and remains unresolved against `11/10`.

## Calibration and prediction composition

`GeoLean.Validation.CalibrationPredictionSource.replay` consumes the
independently selected study and held-out release, original empirical
risk and its marginal witnesses, a separate physical transfer, and
the original covariance basis and variance report. Supply measured
SHA-256 identities and byte lengths. The study freeze and selected
forecast must each precede the held-out observation.

```sh
"$LAKE" build +GeoLean.Validation.CalibrationPredictionSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/DiscrepancyTransferSource.lean
```

The synthetic example has two held-out blocks and a shared empirical
event. The conditional coverage is `7/10`, the cumulative error radius
is `17/10` and the signed paired contrast variance is `17`. The original
covariance is singular and uses a checked rational Gram witness.
The conditional theorems require interpretations of the empirical risk,
physical discrepancy and covariance on the selected application.
The real negative-control decision is preserved by its separate original
replay.

## Quantitative covariance witnesses

The normal original quantitative decoder reconstructs a rational unit
lower triangular factor and diagonal. It independently checks every
original matrix entry. Positive pivots prove positive definiteness.
A singular positive semidefinite result keeps an exactly checked
nonzero null direction. The full packet retains both fitted and
held-out covariance proofs.

The separate adopted CSV route accepts a one-dimensional covariance
with strictly positive exact variance.

```sh
"$LAKE" build +GeoLean.Validation.QuantitativeValidationSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/QuantitativeCovariance.lean
```

The synthetic fixtures include positive-definite, singular, scalar zero,
and maximum-dimension cases. Both original measurement roles reject
invalid covariance. The contradictory assessment remains rejected.

## Registered validation allowances

`GeoLean.Validation.RegisteredAllowanceOriginals.prepare` checks the
original adoption, evidence basis and prospective held-out evaluation on
the selected candidate, protocol, clock, unit, support and partition.
Supply the approved metadata and measured SHA-256 identities and lengths.
The host authenticates the approvals and the relation between declared
groups and the independently collected observations.

Use `beginLineage` for the first adoption or `extendLineage` with its
checked history. A revised adoption requires fresh original adoption and
evaluation identities and held-out groups outside the earlier exposure
rosters. Use `admitOutcome` on authenticated forecast and release metadata
before reading either body, then pass the exact originals to `score`.
The score retains rejection, an unresolved result or a within-threshold
result. Probabilistic radii carry the exact law, failure event and marginal
warrant. Their joint coverage requires the matching physical and
probability interpretations.

```sh
"$LAKE" build +GeoLean.Validation.RegisteredAllowanceReplay
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/RegisteredAllowanceReplay.lean
```

## Flooding R03 co-datum observation

`GeoLean.Validation.CoDatumFloodObservation.prepareSurvey` checks the
prospective plan and held-out partition, measured hydraulic run, released
metadata, method, all patch calibrations and the exact measured model
output. The verifier supplies the authenticated origins and ensures that
the public review has no access to a held-out path or alias. Use
`replaySurvey` after the release to pass the exact selected reading
originals. A signed missing entry has no corresponding body. One original
may appear in several patch roles when its exact reserved key and
registered supports agree.

The result retains depth bands by named cell, total inundated area,
fixed comparison tolerances, the signed contrast covariance and the
conditional family risk. The physical proof requires matching spatial
coverage, actual co-datum error semantics and the adopted forecast
enclosure. It treats nonnegative depth and thresholded extent as nonlinear
functions and preserves one-sided or missing readings.

```sh
"$LAKE" build +GeoLean.Validation.CoDatumFloodReplay
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CoDatumFloodReplay.lean
```

## Registered forward publication

The forward checker reconstructs the separate FEM request and numerical report,
binds the selected packet to the registered cell loads, and reads the same
diffusion model and two histories from the source and execution protocols.
It checks the published diffusion mean, derivative shift and all four terminal
intervals. The proof encloses the classical reservoir solutions at the same
continuum FEM quantity. It identifies the terminal response with the
continuous-time integral of the registered drive against the exponential
response. It also constructs a common diffusion flow and reservoir solutions
for the registered coefficients.

```sh
python3 tools/replay_e2e_forward.py --lake "$LAKE" \
  --destination /path/to/new/forward-publication
```

The development command checks a forward report assembled from the archived
registered FEM inputs and controlled protocol. It retains the original bytes,
per-input proof source, compiled object and named axiom audits. An independent
alternating series checks both continuum endpoints for each terminal interval.
The spatial proof recovers load 1 on the first original triangle and load
2 on the second almost everywhere. Their half-unit areas give total load
3/2. The continuum output used by the reservoir proof uses original dual
weights (1, 0) and (0, 1/2) on the two triangles. The proof writes it as
the sum of the two integrals against the weak gradient with the archived
zero offset. The adverse controls change a terminal endpoint, declare
observation use and independently alter the error radius, a mesh vertex
or one component of the output weight in the separate FEM request.
The mesh proof relates all six oriented triangle vertex slots to the
original request vertex table. The original boundary roster carries the
zero dimension on each of its four records. The affine maps reconstructed
from those vertices transport the original output density to the two
reference triangles with unit Jacobians. In the archived coordinates the
first map is the identity and the second sends (x, y) to (1 − y, x + y).
The replay rejects a changed boundary dimension and a reversed second
triangle. The formal handoff also requires the SciCert proof request and
an independently approved candidate environment.

For the selected study, supply the original file inventory, the exact
proof request and its role map, and a host-approved compiler bundle.
The verifier binds each original to its declared path and checks the
registered forcing, affine source, alignment and history order before
the owned Lean replay.

```sh
python3 tools/replay_e2e_forward.py \
  --inventory /path/to/forward-original-inputs.json --inventory-sha256 "$INVENTORY_SHA256" \
  --proof-request /path/to/PROOF-REQUEST-E2E-FORWARD-UQ.json --request-sha256 "$REQUEST_SHA256" \
  --source-map /path/to/E2E-FORWARD-UQ-MAP.json \
  --bundle "$BUNDLE" --expected "$ENVIRONMENT_SHA256" --destination /path/to/new/forward-replay
```

The output retains the selected request, role-map and inventory digests,
the measured original inputs, and the checked
`RegisteredForwardInput.certified` declaration with its proof source,
object and named axiom results.

## Two-world identification warrants

`GeoLean.Historical.IdentificationWarrant.replay` checks the original
two-world historical identification packet, including its nested UQ
calculation, model and observation roles, and published claim. The proof
relates retention to the existence of a common reading in each registered
observation interval and prediction interval. Both worlds satisfy the
baseline check. Any exclusion needs a conflict with a declared
distinguishing reading whose source identity is separate from the fitting
sources.

The target proof witnesses a nonempty singleton before returning a point
warrant. For a set it proves both endpoints are realized and every
compatible target lies in their enclosure. Empty compatibility gives an
explicit empty result. When both mechanisms remain compatible, the
mechanism decision abstains. Source authenticity, the observational
assumptions and causal authority require their own evidence.

```sh
"$LAKE" build +GeoLean.Historical.IdentificationWarrant
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/IdentificationWarrant.lean
```

The retained original uses a scaled target and a distinguishing marker
and warrants the model-conditional target `4`. A fixed change makes both
worlds compatible and warrants the enclosure `[3, 4]`. The same change
with the stale point publication is refused. The fixture also checks the
empty-world decision, reuse of a fitting source and an unsupported causal
claim. This verifies the two-world method for `GL-W47-A02`. The controlled
study needs its own registered forward and inverse publications.

## Registered study identification

`GeoLean.Historical.SharedStudyIdentification.replay` uses the existing
forward publication, original shared-age inverse report and fitted
identification document. The verifier measures the custody pins on the
actual submitted files. Lean matches the execution protocol, numerical
report, FEM request and forcing registration byte for byte and compares
the resolved FEM packet, enclosure, registration and ordered histories.
It replays the two upstream proofs and compares the published fitted
decision with the age cells and witnesses from the inverse result.

The separate confirmation decision retains every history with a jointly
compatible age assignment at the shared physical output. It reports a
point only when both histories have fitted witnesses, the selected
history has a positive fitted probability lower bound, and the checked
trajectory and ages satisfy the original fit and confirmation readouts.
Otherwise the retained names give an outer support set. Empirical
authority and confirmation-source independence remain application
obligations.

```sh
python3 tools/replay_e2e_inverse_inputs.py --check-forward-binding --lake "$LAKE" \
  --destination /path/to/new/study-binding
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/RegisteredSharedAge.lean
```

For the combined replay, independently select the forward and inverse
inventories, both upstream requests, and the raw identification file
digest. The inverse inventory carries the original identification file.
The command checks the four paired source buffers and exact FEM bounds.
It decodes the fitted publication before running the numerical replays.

```sh
python3 tools/replay_e2e_identification.py \
  --forward-inventory "$FORWARD_INVENTORY" --forward-inventory-sha256 "$FORWARD_PIN" \
  --forward-request "$FORWARD_REQUEST" --forward-request-sha256 "$FORWARD_REQUEST_PIN" \
  --forward-source-map "$FORWARD_SOURCE_MAP" \
  --inverse-inventory "$INVERSE_INVENTORY" --inverse-inventory-sha256 "$INVERSE_PIN" \
  --inverse-request "$INVERSE_REQUEST" --inverse-request-sha256 "$INVERSE_REQUEST_PIN" \
  --identification-sha256 "$IDENTIFICATION_PIN" \
  --bundle "$BUNDLE" --expected "$ENVIRONMENT_SHA256" --destination /path/to/new/identification-replay
```

An accepted run retains `SharedStudyCandidateInput.certified`, its
proof object, and the exact input identities. The formal handoff also
requires the selected SciCert identification request and publication
and the matching upstream handoffs.

## Retained joint confirmation

From the GeoLean root, replay the retained registration, prior and partition
checks, and the 20 campaign reports with the pinned Lake environment.

```sh
PYTHONPATH=. python3 tools/replay_e2e_joint_confirmation.py --lake "$LAKE"
```

The runner measures the archived inputs, verifies their recorded ordering,
and decodes the original 87,040-byte tape. It recomputes each campaign's
tape and row-output digests from the frozen branch outputs, the finite
count-tail bounds, and the outward-rounded binomial diagnostic interval.
One Lean entry point decodes the original registration, verifies the fit and
calibration roles, posterior arithmetic and rounding threshold, and uses
the same registration to check the tape and report. It recomputes the
sample means, clipped intervals, reference containment and success across
all 20 campaigns. The controls reject a changed sample count, stopping rule,
fitted branch prior, reported interval, and false success for a failed
campaign. A correctly recorded failure keeps its campaign slot and count.

The kernel fixture derives simultaneous coverage of at least `19/20` for
one campaign under the uniform product law and the registered scientific
enclosures. The same theorem derives containment for each reported success
under those enclosures. The nominal risk threshold first holds at 254 rows
and the frozen experiment has 256 rows per campaign. The retained report records
20 successes and the diagnostic interval `[1785775523/2147483648, 1]`.
Independent tape custody, the acquisition law and the source-bound
enclosures of the shared-FEM candidate remain separate obligations.
[Retained replay record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-joint-confirmation.json)
· [Original study evidence](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-campaign-evidence.json)

## Shared-history word law

```sh
"$LAKE" build +GeoLean.Statistics.SharedHistoryCoverage
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SharedHistoryCoverage.lean
```

One uniform 64-bit word selects the same history branch for all four
targets in a slot. The proof bounds the common threshold event under the
product law on the registered slots. It transports the threshold mass to
the fitted posterior enclosure and allows a retention mask that depends on
the full word sequence. A failed slot contributes its full support band.
The fixture checks this arithmetic on 256 synthetic slots. A candidate
claim also requires the selected witnessed outcomes, posterior and
scientific reference bounds.
[Shared-history method and fixture audit](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-shared-history-word-law.json)

## Retained fixed-count campaign lineage

Use the historical SQLite ledger and its report to check the declared
campaign scope. Run from the GeoLean root with the pinned Lake environment
and a Python environment with `cryptography` installed for Ed25519 verification.

```sh
PYTHONPATH=. python3 tools/replay_fixed_campaign.py --lake "$LAKE"
```

The host checks both original file digests. It recomputes the 3,844 event
digests and their links, binds declaration and audit payload identities to
the database rows, and compares the derived counts to the report. It
reopens the signed generation, protocol and activation statements and the
three signed statements for each of the 768 slots under the pinned historical
local trust snapshot. It checks each payload against its exact declaration,
subject and signer, then passes the typed projection to Lean. The checker
requires one registered slot and one terminal outcome per declared index,
distinct source, specimen and reward identities, and exposure before
feedback. The archive uses the protected feedback profile. Lean locates the
first feedback event in the submitted rows and proves that every exposure
precedes it. The replay refuses a control which exchanges the last
confirmation exposure with the first fit feedback while preserving the order
within each run. The three partitions each contain 256 slots in this ledger.

The witnessed profile keeps the original event indices and checks one extra
audit position between all runs being registered and the first exposure
record. The archive predates this event. The local run inserts a synthetic
witness at the measured boundary and checks that the 768 existing slots are
retained. It refuses a witness that aliases a registration or follows an
exposure. The host supplies the authenticated witness and its position.

Lean proves that replaying the same projection adds zero sample or reward
identities. The fixture retains failed and aborted slots, excludes those
slots from completed rewards, and rejects an omitted failure, repeated
reward, derived source and premature feedback. A supplied withdrawal
removes the corresponding completed reward. The replay establishes
declared-scope record consistency. Independent recorder and chronology
approval, acquisition and RNG provenance, and the current shared-FEM
candidate's ledger remain open.
[Replay record](../release/formal-handoffs/GL-W49-E2E01/local-fixed-campaign-lineage.json)
· [Archived attestation replay](../release/formal-handoffs/GL-W49-E2E01/local-archived-attestations.json)
· [Protected feedback boundary](../release/formal-handoffs/GL-W49-E2E01/local-protected-feedback-boundary.json)
· [Witnessed campaign chronology](../release/formal-handoffs/GL-W49-E2E01/local-witnessed-chronology.json)

## Witnessed confirmation words

```sh
"$LAKE" build +GeoLean.RecordedRun.ConfirmationWords +GeoLean.RecordedRun
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ConfirmationWords.lean
```

The exact-byte replay matches the request to the checked campaign, selected
procedure, generation, word source, registered confirmation roster and
unopened ledger head. It matches every word against the record ID, specimen,
terminal status and encoding digest in the corresponding confirmation slot.
An unavailable word must retain the failed slot with the original
unavailable diagnostic and no draw or values. The fixture checks changes
to the word, order, unavailable slot, unopened head and reward identity.
The host verifies the signed transcript, ledger chain and SHA-256
identities. Statistical independence and calibration of the word source
remain scientific premises.
[Confirmation word replay evidence](../release/formal-handoffs/GL-W49-E2E01/local-confirmation-words.json)

To replay a selected witnessed publication, supply its four original file
digests, the authorized word-source approval file and digest, and the
independently selected historical local trust snapshot identity. The input
directory contains `sample_and_exposure_ledger.sqlite`,
`sample_and_exposure_ledger.json`, `controlled_procedure.json` and
`controlled_outcomes.json`.

```sh
PYTHONPATH=. python3 tools/replay_witnessed_campaign.py \
  --input-directory "$PUBLICATION" --lake "$LAKE" \
  --ledger-sha256 "$LEDGER_PIN" --report-sha256 "$REPORT_PIN" \
  --procedure-sha256 "$PROCEDURE_PIN" --outcomes-sha256 "$OUTCOMES_PIN" \
  --approval "$WORD_APPROVAL" --approval-sha256 "$APPROVAL_PIN" \
  --local-trust-sha256 "$LOCAL_TRUST_PIN"
```

The runtime uses `cryptography` to verify the stored campaign and word
attestations. It completes witness verification before opening the outcome
file. It recomputes each exact outcome digest from the original fields and
matches it to the signed terminal reward before calling Lean. The receipt
records original and projection digests, the witness position and the
replayed confirmation and unavailable counts.
[Signed fixture intake evidence](../release/formal-handoffs/GL-W49-E2E01/local-witnessed-original-intake.json)

For combined coverage replay, add the independently selected execution
protocol and the digest of `risk_allocation_and_native_coverage.json` in
the publication directory to the same command.

```sh
  --execution-protocol "$EXECUTION" --execution-protocol-sha256 "$EXECUTION_PIN" \
  --statistics-sha256 "$STATISTICS_PIN"
```

The host remeasures the execution protocol's domain-separated identity
against the signed campaign proposal. Lean reads the fitted cutoff,
complementary probability bounds and branch enclosures from the same frozen
procedure, matches the outcome trace to the witnessed words, and derives the
four published intervals with full support for failed slots. The combined theorem
checks the total reported bound of at least `19/20` under the declared
product law and scientific enclosure premises. The signed local fixture
contains 256 confirmation slots. Candidate-specific identification,
acquisition and joint-risk evidence remain prerequisites for the handoff.
[Combined replay evidence](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-witnessed-statistics.json)

## Shared-study coverage binding

```sh
"$LAKE" build +GeoLean.Statistics.SharedStudyCoverage
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SharedStudyCoverage.lean
```

The combined entry point takes the same GeoLean original identification and
witnessed statistics inputs. It first compares the execution protocol
bytes, then replays both proofs. It checks the direct sampler's cutoff
against the fitted posterior using half-even rounding, matches the ordered
history and terminal bands to the upstream replays, and checks the selected
FEM, forcing and posterior identities. The verifier supplies independently
measured identities for the original fitted posterior and sampler proposal.

The local fixture verifies the original-source matching rules. The coverage
theorem uses those matched posterior and physical reference rows under the
declared product law. A released candidate requires the current original
publications and upstream handoffs.
[Shared-study binding audit](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-shared-study-coverage.json)

To replay the original shared study and witnessed coverage together, run
the following command from the GeoLean root. Select the inventory, request,
identification, campaign, approval, trust and environment digests through
the independent review. The forward request also pins the source map.

```sh
PYTHONPATH=. python3 -B tools/replay_e2e_study_coverage.py \
  --forward-inventory "$FORWARD" --forward-inventory-sha256 "$FORWARD_PIN" \
  --forward-request "$FORWARD_REQUEST" --forward-request-sha256 "$FORWARD_REQUEST_PIN" \
  --forward-source-map "$FORWARD_MAP" \
  --inverse-inventory "$INVERSE" --inverse-inventory-sha256 "$INVERSE_PIN" \
  --inverse-request "$INVERSE_REQUEST" --inverse-request-sha256 "$INVERSE_REQUEST_PIN" \
  --identification-sha256 "$IDENTIFICATION_PIN" \
  --campaign-directory "$PUBLICATION" --word-approval "$WORD_APPROVAL" \
  --word-approval-sha256 "$APPROVAL_PIN" --local-trust-sha256 "$LOCAL_TRUST_PIN" \
  --ledger-sha256 "$LEDGER_PIN" --report-sha256 "$REPORT_PIN" \
  --procedure-sha256 "$PROCEDURE_PIN" --outcomes-sha256 "$OUTCOMES_PIN" \
  --statistics-sha256 "$STATISTICS_PIN" \
  --bundle "$BUNDLE" --expected "$ENVIRONMENT_PIN" --destination "$FRESH_OUTPUT" --seconds 900
```

The verifier selects the original execution through the forward inventory
and checks it against the inverse originals and signed campaign proposal.
It authenticates the registered word transcript before opening outcomes and
derives the sampler proposal digest from the frozen procedure. On success the
command retains `Proof.lean`, `Proof.olean` and `report.json` with the exact
input identities, measured environment and named axiom audits. The retained
development inputs exercise stale identification and kernel refusal of an
incomplete study. Candidate acceptance requires the selected SciCert coverage
publication and its upstream handoffs.
[Owned coverage replay](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-owned-shared-study-coverage.json)

## Joint risk under adaptation

Run these checks from the GeoLean root with the pinned Lake environment.

```sh
"$LAKE" build +GeoLean.Statistics.JointRisk +GeoLean.Statistics.StatisticalProcedureSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/JointRisk.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/RetainedAdaptiveComposition.lean
```

The coverage theorem requires evidence on one measure for numerical error,
sampling error, execution failure, the calibration family and selection
refusal. It treats refusal as failure and requires a time-uniform bound
for every selectable calibration branch. The continuous fixture proves a
joint lower bound of `11/32` after charging all five channels. It derives
selected calibration failure of `7/32` when each individual branch fails
with probability `1/8`. A separate control has risk `1/8` at every fixed
time and `1/4` at the data-dependent stopping time.

The retained packet and independent request are exact bytes from
`research/joint-calibration/` at SciCert commit
`70bedd863f9854d7c922280b2efc7a35a4ca5fca`. Lean checks the declared
unit-interval procedure and proves its original `7/16` lower bound.
The controls reject a substituted law and theorem name. Applying the
theorem to an actual study requires the candidate's procedure, law and
event evidence, including evidence for each marginal bound.
[Joint-risk proof and replay record](../release/formal-handoffs/GL-W44-A04/local-joint-risk.json)

## Controlled study proof graph

Run the common graph binding checks from the GeoLean root.

```sh
"$LAKE" build +GeoLean.Proof.ControlledStudy
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ControlledStudyGraph.lean
```

The verifier supplies the selected root, candidate scope, and each branch's
original request identity, theorem name and profile. The binding requires
the full branch roster, distinct proof roots and receipt identities, and
matching candidate, protocol, law, target, environment and trust snapshot.
It compares the required receipt links with direct references in the actual
selected graph. A derivation of the root proposition requires the measured
object hashes, the profile's branch proofs, and the proof rule that
combines them for the selected root.

The structural fixture exercises the generated-root reader and rejects a
missing branch, a different candidate, a substituted receipt and a missing
direct edge even when the upstream root remains reachable. Lean also reads
the original `native_graph.json` at SciCert commit
`70bedd863f9854d7c922280b2efc7a35a4ca5fca`. Its four unselected bounded-IID
nodes cover individual targets and carry empty dependency lists. The archived
graph fails the eight-branch binding. The proof fixture and archive replay
leave the current candidate's branch proofs and scientific composition open.
[Graph binding and archive record](../release/formal-handoffs/GL-W48-E2E01/local-controlled-study-graph.json)

For exact file binding, replay through `GeoLean.Proof.ControlledStudyOriginals`
with the verifier's independently selected graph and root request digests,
per-branch source and compiled object digests, and the original files. Use
independently authenticated handoffs. Each branch request must match its
selected goal and each receipt must match the identity used by the branch
links. The checker hashes those exact file bytes and verifies every canonical
object preimage in the packet, including entries outside the selected root's
closure. `Checked.compose` takes rules over those branch files and a rule
interpreting the selected root request.

```sh
"$LAKE" build +GeoLean.Proof.ControlledStudyOriginals
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ControlledStudyGraph.lean
```

The fixture exercises a fixed preimage table, including an unselected object
change that keeps the selected graph traversable. The candidate handoff
requires a verifier-owned digest provider, fresh proof files for every
branch and the candidate's scientific rule and premises.
[Original-file replay evidence](../release/formal-handoffs/GL-W48-E2E01/local-original-proof-files.json)

The first scientific composition rule is
`GeoLean.Proof.ControlledStudyCoverage.registered_pair_coverage`. It recovers
the prior and dated trajectory pair from the inverse proof, applies the
original fitted fossil count product to that pair's readout likelihoods, and
uses the resulting positive-normalizer posterior in the four-target bound.
The exact published report and its `19/20` minimum remain in the conclusion.
The physical premise is that both fitted trajectories satisfy their matching
forward terminal enclosures at the registered terminal time.

```sh
"$LAKE" build +GeoLean.Proof.ControlledStudyCoverage
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SharedStudyCoverage.lean
```

[Paired fitted coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-paired-fitted-coverage.json)

`GeoLean.Proof.ControlledStudyTerminal.checkPair` replays both fitted
trajectories under the registered FEM forcing and compares their terminal
enclosures with the original forward rows. It checks the exact time, a
unique row per history, and the full numerical and forcing radii for both
coordinates. Use `checked_terminal_coverage` with both checked enclosures
to discharge the terminal premise on the same paired fit. If the producer
box overlaps a published band without fitting inside it, the verifier
computes a Taylor approximation from the same affine equations. It bounds
the residual and charges the original initial and FEM forcing errors over
the checked stage horizon. The retained gradual history's refined terminal
box is disjoint from both published bands. Candidate coverage still requires
coherent physical bounds and the original root request.

```sh
"$LAKE" build +GeoLean.Proof.ControlledStudyTerminal
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ControlledStudyTerminal.lean
```

[Terminal coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-original-terminal-coverage.json)
· [Affine terminal refinement](../release/formal-handoffs/GL-W48-E2E01/local-affine-terminal-refinement.json)

The coupled forward alternative uses
`GeoLean.Dynamics.E2ECoupledForwardTerminals.projectOriginal`. It reads the
selected protocol and alignment bytes and takes the original registered
FEM and base trajectory replay. It derives both histories using the same
affine rates and candidate offsets used by the inverse checker. Its two
boxes use the registered forcing transfer and contain the later trajectory
endpoints when their checked laws, initial states and times match. The
projection takes no fitted likelihoods or recorded outcomes. A released
candidate still needs a forward publication and a statistical procedure
that select this same law.

```sh
"$LAKE" build +GeoLean.Dynamics.E2ECoupledForwardTerminals +GeoLean.Proof.CoupledStudyCoverage
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/E2ECoupledForwardTerminals.lean
"$LAKE" env lean -j 1 --tstack=65536 --run tests/lean/support/E2ECoupledForwardTerminalsReplay.lean \
  "$ORIGINALS" "$ALIGNMENT_PIN" "$REGISTRATION_PIN" "$AFFINE_PIN"
```

For the retained development command, stage the six files from the
registered FEM archive plus `execution-protocol.json` from the retained
forward selection and `alignment.json` from the shared-age fixture. Verify
the exact digest roster in the replay record before running the command.
[Coupled projection and original pins](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-coupled-forward-projection.json)

### Witnessed coverage for the coupled projection

`GeoLean.Statistics.CoupledForwardCoverage.preflight` takes the coupled
projection of the original execution bytes and the selected fitted
posterior. It checks the original procedure and identification against
the exact terminal rows, continuum forcing bounds, conserved diffusion
mean, direct sampler cutoff and frozen confirmation roster before the
witnessed outcome replay. `Checked.coverage` derives simultaneous
model-conditional coverage when the fitted weight and physical endpoints
lie in the checked enclosures. The existing scaled-forcing replay remains
available for historical inputs.

```sh
"$LAKE" build +GeoLean.Statistics.CoupledForwardCoverage
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SharedStudyCoverage.lean
```

The fixture decodes a local procedure and changes one forcing or terminal
field at a time. Candidate replay still requires the selected forward
publication, coupled statistical producer, and original fitted posterior
and composed root handoffs.
[Coupled coverage development record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-forward-coverage.json)

### Coverage of the original fitted trajectories

`GeoLean.Proof.CoupledStudyCoverage.prepare` verifies that the statistical
and inverse replays use exact matching execution bytes and selection pins.
It projects forward terminal rows from the same FEM and base trajectory
used by the inverse proof, then checks both registered fitted histories
against those rows. The theorem `Checked.coverage` derives the four-target
bound for the fitted posterior weight and the actual physical endpoints.
Its fixed-count coverage remains conditional on the registered product law.

The coupled projection command above also exercises the retained primary
trajectory and checks refusal when it is transplanted into the other row
or paired with a changed horizon. The execution and posterior selection
comparisons use local controls. Completing the selected graph requires the
released originals for both fitted histories, the compatible coupled
statistical procedure and the other candidate branch proofs.
[Coupled fitted coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-coupled-fitted-coverage.json)

### Published coupled forward rows

`GeoLean.Dynamics.E2ECoupledForwardTerminals.checkPublication` decodes the
original diffusion source and forward report. It keeps the established
forward report layout and checks the coupled forcing tag with scale one
and the original registered gain. It compares the published mean, horizon,
FEM enclosure, forcing shift and the two ordered terminal rows with the
prospective projection. `CoupledStudyCoverage.replayPublished` requires
this match before interpreting confirmation outcomes. Its
`PublishedStudy.coverage` theorem applies at the values in the report.

Run the retained projection command with the independently pinned
`source-protocol.json` and `forward_uq.json` from the retained forward
selection in a fifth-argument directory. The runner replays the historical
report under its original scaled rule, then checks a locally encoded
coupled report and one-field controls. The candidate replay needs a
released forward report and statistical procedure on the same coupled
law and the authorized graph originals.

```sh
"$LAKE" build +GeoLean.Proof.CoupledStudyCoverage
"$LAKE" env lean -j 1 --tstack=65536 --run tests/lean/support/E2ECoupledForwardTerminalsReplay.lean \
  "$ORIGINALS" "$ALIGNMENT_PIN" "$REGISTRATION_PIN" "$AFFINE_PIN" "$RETAINED_FORWARD"
```

[Coupled forward report evidence](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-coupled-forward-publication.json)

### Coupled publication preflight before outcome access

`CoupledStudyCoverage.preparePublished` takes the execution and procedure
bytes, the original forward and inverse selections, and the frozen
identification. Its result retains the checked publication, both fitted
endpoints and the approved design. `replayReadyPublished` uses the same
execution and procedure bytes when it receives the witnessed statistics.

The GeoLean verifier can supply a `before_outcomes` checkpoint to
`tools.replay_witnessed_campaign.prepare_originals`. This callback receives
the exact execution and procedure bytes after the signed proposal and
word witness have been authenticated. Use
`geolean.core.shared_study_coverage_native.preflight_coupled` with those
bytes and the independently selected study files and Lean installation.
Retain its proof receipt, then return `True` to permit the statistics
and outcome reads. A failed proof stops the read. The local controls use
a signed development study and leave the authorized candidate route open.
[Preflight verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-publication-preflight.json)

The owned entry point is
`geolean.core.shared_study_coverage_native.replay_coupled`. Pass the
independently selected forward and inverse originals and a campaign
reader that calls
`prepare_originals(..., execution=execution, before_outcomes=authorize)`
with its selected custody pins. The entry point compiles the preflight
before `authorize` returns, then compiles
`CoupledWitnessedCoverageInput.certified` on the same execution and procedure.
The final proof includes the verifier-generated preflight declarations
and can be checked on its own. On acceptance the destination contains
`Preflight.lean`, `Preflight.olean`, `Proof.lean`, `Proof.olean`, a
joint `report.json`, and `handoff.json`. Candidate use requires the authorized coupled study
selection and its original publications.
[Owned coupled verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-owned-coupled-coverage.json)

For independent verification, call the same entry point with
`handoff_directory` and the externally selected SHA-256 of its
`handoff.json` as `expected_handoff`. Use
`prepare_originals(..., execution=execution, before_release=authorize)`
to supply the signed campaign identity and statistics pin before the
reader opens either result file. Select the same execution, proof
environment and coupled recipe independently. The verifier regenerates
the proof sources and measures the retained producer files after the new
kernel checks. Each host retains its own objects. The independent receipt
records the producer manifest digest as `verified_handoff_sha256`.
[Independent handoff verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-coverage-handoff.json)

### Request-bound coupled coverage root

`GeoLean.Proof.ControlledStudyCoupledRoot.bindRequest` accepts the verifier's
interpreter for the original root request. The interpreter projects the
selected scope, graph and root, eight branch selections, role-ordered
scientific inputs, and requested minimum coverage. The checker compares
that projection with the measured original graph and branch proof files,
then measures the original study inputs in the order defined by
`Inputs.files`. The input measurements retain the original byte lengths
and hashes for all histories, cells, and witnessed statistical documents.

`replay` applies the published coupled study to those exact inputs and checks
the requested minimum against its report. `Checked.certified` combines this
result with the eight branch proofs for the selected original proof files.
The conclusion describes the fitted trajectories and their coverage at
the published quantities, conditional on the registered law. The verifier
supplies the independently approved interpreter, measured hash function,
branch proofs, and original candidate files under the applicable custody
rules.

```sh
"$LAKE" build +GeoLean.Proof.ControlledStudyCoupledRoot
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ControlledStudyGraph.lean
```

The local fixture uses a small request interpreter and a preimage table
to exercise the request and original-role checks. The selected candidate
handoff requires the authorized `E2E-COMPOSE` originals and candidate
proofs.
[Coupled root evidence](../release/formal-handoffs/GL-W48-E2E01/local-coupled-root.json)

## Original canonical JSON bytes

`GeoLean.Wire.Canonical.checkSource` parses the original bytes once and
returns the decoded value with its canonical bytes. `CheckedSource.sound`
proves that both byte sequences satisfy the same grammar and limits and
that the canonical bytes decode to the normalized value.
`CheckedSource.ingress_agrees` connects this result to the in-memory value
encoder. `CheckedSource.preimage` applies the selected GeoLean or legacy
SciCert domain prefix. The verifier supplies SHA-256 for those exact bytes.

```sh
"$LAKE" build +GeoLean.Wire.CanonicalSource +GeoLean.Wire.Graph.ConfirmedRoot
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CanonicalSourceReplay.lean
python3 -m pytest -q tests/test_codec.py
```

The fixture uses the three pinned W02 canonical values, nine malformed wire
inputs, the wrong bundle shape, and the valid bundle with its selected root.
GeoLean's Python codec checks the corresponding file and in-memory inputs.
The formal handoff pins the GeoLean revision, compiler, fixture object,
named axiom audit and retained SciCert input digests.
The installed SciCert CLI and API and the cross-platform release replay use
the candidate and environment inputs from the SciCert plan.
[W02 formal handoff](../release/formal-handoffs/GL-W02-A01/canonical-source-handoff.json)

## Original typed object graphs

`GeoLean.Wire.Graph.confirmPacketRoot` reads a `scicert-bundle/0.2` packet
and checks its selected root and inventory paths. It generates a checked
dependency schedule from digest-sorted entries and keeps the original
decoded packet in the result. The verifier supplies its SHA-256 function.
The checker confirms every declared object digest against the canonical
envelope bytes with the historical `scicert-core/0.2` domain.

```sh
"$LAKE" build +GeoLean.Wire.Graph.ConfirmedRoot
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ConfirmedGraph.lean
"$LAKE" env lean -j 1 --tstack=65536 release/formal-handoffs/GL-W03-A01/CanonicalGraphCompatibility.lean
```

The fixture reconstructs the eight pinned W03 packets byte for byte and
uses independently measured hashes keyed by full preimage. Both object
orders produce the same dependency schedule and selected vector. Tests
cover incorrect references, a stale object digest, an unreachable object,
a missing object, a duplicate digest, and a cycle. The confirmation covers
the graph envelope and the selected root's dependencies. The packet's
scientific claim and any detached attachment bytes have their own checks.
The cyclic wire case is refused by GeoLean's root witness check. The
retained SciCert transcript reports a hash mismatch for the same packet.
[W03 formal handoff](../release/formal-handoffs/GL-W03-A01/confirmed-graph-handoff.json)

### Exact statement requests

```sh
"$LAKE" build +GeoLean.General.SourceCorrespondence
python3 tools/replay_exact_method_request.py --lake "$LAKE" --destination /path/to/new/w06-replay
```

The W06 fixture combines the original Taylor packet's bounded byte grammar,
checked root and finite derivation with a separate statement request. The
kernel binds that request to the decoded proposition
`200 ≤ exp(165649/31250)`, with an empty context and assumption list. The
public checker accepts reordering and whitespace changes. It refuses
changes to the argument, lower bound, unit, symbol, context or root selector.
Lean and Python compare canonical bytes for the whole packet and every
request vector.

The bridge trusts the selected compiler and imports, the verifier's
SHA-256 implementation and its selection of original bytes and process
environment. Lean checks the packet grammar and limits, references,
exact statement and proof. The host measures each original object
preimage and rejects a mismatched digest. The retained attachment references
are carried in the graph. Attachment-byte custody and installed SciCert
validation require their own evidence.
[W06 formal handoff](../release/formal-handoffs/GL-W06/exact-method-handoff.json)

### Original variational targets and worlds

```sh
"$LAKE" build +GeoLean.Scientific.VariationalTargetSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/VariationalTargetModes.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/VariationalTargetSignatures.lean
```

The resolver checks the original target and request against the selected
model, output dimension, mode and witness names. The typed witness supplies
existence and, in unique mode, uniqueness over the actual model output
image. The original world carries its ordered, resolved assumptions.
A separate approval binds its named nonemptiness witness to an actual
realization of the same model. The verifier supplies the measured source
and denotation digests, model lookup, typed output map and independent
world approval. The fixture uses a mathematical zero-form model and a
local approval predicate. Physical interpretation of a selected model
and world requires independently approved originals.
[Original target and world replay](../release/formal-handoffs/GL-W38-A02/local-original-target-and-world.json)

### Original model transport

```sh
"$LAKE" build +GeoLean.Scientific.VariationalTransportSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/VariationalTargetModes.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/VariationalTransportSignatures.lean
```

The checker binds original transport bytes to the selected request and
both original models. Each named frame, domain, law and boundary witness
is checked for its exact pair of references. The proof then requires the
approved interpretation of each witness on the same variational state
map. The mode and exact output image follow from form and load transport
and an injective scalar conversion on the original target set. The local
fixture uses an identity state map and doubles the output. Its approvals
are fixture inputs. Physical calibration and applicability still require
independently approved originals for the selected installed pair.
[Original transport replay](../release/formal-handoffs/GL-W38-A03/local-original-model-transport.json)

### Original affine chart rectangles

```sh
"$LAKE" build +GeoLean.Scientific.PhysicalChartReplay
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/PhysicalChartTransport.lean
```

The checker reopens the exact chart declaration and request, matches the
selected domain and physical references, and compares the declared
source volume with the original rectangle widths. The geometric proof
gives the actual restricted Lebesgue pushforward and image volume.
The weak-form proof takes a separate calibration for the exact chart,
region and field pair, with actual operator and covector correspondence
and image integrability. Both original fixtures exercise these proofs
with locally matched fields. Installed physical applicability requires
independently approved originals.
[Original physical chart replay](../release/formal-handoffs/GL-W38-A05/local-original-chart-rectangles.json)

### Original temporal averages

```sh
"$LAKE" build +GeoLean.General.TemporalAverageSource
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/TemporalTargetSource.lean
```

The average names the canonical identity of the original instantaneous
target. The selected operator and loss contract bind the actual uniform
mean, the interpreted canonical-time field, and the exact point and window.
Lean proves the bound from an integrable field and its almost-everywhere
deviation on the window. On the fixture, the original instantaneous value
is `9` and the uniform mean is `7`. Conversion from BP to years CE
preserves the same approval and actual difference. The verifier resolves
the original point identity and supplies independent approval and loss
evidence for an installed case.
[Original temporal average replay](../release/formal-handoffs/GL-W38-SCI01/local-original-temporal-average.json)

## Original composed proof programs

`GeoLean.Proof.Replay.replay` reads the original `scicert-proof-program/0.5`
packet and separate `scicert-proof-request/0.5` request. Provide the original
attachments, their descriptors, and the typed leaf certificates indexed by
those bytes. The verifier supplies the hash function. Replay checks the raw
packet and attachment hashes, the attachment lengths, and every object hash
over the canonical envelope with the historical `scicert-core/0.2` domain.
It checks the typed rules of every listed root and confirms that the roots
account for all entries. The resulting proof uses the claim and exact
assumption set of the requested root.

```sh
"$LAKE" build +GeoLean.Proof.Replay
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ProofProgramReplay.lean
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ProofProgramScope.lean
```

The archival fixture uses independently measured SHA-256 results keyed by
full preimage. Its proof gives the retained linear solve bound and the
bounded-IID mean coverage under the mean theorem's sampling conditions. The
scope fixture checks root selection, assumption effects, a changed context
in an unused node, and a re-pinned packet with a stale object digest.

## Original solver certificates

Run the retained solver replays from the GeoLean root.

```sh
"$LAKE" build +GeoLean.General.SolverReplay
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SolverReplay.lean
```

`GeoLean.General.SolverReplay.replay` decodes the original certificate
packet and separate request. It compares the full sparse operator, RHS,
candidate and affine quantity of interest before checking the residual
and the original operator's stability witness. For the inverse profile,
Lean computes the least nonnegative bound on `|R(b - Av)|` across all
coordinates. It proves existence and uniqueness for the requested discrete
equation and the computed and requested error bounds. A wider request
leaves the computed radius unchanged.

The nonsymmetric packet and request preserve the exact bytes of
`examples/approximate_inverse/program.json` and `claim.json` at SciCert
commit `70bedd863f9854d7c922280b2efc7a35a4ca5fca`. The dominance fixture
retains the `packetBytes` and `requestBytes` literals from the same
commit's `examples/approximate_inverse/source_bound/cases/valid-dominance.lean`.
The two replays derive radius `1`. The nonsymmetric case derives a
transformed residual bound of `9/10`. The IEEE control adds exact binary64
encoding of the dominance residual bound and rejects an altered upper
encoding. Physical error channels, large sparse capacity, and current
candidate qualification remain separate obligations.
[Solver replay record](../release/formal-handoffs/GL-W41-A01/local-solver-replay.json)

For the fixed W09 SPD system, run the standalone original-byte fixture
with the same pinned toolchain.

```sh
"$LAKE" build +GeoLean.General.SolverReplay +GeoLean.Wire.Scientific.Roots.PrimitiveRules
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/FixedSPDResidual.lean
```

The typed stability check recomputes the smallest rational Gershgorin
row margin from the selected matrix. The fixture establishes margin `2`,
squared original residual `5/32`, and an error radius of `1/4` for each
coordinate of the unique discrete solution. It replays the original
packet and separate request, then checks the asymmetric, non-dominant,
foreign-operator and understated-residual variants.
The audited asymmetric and non-dominant variants have squared residuals of
`53/256` and `13/64` respectively. Both satisfy the unchanged Euclidean
upper bound of `1/2`. The audit records the original and changed packet
and request digests, the upstream CSR proof and the compiled declarations.
[Scoped W09 audit](../release/formal-handoffs/GL-W09-A01/local-scoped-audit.json)
· [W09 formal handoff](../release/formal-handoffs/GL-W09-A01/spd-residual-handoff.json)

The W08 handoff replays the signed IEEE and exact CSR fixtures and checks
that the CSR is read from the same original value admitted by W02. Its
record includes the signed words, exact rational values and input digests.
[W08 formal handoff](../release/formal-handoffs/GL-W08-A01/exact-arrays-handoff.json)

The development command resolves the archived inverse inputs and checks
the forward publication on the exact same execution protocol. It refuses
a separately valid forward publication tied to a different protocol. The
Lean fixture exercises the conservative and witnessed decisions at a
checked continuum output. Completing the combined replay requires the
actual candidate inverse report, its history cells and the SciCert
identification publication and request.

### Bernoulli enclosures and sealed reports

```sh
"$LAKE" build +GeoLean.General.SolverCertificates +GeoLean.Wire.Scientific.Methods.EnclosureMeanRules +GeoLean.Wire.Scientific.Methods.RecordedReport
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/SourceBernoulliEnclosure.lean
```

The fixture resolves the selected procedure from each original typed
packet. Input zero gives `[0, 0]`. Input one gives `[1/8, 1/2]` with
clipping and `[1/8, 5/8]` with wider support. The report checker solves for
the coefficient `1/2` and verifies a mixed report with interval
`[-7/16, 1]` and a full fallback report with interval `[-1/2, 1]`.
Both the pointwise and report paths refuse support that excludes either
output. A narrowed fallback is refused even when its aggregate is
recomputed. The sealed flag is checked as part of the recorded arithmetic.
Run provenance and installed SciCert qualification have separate gates.
[W10 formal handoff](../release/formal-handoffs/GL-W10-A01/bernoulli-enclosure-handoff.json)

### Fixed-count product Bernoulli coverage

```sh
"$LAKE" build +GeoLean.BoundedMean +GeoLean.Wire.Scientific.Methods.MethodConstruction
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/FixedBernoulliTail.lean
python3 tools/replay_bounded_mean.py --lake "$LAKE" --destination /path/to/new/w11-replay
```

The replay measures the original 10,000-draw packet and reconstructs its
selected coverage proof from the original bytes. It also replays a
16-draw variant. Both proofs have empty assumption lists in the typed
graph. The six controls change the count, support width, radius, risk,
Taylor argument or Taylor lower bound. Every altered packet reaches
typed selection, and both premises replay separately before the
coverage rule refuses the changed obligation. The kernel fixture proves
the corresponding guarantees for every conforming trace under the
specified product law. Field sampling and installed SciCert validation
require separate evidence.
[W11 formal handoff](../release/formal-handoffs/GL-W11-A01/bounded-mean-handoff.json)

### Exact Taylor witnesses

```sh
"$LAKE" build +GeoLean.Analysis +GeoLean.Wire.Scientific.Roots.TaylorWitness
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/ExactTaylorWitness.lean
```

The retained degree-20 witness proves the lower bound `200` at
`165649/31250`. The radius fixture derives that argument from a count
of `10000`, support `[0, 1/2]` and radius `407/50000`, and checks the
failure budget `1/100`. The checker also confirms the degree-three
partial sum `79/48` at `1/2` and refuses negative arguments, inflated
lower bounds, insufficient degree and degree outside the profile.
[W12 formal handoff](../release/formal-handoffs/GL-W12-A01/taylor-bound-handoff.json)

### Event risk and realized intervals

```sh
"$LAKE" build +GeoLean.EventBounds GeoLean GeoLeanExamples
python3 tools/replay_scientific_methods.py --lake "$LAKE" --output /path/to/new/method-report.json
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/CoverageAndRealizedReport.lean
```

The retained method corpus checks the archived two-event union and the
single-event duplicate-bound control. It confirms the active assumptions
and refuses inconsistent risk metadata. The kernel fixture proves that the
checked interval `[3/4, 5/4]` misses the mean `1/4` on a draw of probability
`1/4`. The handoff pins the exact original packet, compiled objects,
reproduced upstream records and five expected Lean type errors.
[W13 formal handoff](../release/formal-handoffs/GL-W13/event-risk-handoff.json)

## Registered affine posterior

From a GeoLean checkout with the pinned Lake dependencies, replay the
affine controlled-study fixture with the original observation corpus and
the registered FEM development inputs.

```sh
python3 tools/replay_e2e_registered_posterior.py --lake "$LAKE" \
  --destination /path/to/new/registered-posterior-replay
```

The command checks the original model and readout attachments against the
same frozen protocol used for the fitted count factors. It proves each
continuous age mode lies within the published trace and has a nonnegative
likelihood after accounting for the trajectory error. The proof encloses
the positive common normalizer and each history and mode probability.
A matrix exponential supplies a real solution of the registered
differential equations at the recorded initial state. The development
report records the originals, compiled proof modules and named axioms.
SciCert candidate binding and independent host approval have their own
handoff tasks.

## Registered shared ages

From the pinned Lake checkout, replay the
[archived shared-age alignment](../tests/fixtures/e2e_shared_age/alignment.json)
with the original chronology and affine readouts.

```sh
python3 tools/replay_e2e_shared_age_registration.py --lake "$LAKE" \
  --destination /path/to/new/shared-age-registration-replay
```

Lean reconstructs the three shared-age groups, the two equal history
prior weights and the four closed cells covering the continuum FEM
interval. The control checks reject a substituted readout digest and
the historical protocol's missing alignment attachment.
`RegisteredAgeDeclaration.originalCalibrationReadingsSharedShift`
checks that the 950 BP atom reaches the registered calibration times
`1/8` and `3/8`, that the entire joint law has a time gap of `1/4`,
and that shifting only the second time by `1/1600` has zero mass.
The attached candidate protocol, per-cell trajectories and published
shared-age posterior belong to the candidate-bound replay.

For the fit section of the inverse publication, use
`SharedAgeFitPublication.readOriginalGroups` to rebuild the age roster
from the declared sources. Pass the registered FEM bounds, the coarse
age sets, every cell trajectory, and the inner age choices for each
registered history to `SharedAgeFitPublication.replay`. The proof root
`original_registered_fit_publication` binds these checks to the original
documents and the upstream FEM and base trajectory proof. It establishes
coverage at the same FEM quantity and a compatible trajectory for each
reported witness.

The two-history development control uses an exactly zero continuum
functional. It proves one history fits and the other is excluded.

For the fitted posterior, use the same context and report with
`SharedAgePosteriorPublication.replay`. Supply the original fossil count
terms and checked bands, together with each history's inner age lists in
registered cell order. The checker reuses the fit's cell trajectories.
For each cell it multiplies the fitted readout likelihood by the fitted
count product and applies the registered prior weights. It encloses the
normalizer across all cells and checks probability bands only when the
normalizer lower bound is positive. The proof root
`original_registered_posterior` binds the result to the original FEM,
trajectory, chronology and fossil records. Both histories use the same
continuum quantity.

For the ordering section, pass the same fitted inputs to
`SharedAgeOrderingPublication.replay`. Group indices refer to the full
original roster. The inner age lists follow fit and calibration order.
The checker verifies younger, same-age, and older events and each
registered signed BP lag window. It combines the conditional history
bands with the first fitted history's weight in each fixed continuum
cell. Lag-conditioned updates require a strictly positive event lower
bound. The proof root `original_registered_ordering` binds these results
to the original records.

Use `SharedAgeDifferencePublication.replay` for the signed
first-minus-second BP age differences. The checker reuses the fit's
outward age sets to verify each retained history and cell's exact age
extrema and signed interval. It checks that the published union encloses
each interval. For every reported ordering witness, supply its complete
age assignment on the declared original trajectory. The proof root
`original_registered_differences` binds the outer intervals and the
published witnesses to the same physical continuum quantity.

Use `SharedAgeInversePublication.replayBytes` to check all four sections
of the same inverse report. Supply the original report bytes, wire
limits, registered context, custody pins, exact candidate and cell
trajectories, fitted count terms and inner ages. The ordering check
reuses the verified posterior cells. The signed difference check
reuses the verified fit. `original_registered_inverse` takes the
matching source binding and observation checks and proves all four
results for one physical continuum output.

Use `SharedAgeInverseInputs.replay` to obtain those checks from the
submitted documents. Supply the measured custody pins, wire limits,
coarse and cell age witnesses, requested FEM bounds, and the observation
publication. The verifier reconstructs the FEM packet and trajectory
enclosures, original age groups and count terms, and indexes the
original history documents by the declared roster and continuum
partition. It checks that the fitted count keys exclude confirmation
terms before passing the result to the combined inverse replay.

For a candidate, run the verifier with the original publication inventory,
the original request and both host-selected digests, and the approved
[proof environment](#export-and-restore). The inventory is
`scicert-e2e-shared-age-original-inputs/1`. Its fields are `format`,
`proof_request_sha256`, `exact_discrete_output`, `files` and `histories`.
The numerical witness `exact_discrete_output` uses a reduced rational string.
The exact file roles are listed in
[`shared_age_inverse_native.py`](../geolean/core/shared_age_inverse_native.py).
Each file has a relative `path` and `sha256`. Each entry in `histories` has a
`history_id`, a `trajectory` file and an ordered list of `cells` files.
Use the registered protocol order for the histories and increasing continuum
cell order within each history. A trajectory role may refer to a file already
published under another role when the original bytes are identical.

```sh
python3 tools/replay_e2e_inverse_inputs.py \
  --inventory /path/to/geolean-original-inputs.json --inventory-sha256 "$INVENTORY_SHA256" \
  --proof-request /path/to/PROOF-REQUEST-E2E-INVERSE-UQ.shared-study.json \
  --forward-inventory /path/to/forward-original-inputs.json \
  --forward-inventory-sha256 "$FORWARD_INVENTORY_SHA256" \
  --request-sha256 "$PROOF_REQUEST_SHA256" --bundle /path/to/environment \
  --expected "$ENVIRONMENT_SHA256" --destination /path/to/new/inverse-replay
```

The request check compares its model, target, theorem and wire versions to
the inverse proof profile. It checks every declared publication path,
available original digest and byte count, and the registered order of the
histories and their cell files. The digest-only route is available for
local development. The forward selector verifies the linked forward
request and matches both copies of the original execution protocol, FEM
report, separate FEM request and forcing registration byte for byte. The
replay receipt retains the forward inventory and four source digests.
Shared-study qualification also uses the upstream proof handoffs.

The driver measures each original file, checks the protocol, FEM packet,
identification and posterior identities, and reads the age witnesses
from the original identification publication. Lean checks the submitted
report and derives `SharedAgeCandidateInput.certified` from the exact
replay. A successful run retains the per-input Lean source, object, named
axiom audits and measured input digests. Qualification in SciCert consumes
the result with the matching installed candidate and its host policy.

The archived input-resolution run registers the existing forcing and
alignment in a development copy of the protocol. Its trajectory copies
exercise the history document and cell roster. Candidate qualification
requires the published inverse report and its own history and cell
trajectories.

```sh
python3 tools/replay_e2e_inverse_inputs.py --lake "$LAKE" \
  --destination /path/to/new/inverse-input-resolution
```

```sh
"$LAKE" build +GeoLean.Dynamics.SharedAgeInverseInputs
"$LAKE" env lean -j 1 --tstack=65536 tests/lean/accept/RegisteredSharedAge.lean
```
