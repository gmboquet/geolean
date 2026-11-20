# SciCert work-plan execution review

Reviewed on 19 November 2026 against implementation `1981eea2` and the
revised planning ledger in this checkout. The acceptance graph resolves all 55
work items. The largest risk is at the point where their results must work
together. Several components pass their own checks, yet their current callers
cannot consume the combined evidence required for release. The following
deliveries can proceed under the existing work-package assignments.

## 1. Make the final decision executable on a real candidate

| Finding | Owner, implementation decision and exit test |
| --- | --- |
| The 17 registered host adapters declare support for 36 of 177 named checks. That leaves 141 outside their declared scope. The 36 are an upper bound on what those adapters can report. W01–W37 also have acceptance text without named predicates. | PP02 maintains the dispatch, each scientific steward supplies the predicates, and PP10 reconciles the results. Enumerate each row's acceptance text, required outputs, predicate, validator, positive input, independent reference and expected failure. Require a nonempty evidence derivation for each legacy row. For grouped results such as W50-A01–A04 and W51-A01–A04, independently withhold one required premise at a time and check the per-predicate outcome. [Declared scopes](../../scicert/evidence/semantic_validators.py) · [Ledger](../../release/work-items.json) |
| The W55-A02 validator caps its input at 32 artifacts and 1 MiB per document. The full ledger already exceeds the byte cap. The existing 36-cell pilot fixture supplies 159 input artifacts before adding its result. The project evaluator passes the row's artifact mapping to both consumers. Increasing the ledger byte limit alone still leaves the two consumers incompatible. | PP10 builds one W55 evidence manifest with a separate bounded input set for each predicate. Bind the original bytes, predicate ID, selected validator, candidate and dependencies for each set. Retain the complete manifest in the authenticated release decision. First recover the 44 W55-A02 tests. Then exercise the real project evaluator with the full ledger, the complete engineering pilot fixture and the A02 control together. Both must reach their intended scoped verdicts. Missing or misassigned inputs must identify the affected predicate. Independent real-input positives for all nine cases still gate qualification. [A02 limits](../../scicert/evidence/final_acceptance_semantic.py) · [Pilot fixture](../../tests/test_pilot_semantic_acceptance.py) · [Project evaluator](../../scicert/evidence/final_acceptance.py) |
| The retained wheel exposes `scicert`, `scicert-language` and `scicert-pilot-release`. The project-acceptance command lives under checkout `tools/`. Its CLI accepts trust and runtime inputs, while the RSI replay uses an additional host-owned `RSIStageInputs` object. The CLI has no binding for that object. The RSI stage verdict itself keeps W55-RSI01 open. | PP10 packages the project decision, PP08 supplies a loader for host-selected campaign, checkpoint, original observations and trust inputs, and PP09 exercises the installed interface. Define how missing host inputs, complete stage replay and the separately qualified RSI predicate appear in the result. From installed wheel and sdist in a directory outside the checkout, replay the same original evidence, compare the stage and decision digests, and exercise complete, incomplete and invalid outcomes. Keep the scoped pilot-release command available for its existing callers. [Package entry points](../../pyproject.toml) · [Project CLI](../../tools/check_project_acceptance.py) · [RSI inputs and outcomes](../../scicert/evidence/rsi_acceptance.py) |

The release rehearsal has two distinct exits. First demonstrate that the full
candidate ledger, all evidence families and both reports can travel through the
installed command, with the correct blockers for missing qualifications.
Reserve a positive release decision for a candidate with all required evidence
and authenticated authorization. Keep the qualification ledger proposed in the
handoff tied to the immutable planning baseline and replay each discharge before
the terminal reports are written. [Decision sequence](../implementation-plan.md#from-these-deliveries-to-final-acceptance)

## 2. Reconcile outputs, commands and ownership

Before this pass, 178 distinct planned output names had no matching path and
13 more resolved to directories. W55 treats each nonterminal planned output
as a required file. Some missing names described genuine future deliveries.
Others referred to working code under its pre-packaging name. This pass
corrected 33 unambiguous legacy file paths. Examples include W01's packaged
schema and registry, W08's array/CSR implementation and W14's public API.
The revised ledger has **334 distinct output names**. Of those, 176 resolve
to files, 13 to directories, and 145 are absent. Thirty names explicitly
denote directories, including 17 future ones. File counts measure the
availability of building blocks. [Work ledger](../../release/work-items.json) · [Artifact reader](../../scicert/evidence/final_acceptance.py)

PP10 and each row's steward must resolve the remaining names before freezing a
candidate qualification ledger. For a relocated output, record the matching
implementation and its verification against the original obligation. For a
genuinely missing deliverable, use its existing owner and acceptance test.
For a directory, produce a deterministic manifest of the required relative
files, sizes and digests. The verifier must resolve and check the members and
the required semantic roots. For example, W21 needs its installed SPD/mean
fixture and replay from that fixture. An empty directory listing supplies
neither. Keep the terminal-report exception limited to the two outputs named in
the completion contract. Exit when every required output has an unambiguous
representation and a clean-host replay detects a missing member.

The W05/W11 commands now pass all four inputs required by the Lean
administration tool. W06/W09/W10/W12 use the host-selected compiler and
require its environment configuration. W25 now has runnable host FEM source
and family regressions. Its wider B01/W42 reliability and native-proof gates
remain open. Eleven existing implementation and test paths used by the next
deliveries had no package or task reservation. Each now has one writer under
PP02, PP08, PP09 or PP10. [Environment setup](../development.md#lean-and-host-configuration) · [Dispatch manifest](../../release/parallel-work-packages.json)

## 3. Close the scientific demonstration on one source candidate

Running the documented source preview with the original protocol and a fresh
output directory on this checkout returned exit 1. **Four stages completed,
ten failed and two were missing.** Raw ingestion reported
`INPUT_SOURCE_IDENTITY` on the harness source. Dependent failures include a
missing producer input. The source harness always returns 1 and withholds
demonstration authority. The earlier installed 16-stage run remains evidence
for its own candidate. [Source harness](../../examples/e2e_geoscience/run.py) · [Retained installed replay](../../release/e2e-geoscience/2026-11-14-1f70f29f-model-target-installed-replay.json)

1. PP10 pins a clean commit and the original frozen protocol. PP09 runs the
   installed replay driver with a new output directory, pinned offline
   wheelhouse, build interpreter and independently approved Lean environment.
   The driver binds an execution copy to the original protocol. Verify both
   protocol digests and raw-ingestion success before triaging later stages.
   Keep the source mismatch visible on the original preview. [Installed driver](../../tools/replay_e2e_installed.py)
2. PP03–PP07 reconstruct the diffusion output, slow and fast reservoir targets
   and history probability from the same declared draw and model. Bind
   chronology, fossil likelihood, prior, normalizer, numerical error and
   observation support to each applicable target. PP05 derives the sample size
   and simultaneous risk allocation from the frozen width and failure budget
   before confirmation. Retain all attempted draws and their partition
   membership. Independently recover the 576/768 historical discrepancies
   and identify the actual source of variation in each replacement target.
   The existing target-specific seeded campaigns do not establish a common
   joint law. [Coupled assessment](../../examples/e2e_geoscience/coupled_assessment/README.md) · [Frozen demonstration contract](../../contracts/e2e-demonstration.json)
3. PP02 composes all eight named native branches and checks that their edges
   carry the same model, observations, law and target. PP10 exercises a
   model-conditional positive and the real-data negative control. PP09 repeats
   the run on an independent host. The installed demonstration decision must
   consume these results, all 16 stage records and independent review, and
   report the missing prerequisite whenever a required branch is absent.
   The first field-use decision additionally requires an adopted real protocol.

### Scientific claims to check at each handoff

The seven mandatory profiles have different success conditions. Use the
following comparison when selecting an implementation handoff for the controlled
study or a field claim. Each owner should record the actual input, mathematical
target, independent reference, adverse result and unresolved premise. Several
older aggregate method reports explicitly record `kernel_audit=NOT_EXECUTED`.
Later scoped proofs can contribute once their source and target identities
match the selected study. [Required profiles](../../contracts/project-completion.json)

| Profile and owner | Existing basis | Decisive test for the broader claim |
| --- | --- | --- |
| P01 · W38–W40/W48 | Original-byte source/request binding, concrete record compilation and a typed proof graph. | Follow the independently requested claim from its source span through emitted IR, runtime observations and the selected report root. Changing units, population or observation identity must change the binding even when the final scalar happens to agree. [Source correspondence](../../release/source-correspondence-qualification.json) |
| P02 · W41 | Exact-rational residuals, stability witnesses and quantity-of-interest bounds. | Recompute the residual against the original operator for a nontrivial candidate. Account for every arithmetic and approximation channel claimed by the actual producer. Test whether an independently computed error falls inside a useful bound. [Solver scope](../../release/general-solver-qualification.json) |
| P03 · W42 | Coercive diffusion, 2D/3D simplex geometry, P1 assembly and scoped energy results. | From original mesh, coefficients, boundary data and submitted field, obtain a computable bound against the weak solution without supplying that solution. Recheck an admissible refinement and a case with an invalid boundary or material witness. [FEM scope](../../release/general-fem-qualification.json) |
| P04 · W43 | Source-bound time stages, stability, accumulated defects and small-gain coupling. | Propagate the upstream numerical error through the receiving model's actual time interval and interface. Verify event coverage and amplification, including a case where the stability witness cannot establish the requested horizon. [Dynamics scope](../../release/dynamics-qualification.json) |
| P05 · W44 | Separate contracts for bounded IID, sequential, dependent, conformal and rare-event claims. | Match the study's sampling unit, law, stopping rule, selection and shared risk to the theorem being used. For the four-target study, independently check the simultaneous decision under its actual procedure. Qualify the other required families on their own reference cases. [Statistical scope](../../release/general-statistics-qualification.json) |
| P06 · W45 | Forward propagation, continuous posterior and global-bound interfaces, with scoped original-byte proof routes. | Check non-finite forward-law integration, the prior/likelihood/normalizer and its integration error, and a continuous-domain global bound. Within identification, verify that the posterior and competing histories refer to the actual upstream data. [Uncertainty scope](../../release/uq-qualification.json) |
| P07 · W46/W47 | Measurement operators, calibration, missing or censored observations, held-out partitions and compatible-world reasoning. | Compare an adopted intended-use endpoint to independent observations with their uncertainty. Preserve a nonunique conclusion when two worlds fit the evidence. Test transport to a changed regime with the required independent premise. [Validation scope](../../release/validation-method-qualification.json) · [Transport scope](../../release/scientific-transport-qualification.json) |

## 4. Distinguish portfolio inventory from delivered scientific capability

| Contracted work | Readiness observed on this checkout | Next acceptance evidence |
| --- | --- | --- |
| Nine pilot branches, 36 required regime cells and seven links between pilots | The installed portfolio covers 14 retrospective cases. None of the nine planned support charters, nine fresh-input protocols or nine delivery runners exists at its contracted path. | The case DATA owner adopts the target, independent unit, holdout custody, uncertainty, useful width and decision rule before confirmation. PRODUCER retains actual changed-input outputs. DELIVERY supplies a fresh independent-user positive, a scientifically wrong candidate and a reference. Score each regime with its adopted protocol. For each link, carry a changed upstream result into a measured downstream consequence and retain the shared uncertainty. [Pilot contracts](../../contracts/pilot-support.json) · [Retrospective results](../../examples/pilots/README.md) |
| 100 Earth language encodings, 161 components and 63 subtests | Zero of the 100 contracted `study.sci` paths exists. Archives and examples elsewhere have useful component evidence. | PP10 starts with an adopted case, then delivers the remaining shards independently. Each binds the task revision, component/subtest meanings, source, verified compilation, reference execution, adverse cases and domain decision. Reuse existing programs after validating the correspondence. [Earth inventory](../../specification/scientific-language-earth-coverage.json) |
| Real astronomy, biology and chemistry cases, pure-math control and 18 submission routes | None of the four contracted cross-science source directories or 18 route source directories exists. Some methods and examples already exist elsewhere. | Deliver one adopted study through native, external-workflow and supplied-result routes first. Compare evidence scope and conclusions against the independent reference. Continue the remaining routes, domain studies and mechanism/interaction controls with their assigned owners. [Cross-science cases](../../specification/scientific-language-cross-science.json) · [Submission routes](../../specification/scientific-solution-coverage.json) |

**Flooding illustrates how to fill one matrix row.** The retained two-gauge
hindcast has 104,602 eligible hourly comparisons and zero observed bankfull
exceedances. It can exercise no-flood behavior. It supplies zero positive
events for estimating bankfull detection. The flooding DATA owner should freeze
issue-time inputs and thresholds on a separately adopted cohort covering whole
storms and catchments. Retain both flood and no-flood events, report the
effective number of independent events, and score depth, extent, arrival and
hydrograph only where the corresponding observations exist. Pass the row when
its adopted event support, calibration and uncertainty criteria are met.
An exploratory half-bankfull score belongs to its own endpoint. [Flooding evidence](../../examples/pilots/flooding/README.md)

PP10 must version the crosswalk between the frozen SciCert corpus and the
Earth programme. At Earth commit `c4020c024`, the discovery plan records 103
top-level problems, 100 retained IDs, 14 nested legacy subproblems and three
additional IDs. For example, the SciCert GC031 language row describes geometry
and gravity. Earth retains its older scope under GC023 and separately records
a GC031 ecological-coexistence revision. Use separate columns for original
claim/parent, active claim/revision, exact meaning, transferred evidence and
domain adoption. A new ID or changed scientific claim goes through the
existing scope-change process before it can alter W55. The December delivery
calendar and the full-product scope each have their own acceptance owner.
[December handoffs](../completion-plan.md#earth-challenge-december-delivery)

## 5. Recover a reproducible release checkout

The inventory check returned exit 1 on the reviewed tree. It found 17,940
invalid symlinks, 124 file-digest mismatches and a path cohort differing from
the manifest. The count includes planning edits in this workspace. The
specification checker evaluated 280 predicates before it stopped during
checkpoint enumeration. Of those, 39 had already failed, including current
checker/registry identity, audited Lean source correspondence, clean wheel
builds and scientific replay. At the PP04 quadratic-midpoint Mathlib view,
the `Basic.ilean.hash` link resolves into an absent
`build/seeded-environment-bundle` target. There is no completed current
specification result from that run. [Specification checks](../../tools/check_specification.py) · [Inventory check](../../tools/verify_checkpoint.py) · [Checkpoint enumeration](../../tools/render_specification.py)

PP09 identifies the measured environment behind the affected PP04/PP09 views
and restores the original targets by their recorded identities where available.
PP10 reconciles tracked, retained and generated files, including the historical
runtime cohort. If an original cannot be recovered, record the affected
historical claim and produce a separately identified replacement replay. In
parallel, PP02/PP09/PP10 reproduce the failed semantic, proof and distribution
checks against their own pinned inputs and nominate replacement candidate
evidence for each stale result. Test
from another checkout path so absolute links into a developer's build tree
cannot supply release dependencies. Only after reconciliation, generate the
candidate inventory, run the full specification and inventory checks to
completion, and retain their reports alongside clean installed native replay.

## Verification boundary

To refresh the two counts used for release triage, run this from the repository
root. Review each unmatched check against the source and its scientific owner
before changing a status.

```sh
.venv/bin/python - <<'PY'
from collections import Counter
import json
from pathlib import Path
from scicert.evidence.semantic_validators import SEMANTIC_VALIDATOR_SCOPE

rows = json.loads(Path("release/work-items.json").read_bytes())
required = {c["id"] for row in rows for c in row.get("acceptance_checks", [])}
declared = set().union(*SEMANTIC_VALIDATOR_SCOPE.values())
paths = {Path(name) for row in rows for name in row["planned_outputs"]}
print("Named checks outside declared validator scope", sorted(required - declared))
print("Distinct planned outputs", Counter(
    "file" if path.is_file() else "directory" if path.is_dir() else "absent"
    for path in paths
))
PY
```

The review compared the canonical rows and planned paths, host validator
scopes, package/task reservations, actual wheel contents, source-preview
result, retained pilot receipts and the pinned Earth plan. The focused host
run used the RSI acceptance, semantic validator, project CLI, E2E planning,
FEM source and FEM family suites. All 140 tests passed. A separate run across
source correspondence, scientific composition, solver, FEM, dynamics,
bounded-IID, UQ, validation and transport passed 271 host tests. All 12 UQ
cases skipped in that run subsequently passed on this host using the Lean
environment and independently recorded manifest digest from the
[record-module handoff](../../release/parallel-runs/PP02/2026-11-17-public-record-modules/handoff.json).
That run included original-byte forward, posterior and robust-bound replay.
`make plan` passed all 511 tests. All 44 W55-A02 tests failed at the artifact
limit. The source-preview, specification and inventory findings above have
separate exit tests. Full-suite and second-host qualification remain open.

## Developer walkthrough

The [implementation plan](../implementation-plan.md) is the starting point for a developer or an agent.
The README, the ten package documents and both resumption records point to it.
The completion contract and the work ledger supply the acceptance requirements.

| Check on the reviewed checkout | Observed result |
| --- | --- |
| Install the project in a new Python environment with the locked dependencies. | Installation succeeded. All 96 reference execution and compiler tests passed. |
| Resolve the ledger and task assignments. | All 55 rows have a package. The ten packages cover 52 tasks. Every package's starting test files exist. |
| Run all package starting suites without the optional proof environment. | The 25 distinct test files produced 794 passes. Eighteen native cases skipped with a host configuration message. |
| Compare the three original loop programs through both execution paths. | All three pairs of receipts matched their recorded references. Native preparation reported the three diagnostics in the package procedure. |
| Run the first repair against the real ledger. | All 44 W55-A02 tests failed at the artifact limit. The checkout ledger measured 1,094,078 bytes. |
| Run the command and pilot validator tests. | All 63 tests passed. The checkout command returned 1 for incomplete evidence and 2 for invalid input. Both reports agreed. |
| Read the implementation instructions. | Local file and heading links resolved. The new procedural sentences passed the 20-word length check with command blocks excluded. |

The language review used the procedural rules and selected dictionary entries from ASD-STE100 Issue 9.
The review covered the implementation instructions. Full dictionary conformity has no independent assessment. [ASD-STE100 Issue 9](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf)
