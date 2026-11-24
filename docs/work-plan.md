# GeoLean work plan

Use this plan to assign GeoLean's Lean definitions and proofs, verifier-owned
reconstruction, proof library and runtime, formal replay, and axiom evidence.
Use the [SciCert work plan](../../scicert/docs/implementation-tasks.md) to assign
public contracts and adapters, scientific and field execution, actual
provenance and statistical procedures, independent system review, and release
decisions. GeoLean's pinned SciCert references supply shared requirements.
Each active GeoLean assignment appears in this register with an owner and
editable GeoLean source. The [execution procedure](work-plan/execution.md#responsibility-boundary)
identifies the artifacts each owner supplies to SciCert.

The [handoff manifest](../provenance/scicert-formal-task-handoffs.json)
assigns each cross-repository formal artifact one GeoLean producer, names its
SciCert consumers and lists SciCert request prerequisites where applicable.
The manifest follows the formal responsibilities in
the [pinned SciCert planning baseline](../provenance/scicert-plan/README.md)
at `70bedd863f9854d7c922280b2efc7a35a4ca5fca`. Shared W/check IDs identify
requirements and consumer acceptance. Executable GeoLean task IDs start
with `GL-`.

## Assign a task

Run these commands from the GeoLean root.

```sh
python3 tools/work_plan.py list GL-W39-LANG03
python3 tools/work_plan.py show GL-W39-LANG03-CHANGE-01
python3 tools/work_plan.py show GL-E2E-INVERSE-UQ-REPLAY-POSITIVE
python3 tools/work_plan.py show GL-E2E-INVERSE-UQ-BIND-REQUEST
python3 tools/work_plan.py list GL-PILOT-FLOODING-R03
python3 tools/work_plan.py check
python3 tools/work_plan.py check --scicert-root ../scicert
```

The paired check reads both registers, compares their handoff manifests and
checks the combined dependency graph. It verifies unique task IDs and
prerequisite order, including the exact SciCert request for each binding,
the required original-input publication for every request, the exact
GeoLean handoff and SciCert inputs for each intake, and the intake required
by every listed SciCert acceptance scenario.

The register contains 154 formal outputs with 1,440 ordered tasks. Each row
assigns one operation, owner, prerequisites, instructions and exit evidence.
Estimate 15–25 minutes of active work. If an edit exposes another proof
subgoal, record its exact file, command and expected result and assign a
numbered continuation. For example, `GL-W39-LANG03-CHANGE-02` consumes
`GL-W39-LANG03-CHANGE-01`. Use a separate continuation to collect a long job's
results. A readiness or audit task requires all applicable continuations.

| Start with | Deliverable |
| --- | --- |
| `GL-KERNEL-POLICY-SCOPE` and `GL-LIBRARY-LEASE-SCOPE` | Verifier-owned compiler invocation, axiom policy and identity-bound replay/cache policy. |
| `GL-ENV-LINUX-SCOPE` and `GL-ENV-MACOS-SCOPE` | Standalone compiler/import bundles and approved same-platform restore and fixture evidence. |
| `GL-W39-LANG03-SCOPE` | Exact source, typed IR, trace and translation-proof obligation for the selected compiler case. |
| `GL-E2E-SOLVER-FEM-SCOPE` and the seven other formal branches | Proofs and named axioms for the source-bound controlled study before system composition. |
| `GL-PILOT-FLOODING-R03-SCOPE` and each ready regime/link | Proof for the selected exact model, target and coupling obligation under recorded conditions. |

Follow the [formal work packages](work-plan/packages.md), [execution steps](work-plan/execution.md),
[proof obligations by pilot](work-plan/pilots.md), [formal track order](work-plan/tracks.md),
and [handoff index](work-plan/acceptance-index.md).

## Handoff and consumption

Each artifact ID `GL-<name>` is produced by `GL-<name>-HANDOFF` and
consumed by SciCert's `GEOLEAN-IN-<name>`. Record the exact GeoLean commit,
formal input/claim and proposition, remaining premises, source and object
identities, approved compiler and import environment, named axiom results,
fixture command and actual outcome. SciCert's installed candidate supplies
the actual request and checks the consumed proof and scientific scope
against its own inputs.

| GeoLean stage | Dependency and exit evidence |
| --- | --- |
| `GL-<name>-REPLAY-POSITIVE` | Complete `-READY` and `-FIXTURE-POSITIVE` and use the listed upstream `-AUDIT` records. Build and replay against pinned inputs. Record the named declarations, exact input identities and outcome. |
| `GL-<name>-AUDIT` | Use both fixture replays. Record the proof statement or proof-runtime behavior, named axiom results, and remaining premises. |
| `GL-<name>-BIND-REQUEST` | For candidate-specific artifacts, use the local audit, matching upstream `-HANDOFF` records, SciCert's proof request and its original-input publication. Replay the published originals and record candidate and dependency identities. |
| `GL-<name>-HANDOFF` | Publish the audited formal result and completed request binding when applicable. For artifacts without a separate binding task, verify scope and candidate compatibility with upstream handoffs here. |

The 54 `GL-*-BIND-REQUEST` tasks consume named `PROOF-REQUEST-*` records
from SciCert, their original-input publications and the associated GeoLean
audits. For example, `GL-W39-LANG03-BIND-REQUEST` uses
`PROOF-REQUEST-W39-LANG03`, `W39-LANG03-PUBLISH-INPUTS` and
`GL-W39-LANG03-AUDIT`. It establishes the candidate match needed by
`GL-W39-LANG03-HANDOFF`. SciCert's `GEOLEAN-IN-W39-LANG03` then consumes
the handoff, exact request and original publication after its
`IMPLEMENTATION-READY` gate.

The controlled-study bindings consume `E2E-*-PUBLISH-INPUTS`. A pilot
regime binding consumes `PILOT-*-Rnn-WITNESS`, and a transfer binding
consumes `L-*-INPUTS` for the endpoints selected by SciCert. Use the exact
publication ID printed by `show` and check each original file against its
declared role and digest before candidate replay.

Scope, implementation and standalone fixture work can use the pinned
contracts before candidate requests arrive. Use the exact upstream audit
or handoff printed by `show` for that stage. Use the
[responsibility boundary](work-plan/execution.md#responsibility-boundary)
to assign delivery and validation for the same evidence. If a required
original input or adoption record is pending, record the exact missing item
and its owner in the binding task. Complete any original-input replay in a
numbered continuation before closing the candidate handoff. Use the existing
wire formats for actual proof and consumer records.

### Controlled inverse-study replay

| GeoLean assignment | Prerequisites and exit evidence |
| --- | --- |
| `GL-E2E-INVERSE-UQ-CHANGE-01` | Use `GL-E2E-INVERSE-UQ-SCOPE` and the request's declared file roles. Extend the owned replay driver in [replay_e2e_inverse_inputs.py](../tools/replay_e2e_inverse_inputs.py) to read a published candidate inventory and pass the original files and measured pins to the resolver. The development controls check this ingress and prove refusal of a false FEM witness. Candidate performance and positive replay remain open. |
| `GL-E2E-INVERSE-UQ-CHANGE-02` | Use `GL-E2E-INVERSE-UQ-CHANGE-01` and the original prepared PP06 request. Measure the request with its independent digest and compare its declared proof scope, file roles, published paths and history and cell order. Check any pinned original lengths and digests. Exercise the exact request and changed originals before candidate execution. [Request ingress record](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-request-ingress.json) |
| `GL-E2E-INVERSE-UQ-CHANGE-03` | Use `GL-E2E-INVERSE-UQ-CHANGE-02` and the forward inventory contract from `E2E-FORWARD-UQ-PUBLISH-INPUTS`. Select the original forward inventory by its independent digest, confirm the linked forward request, and compare the raw protocol, numerical report, separate FEM request and forcing registration against the inverse originals. Verify the common exact FEM functional and refuse a cross-study substitution. |
| `GL-E2E-INVERSE-UQ-REPLAY-POSITIVE` and `GL-E2E-INVERSE-UQ-REPLAY-NEGATIVE` | Use the ready proof implementation and the coupled-dynamics, fossil-likelihood and W45-A02 audits. Replay a standalone fixture and a changed fixture input. Record exact proof targets and observed outcomes. |
| `GL-E2E-INVERSE-UQ-AUDIT` | Use both scoped replays. Record the named axioms, selected runtime and import/object identities, theorem statement and premises. |
| `GL-E2E-INVERSE-UQ-BIND-REQUEST` | Use the audit, the coupled-dynamics, fossil-likelihood and W45-A02 handoffs, and SciCert's `PROOF-REQUEST-E2E-INVERSE-UQ` and `E2E-INVERSE-UQ-PUBLISH-INPUTS`. Match the original file digests and artifact roles to the request. Use the [candidate replay command](proof-environment.md#registered-shared-ages) and audit `SharedAgeCandidateInput.certified` and `replay_sound`. Record a separate continuation for any remaining scoped replay. |
| `GL-E2E-INVERSE-UQ-HANDOFF` | Use the completed candidate binding and audit. Supply the verified input/report identities, proof statement and residual premises to `GEOLEAN-IN-E2E-INVERSE-UQ`. |

## Starting evidence

The standalone extraction `24e36b4` compiled 40 core/example modules with
local pinned Lean objects. It passed 37 Python tests, 19 proof fixtures and
74 named axiom audits. Fresh Lake setup and independent host replay remain
scheduled under the GeoLean environment tasks. The
[research import list](../lean/GeoLean/Research.lean) preserves research
modules with inherited elaboration errors. Prioritize repairs by exact
formal consumers and preserve original theorem statements and provenance.

## Retained execution records

- `GL-ENV-LINUX` built the pinned toolchain dependencies and standalone
  libraries on Linux aarch64. It verified a 77,092-entry export, rejected a
  wrong manifest pin and replayed all 19 baseline Lean fixtures after an
  offline restore in a local VM. Independent host approval remains open.
  [Linux restore record](../release/formal-handoffs/GL-ENV-LINUX/local-aarch64-restore.json)
- `GL-ENV-MACOS` restored the historically approved 48,892-entry Darwin
  arm64 environment and replayed three original program proofs in that
  restored copy. Approval of a new standalone release environment remains
  open.
  [macOS restore record](../release/formal-handoffs/GL-ENV-MACOS/historical-bundle-restore.json)
- `GL-ENV-MACOS-CHANGE-02` makes the standard GeoLean check command
  build the trajectory readout and registered posterior audit imports.
  With those two objects absent initially, the command rebuilt them and
  passed the complete standalone suite.
  [Standalone audit build evidence](../release/formal-handoffs/GL-ENV-MACOS/standalone-audit-build.json)
- `GL-ENV-MACOS-CHANGE-03` exports the current GeoLean Lean source and
  dependency lock with the historical compiler and compiled dependencies.
  The Darwin arm64 manifest inventories all files and identifies the license
  material. `GL-ENV-MACOS-CHANGE-04` restored the exact export locally,
  refused a wrong manifest pin, and replayed three accepted and two
  adverse owned kernel cases. Independent approval remains open.
  [Current export evidence](../release/formal-handoffs/GL-ENV-MACOS/current-dependency-export.json)
- `GL-KERNEL-POLICY-SCOPE` selects method source and object identity for
  each verifier-owned compiler invocation. `GL-KERNEL-POLICY-CHANGE-01`
  pins the source before invocation, checks it on return, and publishes a
  fresh regular compiler object from private staging. The tests cover
  success, missing and symlinked outputs, and changed source. Deployment
  isolation and platform capacity remain open.
  [Compiler custody evidence](../release/formal-handoffs/GL-KERNEL-POLICY/local-compiler-output.json)
- `GL-KERNEL-POLICY-AUDIT` records fresh proofs for three retained programs
  and kernel refusal of changed source and a false execution result. It
  ties the named axiom reports and proof objects to the pinned compiler
  and local environment. The inspected run also confirms reuse of the
  verified method library with a fresh proof for each accepted input.
- `GL-LIBRARY-LEASE` exercised a locally selected library export, verified
  import and reuse with fresh input proofs, and rejected a wrong pin and a
  substituted compiled object. The record identifies the exact approval
  scope and the remaining release-specific work.
  [macOS library record](../release/formal-handoffs/GL-LIBRARY-LEASE/macos-cohort-fixture.json)
- `GL-W39-LANG03` compiled fresh input proofs for three fixed original
  programs and rejected changed source and a false execution result. Bind
  this result to the installed SciCert candidate before using it for system
  qualification.
  [Bounded-iteration replay record](../release/formal-handoffs/GL-W39-LANG03/macos-bounded-iteration.json)
- `GL-W39-A04` kernel-checks the archived composed solver and bounded-IID
  proof program and its exact root request. Replay checks the full typed
  inventory, binds source and object hashes, and preserves the selected
  assumptions. Controls cover an invalid unused node, a changed root
  selector, dropped assumptions, and a stale digest preimage.
  [Local proof-program replay](../release/formal-handoffs/GL-W39-A04/local-proof-program-replay.json)
  · [Replay procedure](proof-environment.md#original-composed-proof-programs)
- `GL-W07-A01` binds the original selected proof's active assumptions to
  the public receipt fields. The reconstructed W07 inputs replay five
  valid cases and reject an incompatible replacement and expanded axiom
  policy. The local checks also reject altered receipt fields and missing,
  conflicting or forbidden named axiom reports. `GL-W07-A01-CHANGE-02`
  proves the complete archived packet's source binding, circular-cut
  selection, and checked conditional premise. It replays all 13 receipt
  cases from that source. Installed validation remains deferred.
  [Assumption receipt replay](../release/formal-handoffs/GL-W07-A01/local-assumption-receipt.json)
  · [Compositional source evidence](../release/formal-handoffs/GL-W07-A01/local-assumption-source.json)
  · [Replay procedure](proof-environment.md#original-assumption-receipts)
- `GL-W07-A01-CHANGE-03` consumes the compositional W07 source artifact.
  It resolves the cut witness, the admitted hypothesis, and both input
  conclusions from the original graph. It reuses the checked conditional
  derivation in `ProofDAG.cut` and audits `circularSound` under the computed
  assumption context. The staged proof avoids reducing the entire verifier
  in one step.
- `GL-W07-A01-CHANGE-04` consumes `GL-W07-A01-CHANGE-03`. It projects the
  conditional context from the resolved assumption witness, computes the
  cut's exact retained singleton, and constructs `checkedCircularReceipt`
  from the archived receipt and selected root. The original-source replay
  audits `circularContextRetained` and `checkedCircularSource`.
  `GL-W07-A01-AUDIT` records the exact signatures, selected compiler and
  imports, receipt outcomes, and measured object preimages.
  `GL-W07-A01-HANDOFF` reuses the W03 graph checker on the same archived
  packet, confirms all seven selected roots, and proves that a confirmed
  graph and its checked receipt use the same decoded packet.
  [W07 formal handoff](../release/formal-handoffs/GL-W07-A01/assumption-receipt-handoff.json)
- `GL-W02-A01` binds the original strict JSON bytes, canonical output, and
  exact digest preimages. Lean replays the pinned canonical values and
  malformed packets. GeoLean's file reader and in-memory codec agree on
  the shared invalid inputs and on the nesting boundary. `GL-W02-A01-AUDIT`
  records the current fixture object, compiler, imports, and exact Lean
  signatures. `GL-W02-A01-HANDOFF` supplies the refreshed, revision-pinned
  formal result to `GEOLEAN-IN-W02-A01`. SciCert intake and installed CLI
  and API replay remain deferred.
  [Canonical source replay](../release/formal-handoffs/GL-W02-A01/local-canonical-source.json)
  · [W02 formal handoff](../release/formal-handoffs/GL-W02-A01/canonical-source-handoff.json)
  · [Replay procedure](proof-environment.md#original-canonical-json-bytes)
- `GL-W03-A01` checks the exact retained graph packets. The confirmed
  root theorem binds whole-inventory object digests and the selected typed
  closure to the original bytes. The order theorem preserves the checked
  dependency schedule, resolved entries, and verdict when object storage
  order changes. `GL-W03-A01-AUDIT` records the exact signatures, fixture
  object, and measured preimages against the pinned W02 audit.
  `GL-W03-A01-HANDOFF` proves the confirmed packet uses the same original
  document as W02 and supplies the replay to `GEOLEAN-IN-W03-A01`.
  Host qualification remains open.
  [Typed graph replay](../release/formal-handoffs/GL-W03-A01/local-confirmed-graph.json)
  · [W03 formal handoff](../release/formal-handoffs/GL-W03-A01/confirmed-graph-handoff.json)
  · [Replay procedure](proof-environment.md#original-typed-object-graphs)
- `GL-W04-A01-SCOPE` selects the legacy 0.2 term wire and its `v1` operator
  registry. `GL-W04-A01-CHANGE-01` proves `decodeTerm_accepts_iff`. The
  original wire value admits a typed term exactly when decoding succeeds
  with the supplied context and a fuel budget greater than its syntax
  height. The module build audits the acceptance and height theorems.
  [Term decoder evidence](../release/formal-handoffs/GL-W04-A01/local-term-decoder.json)
- `GL-W04-A01-CHANGE-02` consumes the acceptance theorem. It proves
  `WireTerm.call_registered` and `decodeTerm_unknown_call`. A decoded call
  uses a registered binary symbol or `if/v1`. The latter theorem rules out
  any other name for every input arity, context, and fuel budget.
- `GL-W04-A01-FIXTURE-POSITIVE` checks exact wire calls for all five
  binary operators and `if/v1`, including resulting dimensions and the
  conditional's observed, calibration, and latent effects.
  [Accepted term fixture](../tests/lean/accept/TermWireRegistry.lean)
- `GL-W04-A01-FIXTURE-NEGATIVE` checks unknown and version-mismatched
  symbols, a missing binder, unequal dimensions, insufficient fuel, and a
  denied latent effect retained in either unused conditional branch.
  [Term refusal fixture](../tests/lean/accept/TermWireRefusals.lean)
- `GL-W04-A01-CHANGE-03` builds on the term registry proofs. It proves
  `decodePredicate_iff` and `decodePredicate_unknown` for all 15 predicate
  names. A named predicate round-trips at positive fuel exactly when its
  original arguments match a valid signature. Unregistered names fail
  closed for every fuel budget.
  [Predicate decoder evidence](../release/formal-handoffs/GL-W04-A01/local-predicate-decoder.json)
- `GL-W04-A01-CHANGE-04` proves `readTerm_source` and
  `readTerm_accepts_iff` after the predicate signature proof. A checked
  argument preserves the original value. Admission requires the exact
  decoded type and a successful guard discharge.
- `GL-W04-A01-CHANGE-05` uses the guarded source theorem. It proves that
  `readObject` preserves and round-trips the original typed reference,
  and that `readCoordinate` preserves both a guarded index term and a
  bounded natural literal.
- `GL-W04-A01-CHANGE-06` proves that a validated vector candidate retains
  its original argument. It also proves exact source and acceptance for
  `exp_lower/v1` with two guarded dimensionless quantities.
- `GL-W04-A01-CHANGE-07` proves `buildCoreAtom_source` for all 11 core
  constructors and ties elaboration acceptance to successful construction.
  The proof uses the exact decoded arguments and selected experiment where
  the rule checks that identity.
- `GL-W04-A01-CHANGE-08` proves that `readCoverageOrigin` retains the
  original certificate argument and that `readObject` traversal retains
  the order and identity of every decoded reference.
- `GL-W04-A01-CHANGE-09` proves `buildProposition_source` for all logical
  and predicate branches. Joint failure retains the ordered event prefix
  and final risk argument. `elaborateProposition_accepts` proves that the
  source check preserves the builder's verdict for positive fuel.
- `GL-W04-A01-CHANGE-10` checks independently specified wire signatures
  for all 15 predicate names. The fixture rejects an unknown name, a
  wrong reference kind, and a joint failure without an event. Typed
  `exp_lower/v1` examples reject a dimensional argument and an unsafe
  divisor, and admit guarded dimensionless arguments.
  [Predicate wire fixture](../tests/lean/accept/PredicateWireRegistry.lean)
- `GL-W04-A01-CHANGE-11` proves `evaluate_noninterference` and its
  decoded-source instance. Related environments produce the same guard
  failure or value whenever the term's effects satisfy the stated bound.
- `GL-W04-A01-READY` records the exact source, fixtures, and compiler for
  standalone replay of the legacy registry. The three fixtures cover
  registered signatures, decoded terms, and the recorded refusal cases.
  Global elaboration fuel for richer scientific contexts and installed
  SciCert correspondence remain open.
- `GL-W04-A01-AUDIT` records nine exact theorem signatures and the
  16 named outcomes from the positive and adverse replays. It identifies
  the checked imports and the scope of the guard, context, and effect
  premises. `GL-W04-A01-HANDOFF` rechecks those signatures and all 19
  current fixture declarations on the pinned candidate, including the
  added exponential argument controls. The record supplies the exact
  typing proofs to `GEOLEAN-IN-W04-A01`.
  [W04 formal handoff](../release/formal-handoffs/GL-W04-A01/typed-symbol-handoff.json)
- `GL-W38-A01-SCOPE` selects proposition syntax fuel and its original
  checked-decoder result. `GL-W38-A01-CHANGE-01` proves that checked
  acceptance gives exactly the extracted value, its source encoding, and
  its validity proof. Existing soundness and completeness use this result.
- `GL-W38-A01-CHANGE-02` proves `decodeProposition_exact`. A valid
  proposition decodes from its original encoding precisely when fuel is
  greater than its syntax height. The proof covers child lists,
  implications, and quantified bodies.
  [Proposition fuel evidence](../release/formal-handoffs/GL-W38-A01/local-proposition-fuel.json)
- `GL-W38-A01-CHANGE-03` proves `decodeStatement_exact` for the exact
  statement encoding, its valid context and proposition, and sufficient
  fuel.
- `GL-W38-A01-CHANGE-04` proves `decodeStatementBytes_exact`. It binds
  the original byte grammar, resource admissibility, statement validity,
  and syntax fuel to the accepted statement.
- `GL-W38-A01-FIXTURE-POSITIVE` checks a literal original statement with a
  nonempty context and nested quantifier, conjunction, and implication.
  Its height is three and fuel four accepts the exact original bytes.
  [Statement fuel fixture](../tests/lean/accept/StatementSyntaxFuel.lean)
- `GL-W38-A01-FIXTURE-NEGATIVE` refuses fuel three for the original
  statement, duplicate context information, and a 128-byte input limit.
- `GL-W38-A01-CHANGE-05` proves `elaborateChildren_accepts_iff` by
  induction on the ordered list. Acceptance requires successful elaboration
  of every original child in the same context.
- `GL-W38-A01-CHANGE-06` defines `LogicalProposition` and proves
  `elaborateLogical_complete`. Validity and sufficient syntax fuel imply
  elaboration in any ambient context, including contexts extended by a binder.
- `GL-W38-A01-CHANGE-07` proves `elaborateLogical_exact` by inverting
  successful builder cases. The equivalence requires valid source syntax
  with height strictly below the supplied fuel.
- `GL-W38-A01-CHANGE-08` checks the decoded proposition's elaboration
  in its original context at fuel four and verifies refusal at fuel three.
- `GL-W38-A01-CHANGE-09` proves `readStatement_exact`. The projected
  original entry and data must match the resolver's selection, the exact
  payload, statement validity, and sufficient syntax fuel.
- `GL-W38-A01-CHANGE-10` proves `elaborateStatement_logical_exact`.
  The elaborated statement retains the selected graph entry, payload and
  logical context at the exact syntax fuel bound.
- `GL-W38-A01-CHANGE-11` proves the typed envelope's exact original
  hash preimage and verifies the graph-selected statement at fuel four.
  The fixtures independently refuse a changed digest and fuel three.
- `GL-W38-A01-READY` pins the GeoLean candidate, standalone compiler,
  imported binaries, source files, and fixture. Its scope covers syntax
  and logical elaboration. Scientific atoms and installed correspondence
  remain open.
- `GL-W38-A01-REPLAY-POSITIVE` compiles the original statement fixture
  and checks its exact byte, direct elaboration, and graph-selected
  results at fuel four. The evidence pins the compiled fixture.
- `GL-W38-A01-REPLAY-NEGATIVE` records six refusals on the same
  candidate. It pins the changed graph digest and duplicate-context
  original, and confirms refusals at fuel three and the 128-byte limit.
- `GL-W38-A01-AUDIT` checks eight explicit signatures and eleven
  fixture declarations for exact syntax, byte admission, logical
  elaboration, and graph selection.
  [Signature checks](../tests/lean/accept/StatementFuelSignatures.lean)
- `GL-W38-A01-CHANGE-12` proves `readTerm_fuel_exact`. Admission of a
  selected original typed term requires both sufficient syntax fuel and
  successful verifier-owned guard discharge.
- `GL-W38-A01-CHANGE-13` proves `elaborateExpLower_fuel_exact`. Both
  ordered dimensionless arguments must fit the fuel budget and discharge
  their own guards.
- `GL-W38-A01-CHANGE-14` proves `buildExpLower_meaning_exact`. A
  successfully built exponential atom compares the two original typed
  expressions in the selected real environment.
- `GL-W38-A01-CHANGE-15` checks dimensionless addition in the original
  exponential predicate. It admits fuel two, refuses fuel one and division
  by zero, and recovers the real comparison `1 ≤ exp(3)`.
  [Exponential fixture](../tests/lean/accept/PredicateWireRegistry.lean)
- `GL-W38-A01-CHANGE-16` proves `elaborateStatement_selected_source`.
  Every accepted statement retains the exact resolver-selected graph
  entry, valid original context and payload, and sufficient syntax fuel.
- `GL-W38-A01-CHANGE-17` proves `statementMeaning_source_iff`. The
  original typing index determines the statement denotation on all real
  contexts. This uses coherence across every admitted wire proposition.
- `GL-W38-A01-CHANGE-18` proves `exponents_exact`. A canonical
  dimension accepts exactly seven ordered rational texts at the composed
  bit bound. All SI axes refer to their original in-bounds elements.
- `GL-W38-A01-CHANGE-19` proves `exponentsBytes_exact`. The
  rational axes must come from a grammar-valid original byte document
  within its resource limits.
- `GL-W38-A01-CHANGE-20` checks all seven original rational axes and
  four refusals. It pins the changed original bytes, the short rational
  bit bound, and the short byte limit.
  [Dimension fixture](../tests/lean/accept/ScientificDimensionSource.lean)
- `GL-W38-A01-CHANGE-21` proves `quantityType_exact`. The FEM quantity
  selector requires the exact field set, requested original kind and
  original rational dimension.
- `GL-W38-A01-CHANGE-22` proves `declaration_axes_sound`. Every
  admitted reference FEM context retains the original frame and exact
  dimensions for length, state, diffusion, and density.
- `GL-W38-A01-CHANGE-23` checks the original FEM frame and all four
  named dimensions. It refuses a malformed frame, a missing density
  field, and substitution of a difference for a magnitude.
- `GL-W38-A01-CHANGE-24` proves `affineUnit_exact`. It admits the
  original type, scale, and offset fields exactly when the selected unit
  is valid.
- `GL-W38-A01-CHANGE-25` proves invertible reference conversion for
  each accepted original unit. A decoded difference reading uses the
  scale with zero offset.
- `GL-W38-A01-CHANGE-26` checks that the original point and difference
  convert reading four to eleven and eight, respectively. It refuses an
  offset on a difference, zero scale, and a missing point origin.
  [Affine-unit fixture](../tests/lean/accept/AffineUnitSource.lean)
- `GL-W38-A01-CHANGE-27` proves `integerDimension_exact`. The
  legacy measure type admits exactly the seven original bounded integer
  exponents in canonical SI order.
- `GL-W38-A01-CHANGE-28` proves exact point and difference typing.
  Both retain the required keys, original tag, and integer axes. A point
  also retains its original origin digest.
- `GL-W38-A01-CHANGE-29` proves `measureType_exact` and uses it in
  the affine-unit source relation. That relation now names the original
  nested kind, axes, origin, scale, and offset.
- `GL-W38-A01-CHANGE-30` proves `affineUnitBytes_exact`. Point and
  difference units bind their complete original typing and rational
  fields to grammar-admissible bytes.
- `GL-W38-A01-CHANGE-31` proves `claim_exact`. The unit-scale
  claim retains the original format, ordered bases and dimension, and
  rational enclosure endpoints within the bit budget.
- `GL-W38-A01-CHANGE-32` proves `witness_exact`. The root witness
  retains its bounded degree and all seven original integer powers.
- `GL-W38-A01-CHANGE-33` proves `originalDocuments_sound`. The
  admitted original claim and witness retain their source meaning and
  checked root conditions yield the real scale enclosure.
- `GL-W38-A01-CHANGE-34` verifies the real enclosure from 7/5 to 3/2
  for the original half exponent. The changed power fails the checked
  root equations and degree 4097 fails source admission.
  [Unit-scale fixture](../tests/lean/accept/ScientificUnitScaleSource.lean)
- `GL-W38-A01-CHANGE-35` implements `TensorType.contractValue`. The
  checked input extent supplies the finite index conversion and the
  output coordinate theorem confirms the actual matrix-vector sum.
- `GL-W38-A01-CHANGE-36` proves that typed contraction retains the
  original tensor source and row indices, with the canonical product
  dimension.
- `GL-W38-A01-CHANGE-37` adds `TensorType.contract?`. Its proofs
  require exactly the checked frame, domain, and extent and select the
  existing typed result.
- `GL-W38-A01-CHANGE-38` verifies the typed contraction values 19 and
  43 and the exact product dimension. It refuses a changed input frame,
  domain, or extent independently.
  [Contraction fixture](../tests/lean/accept/TypedTensorContraction.lean)
- `GL-W38-A01-CHANGE-39` implements the total
  `RectangularDomain.fromBounds?` checker. It admits exactly ordered
  coordinates and retains both original bounds in the selected frame.
- `GL-W38-A01-CHANGE-40` proves `RectangularDomain.mem_fromBounds`.
  Membership in the selected rectangle is exactly the original inclusive
  coordinate inequalities.
- `GL-W38-A01-CHANGE-41` checks the exact rectangle and an included
  boundary point. It refuses an exterior point and a reversed axis.
  [Rectangular-domain fixture](../tests/lean/accept/RectangularDomainSource.lean)
- `GL-W38-A01-CHANGE-42` implements the total `TypedBoundary.check`
  and proves exact admission for both domain indices and every declared
  Dirichlet unit.
- `GL-W38-A01-CHANGE-43` proves that the boundary checker keeps the
  exact source, declaration, and ordered conditions, including each
  original Dirichlet unit.
- `GL-W38-A01-CHANGE-44` checks the original wall and outlet in
  declaration order. It refuses changed boundary and space domains and
  a changed Dirichlet unit independently.
  [Boundary fixture](../tests/lean/accept/TypedBoundarySource.lean)
- `GL-W38-A01-CHANGE-45` implements the total function norm checker
  for the original weight and regularity rules. The proof retains a
  positive weight for an accepted energy norm.
- `GL-W38-A01-CHANGE-46` binds the accepted norm to its source, kind,
  and weight. An accepted energy input retains the H1 requirement.
- `GL-W38-A01-CHANGE-47` checks a positive-weight H1 energy norm and
  weight-free Euclidean norm. It refuses zero weight, missing weight,
  and an energy norm on a non-H1 space.
  [Function norm fixture](../tests/lean/accept/FunctionNormSource.lean)
- `GL-W38-A01-CHANGE-48` checks positive finite extent and exact
  shared frame, domain, and boundary.
- `GL-W38-A01-CHANGE-49` proves that an accepted scientific space preserves
  its six input fields and both domain alignments. The pinned Lean build
  resolves and audits `ScientificSpace.check_source`.
- `GL-W38-A01-CHANGE-50` depends on CHANGE-49 and
  `GL-W38-A04-CHANGE-12`. The exact fixture accepts the original
  three-coordinate space and carrier. It refuses zero extent, a changed
  frame, and a changed boundary domain independently.
  [Scientific space fixture](../tests/lean/accept/ScientificSpaceSource.lean)
- `GL-W38-A01-CHANGE-51` depends on CHANGE-44 and CHANGE-50. It
  checks both original function-space indices and preserves the full
  source, domain, vector value declaration, and regularity.
- `GL-W38-A01-CHANGE-52` depends on CHANGE-51. The original H1
  declaration preserves its actual finite carrier and regularity. Separate
  controls refuse a changed frame and a changed domain.
  [Function space fixture](../tests/lean/accept/FunctionSpaceSource.lean)
- `GL-W38-A01-CHANGE-53` depends on CHANGE-23, CHANGE-39 and CHANGE-52.
  The total scalar Fourier/Darcy checker verifies original typed
  state, driving, material and flux declarations. It checks the same
  source dimensions as the existing law and the material contraction indices.
- `GL-W38-A01-CHANGE-54` depends on CHANGE-53. It retains all six
  original constitutive declaration fields. Checked material
  contraction preserves the declared flux extent, unit, frame and domain.
- `GL-W38-A01-CHANGE-55` depends on CHANGE-54. The exact Fourier
  and Darcy fixtures accept both original laws, recover the Fourier flux
  signature, and refuse independent tensor-frame and dimension changes.
  [Constitutive law fixture](../tests/lean/accept/ConstitutiveLawSource.lean)
- `GL-W38-A01-CHANGE-56` depends on CHANGE-52 and CHANGE-55. The
  total steady conservation checker verifies exact state and flux
  space types, H1 and H(div) regularity, and both original quantity
  signatures before building the declaration.
- `GL-W38-A01-CHANGE-57` depends on CHANGE-56. It retains all
  six original conservation inputs and proves both regularity tags
  and the full source and residual signature.
- `GL-W38-A01-CHANGE-58` depends on CHANGE-55 and CHANGE-57. The
  original Fourier process preserves its H1 and H(div) spaces and
  source/residual declarations, and rejects each independent mutation.
- `GL-W38-A01-CHANGE-59` depends on CHANGE-44 and CHANGE-58. The
  physical-model checker requires exact model and flux domains, actual
  declared process membership, and agreement of the original boundary.
- `GL-W38-A01-CHANGE-60` depends on CHANGE-59. The exact physical
  model preserves its process, original dependent boundary, and common
  domain for the model, state, and flux.
- `GL-W38-A01-CHANGE-61` depends on CHANGE-58 and CHANGE-60. The
  original Fourier model and typed wall preserve the selected process
  and common domain. Missing process, changed model-space domain, and
  changed boundary each fail.
- `GL-W38-A01-CHANGE-62` depends on CHANGE-41 and CHANGE-50. The
  checked rectangle denotes its actual real coordinate set and reflects
  exact rational membership. All original real bounds remain exact.
- `GL-W38-A01-CHANGE-63` depends on CHANGE-62. The original
  rectangle is closed and measurable in its real coordinate frame.
- `GL-W38-A01-CHANGE-64` depends on CHANGE-63. The exact real
  rectangle is compact and retains its original lower corner.
- `GL-W38-A01-CHANGE-65` depends on CHANGE-64. The exact compact
  real rectangle contains the boundary point (2, √2). Changing only
  its second coordinate to 7/2 is refused.
- `GL-W38-A01-CHANGE-66` depends on CHANGE-64 and CHANGE-65. The
  exact real rectangle is a coordinatewise interval and its actual
  Lebesgue volume is the product of the original widths.
- `GL-W38-A01-CHANGE-67` depends on CHANGE-66. The actual original
  rectangle has volume nine. Collapsing one width gives actual volume
  zero while the original lower corner remains included.
- `GL-W38-A01-CHANGE-68` depends on CHANGE-50 and CHANGE-67.
  The total checker retains the exact named law and both original typed
  carriers, including their frame and boundary alignments.
- `GL-W38-A01-CHANGE-69` depends on CHANGE-68. The fixture accepts
  distinct exact parameter and sample carriers. It independently refuses
  missing family, changed sample frame, and changed parameter boundary.
- `GL-W38-A01-CHANGE-70` depends on CHANGE-68 and CHANGE-69. The
  random-variable checker retains the exact original law, output
  carrier and unit after checking law and output geometry.
- `GL-W38-A01-CHANGE-71` depends on CHANGE-69 and CHANGE-70.
  The exact original random variable retains its law and output.
  Independent unit, frame, and family changes are refused.
- `GL-W38-A01-CHANGE-72` depends on CHANGE-61 and CHANGE-71.
  The original typed QoI retains source, functional, model-indexed
  target and its exact output dimension.
- `GL-W38-A01-CHANGE-73` depends on CHANGE-61 and CHANGE-72. The
  original Fourier model admits exact integral and squared-L² units.
  Changed functional and changed output unit are refused.
- `GL-W38-A01-CHANGE-74` depends on CHANGE-61 and CHANGE-73.
  The total transport checker retains the original model indices and
  all frame, domain, law, and boundary maps with exact dimension.
- `GL-W38-A01-CHANGE-75` depends on CHANGE-74. The four original
  nonidentity maps pass. A foreign domain map and inconsistent unit fail.
- `GL-W38-A01-CHANGE-76` depends on CHANGE-61, CHANGE-73 and
  CHANGE-75. The scoped audit covers eleven original scientific
  declaration and real geometry proofs. The broader original wire
  and installed correspondence remain open.
- `GL-W38-A01-CHANGE-77` depends on CHANGE-38 and CHANGE-76.
  The original vector checker keeps its exact declared fields and
  rational carrier with positive extent.
- `GL-W38-A01-CHANGE-78` depends on CHANGE-77. The exact original
  vector has its indexed two-coordinate carrier. A zero vector extent
  and invalid contraction frame, domain, and extent are refused.
- `GL-W38-A01-CHANGE-79` depends on CHANGE-77 and CHANGE-78. The
  original tensor check preserves all independent indices and the exact
  finite rational matrix carrier. Both extents must be positive.
- `GL-W38-A01-CHANGE-80` depends on CHANGE-79. The exact two-by-three
  original tensor has its indexed carrier and produces (10, 13). A zero
  row and a zero column are refused independently.
- `GL-W38-A01-CHANGE-81` depends on CHANGE-77 and CHANGE-80.
  The existing vector wire entry retains the exact original type and
  source, its bounded axes, canonical dimension and actual finite carrier.
- `GL-W38-A01-CHANGE-82` depends on CHANGE-77 and CHANGE-81.
  The original canonical vector wire retains exact source and indices.
  An invalid frame pin and malformed unit axes are refused separately.
- `GL-W38-A01-CHANGE-83` depends on CHANGE-81 and CHANGE-82.
  A successful owned byte entry retains the original admissible document,
  checked vector indices and exact byte count.
- `GL-W38-A01-CHANGE-84` depends on CHANGE-82 and CHANGE-83.
  The exact vector JSON selects the original source and type indices.
  A wrong recorded length and tighter byte limit are refused separately.
- `GL-W38-A01-CHANGE-85` depends on CHANGE-81 and CHANGE-84.
  The existing versioned named vector declaration keeps its exact axes
  and references in the actual finite vector carrier.
- `GL-W38-A01-CHANGE-86` depends on CHANGE-85. The versioned
  named vector retains its exact indices. Zero extent and an invalid
  frame are refused separately.
- `GL-W38-A01-CHANGE-87` depends on CHANGE-79, CHANGE-85 and
  CHANGE-86. The versioned tensor preserves exact source, axes,
  independent references and the actual checked finite matrix carrier.
- `GL-W38-A01-CHANGE-88` depends on CHANGE-80 and CHANGE-87.
  The exact versioned nonsquare declaration preserves all original
  indices. Malformed row and column frames are refused separately.
- `GL-W38-A01-CHANGE-89` depends on CHANGE-83 and CHANGE-86
  through CHANGE-88. The scoped audit records five source and carrier
  theorems and 25 fixture checks. Publication requires exact installed
  request correspondence and compatibility with the W04 handoff.
- `GL-W38-A01-CHANGE-90` depends on CHANGE-89. It connects both
  versioned declarations to bounded original bytes. Admission is
  equivalent to the exact source byte count, admissible grammar and
  successful typing of the original vector or tensor declaration.
- `GL-W38-A01-CHANGE-91` depends on CHANGE-90. The original
  three-coordinate vector and two-by-three tensor contract to
  `(10, 13)`. The same fixture rejects a wrong source byte count or
  insufficient byte budget. Changing the tensor's column frame
  preserves a valid declaration and prevents contraction with the
  original vector.
  [Named vector and tensor byte replay](../release/formal-handoffs/GL-W38-A01/local-named-vector-tensor-bytes.json)
- `GL-W38-A01-CHANGE-92` depends on CHANGE-46, CHANGE-52, CHANGE-91
  and `GL-W38-A04-CHANGE-17`. Replay the original norm and function-space
  declarations with their separate requests and approved typed references.
  The exact energy weight scales the selected integral. Refuse a foreign
  carrier, changed vector contents, changed requested target or changed
  weight. Use `lake build +GeoLean.Scientific.NormSource` and
  `lake env lean tests/lean/accept/OriginalFunctionNorm.lean`.
  [Original norm and carrier replay](../release/formal-handoffs/GL-W38-A01/local-original-norm-carrier.json)
- `GL-W38-A02-SCOPE` selects the model-defined variational output set in
  `General/ScientificTypes.lean`, with its typed QoI map and mode witness.
  [Variational target scope](../release/formal-handoffs/GL-W38-A02/local-variational-target.json)
- `GL-W38-A02-CHANGE-01` proves that two distinct values in the actual
  variational output image force the explicit set-valued mode.
- `GL-W38-A02-CHANGE-02` proves that both target modes have an actual
  output and solving state. A model without a solution admits no resolved
  target.
- `GL-W38-A02-CHANGE-03` checks a zero-form, zero-load model with two
  actual outputs under the identity QoI. Substituting the identity load
  leaves no solving state and no resolved target.
  [Variational fixtures](../tests/lean/accept/VariationalTargetModes.lean)
- `GL-W38-A02-CHANGE-04` introduces `VariationalRealization`. An
  inhabited world yields an actual target value through a checked map to
  the original model's solving states.
- `GL-W38-A02-CHANGE-05` checks an actual realization of the zero
  model in an inhabited real world. The adverse fixture proves that the
  inconsistent model has no realization in any inhabited world.
- `GL-W38-A02-READY` pins the five changes, both fixture cases, the W04
  scoped audit, source, compiler, and dependency archive. Physical
  interpretation and same-candidate installation remain open.
- `GL-W38-A02-REPLAY-POSITIVE` compiles the pinned candidate and retains
  its proof object for two distinct outputs and an inhabited realization.
- `GL-W38-A02-REPLAY-NEGATIVE` records two same-candidate refusals.
  The identity load makes both the resolved target and every inhabited
  world realization impossible.
- `GL-W38-A02-AUDIT` checks five explicit mathematical signatures and
  four scoped fixtures for target mode, nonvacuity, and world realization.
  [Variational signature checks](../tests/lean/accept/VariationalTargetSignatures.lean)
- `GL-W38-A02-CHANGE-06` depends on CHANGE-05. The original target
  and request select the exact model, output unit and named mode
  witnesses. Witnesses must prove the claim over the actual model
  output image.
- `GL-W38-A02-CHANGE-07` depends on CHANGE-06. The original world
  keeps the ordered assumption meanings and declared authority. An
  independently checked realization of the same model reaches a
  member of the exact requested output image.
- `GL-W38-A02-CHANGE-08` depends on CHANGE-07 and
  `GL-W04-A01-AUDIT`. The original identity output admits distinct
  values in set-valued mode, and the constant output admits a unique
  zero. The fixture refuses a unique claim for the identity output,
  foreign model and witness bindings, a changed unit or request,
  and default or independently unchecked worlds.
  [Original target and world replay](../release/formal-handoffs/GL-W38-A02/local-original-target-and-world.json)
- `GL-W38-A02-HANDOFF` has matching W04 imports. It still requires
  the installed candidate's original model, typed output map and
  independently approved physical world and witness.
- `GL-W38-A03-SCOPE` selects model-defined output-set transport in
  `Scientific/VariationalTransport.lean`. The input is the checked
  variational form, load, inverse map, and scalar output compatibility.
  [Target transport scope](../release/formal-handoffs/GL-W38-A03/local-target-transport.json)
- `GL-W38-A03-CHANGE-01` proves exact output-set transport under a
  scalar map justified on the actual source solving states. The original
  equal-output theorem remains the identity case.
- `GL-W38-A03-CHANGE-02` proves that an output map injective on the
  actual source set preserves both target modes in both directions.
- `GL-W38-A03-CHANGE-03` constructs the destination target from
  checked state transport and an injective output map. The proof retains
  its declared source, mode, and exact converted output set.
- `GL-W38-A03-CHANGE-04` verifies an actual doubled output and
  preserves the declared set-valued mode. The adverse fixture refuses
  injectivity for a constant map on the two original values.
- `GL-W38-A03-CHANGE-05` proves that changing the family candidate
  and both numerical radii leaves the actual FEM integral target
  unchanged for the fixed original model, density, and parameter.
- `GL-W38-A03-CHANGE-06` lifts numerical invariance to the typed FEM
  report. The original declaration and dimensional compatibility remain
  exact, and the actual target agrees.
- `GL-W38-A03-CHANGE-07` checks distinct coefficient lists and
  distinct energy and output radii. With the original model, density,
  frame, and parameter fixed, the typed declaration, compatibility, and
  target all agree.
- `GL-W38-A03-READY` pins the seven changes, both fixture files, the
  exact compiler and archive, and the W04 scoped audit. Original physical
  calibration and installed evidence remain open.
- `GL-W38-A03-REPLAY-POSITIVE` compiles both pinned fixtures. It retains
  the exact output image under doubling and the fixed FEM target across
  two numerical claim records.
- `GL-W38-A03-REPLAY-NEGATIVE` records the refusal of a constant map
  on two actual source outputs using the same candidate proof object.
- `GL-W38-A03-AUDIT` checks four explicit signatures and three
  positive and adverse fixture declarations. The scope includes checked
  variational transport and numerical invariance of the typed FEM target.
  [Transport signature checks](../tests/lean/accept/VariationalTransportSignatures.lean)
- `GL-W38-A03-CHANGE-08` depends on CHANGE-07. The original model
  transport and its request must select both typed model identities and
  the exact dimension, frame, domain, law, and boundary witnesses.
- `GL-W38-A03-CHANGE-09` depends on CHANGE-08 and
  `GL-W38-A02-CHANGE-08`. The target transport proves the approved
  interpretation of each witness on the same state map. The destination
  target keeps the source mode and is exactly the image of the source
  target under the checked scalar conversion.
- `GL-W38-A03-CHANGE-10` depends on CHANGE-09 and
  `GL-W04-A01-AUDIT`. The fixture resolves the original destination QoI,
  preserves set-valued mode and reaches `2` from the original `1`.
  A changed law witness, foreign destination, unapproved boundary,
  and substituted state map each fail independently.
  [Original transport replay](../release/formal-handoffs/GL-W38-A03/local-original-model-transport.json)
- `GL-W38-A03-HANDOFF` has matching W04 imports. The matching
  installed pair, physical calibration, and independently approved
  reference and state-map evidence remain open.
- `GL-W38-A04-SCOPE` starts the declaration-to-root matrix with the
  actual legacy measure dimension and its canonical rational embedding.
  [Declaration adapter scope](../release/formal-handoffs/GL-W38-A04/local-declaration-root.json)
- `GL-W38-A04-CHANGE-01` proves `canonicalDimension_exact` and
  source uniqueness for the original legacy integer measure axes.
- `GL-W38-A04-CHANGE-02` records the dimension constructor and its four
  actual consumers. The matrix links the source adapters to the
  mathematical roots and identifies each remaining binding.
  [Declaration-to-root matrix](../release/formal-handoffs/GL-W38-A04/declaration-root-matrix.json)
- `GL-W38-A04-CHANGE-03` proves that the original unit-aware FEM
  mean request retains its exact units and typed base claim. Both scale
  branches consume the same original exponents.
- `GL-W38-A04-CHANGE-04` expands the matrix to all 21 registered
  constructors. Each row records its source declaration, existing
  adapters, candidate consumer roots, and open original binding.
- `GL-W38-A04-CHANGE-05` proves exact original affine datum admission
  and reference reading. The matrix links the proof to the affine-unit
  and measure calculation consumer.
- `GL-W38-A04-CHANGE-06` proves that all three calculation datum
  fields retain their exact original meanings, including explicit null
  for an absent right operand.
- `GL-W38-A04-CHANGE-07` proves exact original operation admission
  and unknown-tag refusal. The calculation source proof retains the
  selected operation and each original operand field.
- `GL-W38-A04-CHANGE-08` proves the real calculation denotation from
  the admitted original byte document and the canonical checker. The
  original format, operation, and all typed datum fields remain exact.
- `GL-W38-A04-CHANGE-09` checks the original point plus difference
  and the real result. The fixtures reject a changed reading, changed
  origin, and unknown operation.
- `GL-W38-A04-CHANGE-10` resolves 113 exact Lean names across all 21
  matrix rows. Each row retains its unresolved proof and installed
  correspondence.
  [Matrix declaration checks](../tests/lean/accept/DeclarationRootMatrix.lean)
- `GL-W38-A04-CHANGE-11` binds the accepted tensor result type to
  actual values in its carrier. Every output row is the exact original
  matrix-vector sum.
- `GL-W38-A04-CHANGE-12` depends on CHANGE-11 and
  `GL-W38-A01-CHANGE-49`. It binds an accepted scientific space to the
  actual vector carrier, preserving source, shape, unit, frame, and domain.
- `GL-W38-A04-CHANGE-13` depends on CHANGE-12 and
  `GL-W38-A01-CHANGE-46`. The accepted Euclidean and weighted
  Euclidean norms evaluate the exact squared magnitude of their typed
  vector. The weighted branch keeps the original positive weight.
- `GL-W38-A04-CHANGE-14` depends on CHANGE-13 and
  `GL-W38-A01-CHANGE-52`. The fixture checks squared magnitudes 14
  and 28, rejects a negative weight, and refuses the finite adapter
  for the accepted H1 energy norm.
  [Function norm fixture](../tests/lean/accept/FunctionNormSource.lean)
- `GL-W38-A04-CHANGE-15` depends on CHANGE-14 and
  `GL-W38-A01-CHANGE-46`. It proves the accepted L² declaration's
  actual weighted integral and its nonnegativity under explicit square
  integrability and measure premises.
- `GL-W38-A04-CHANGE-16` depends on CHANGE-15. The actual Dirac
  integral is 18. Zero weight and incompatible norm kinds are refused.
  The matrix resolves both qualified measured L² names.
- `GL-W38-A04-CHANGE-17` depends on CHANGE-16,
  `GL-W38-A05-CHANGE-11` and `GL-W38-A01-CHANGE-46`. The checked
  H1 declaration and positive weight evaluate the actual selected
  quadratic diffusion integral under explicit density premises.
- `GL-W38-A04-CHANGE-18` depends on CHANGE-17. The identity
  diffusion and original gradient give the actual weighted energy 10.
  Wrong regularity and incompatible norm use are refused. The
  matrix resolves both measured energy names.
- `GL-W38-A04-CHANGE-19` depends on CHANGE-11, CHANGE-18 and
  `GL-W38-A01-CHANGE-54`. The signed Fourier or Darcy flux now
  evaluates the actual negative material action in its declared
  carrier with exact extent, unit, frame and domain.
- `GL-W38-A04-CHANGE-20` depends on CHANGE-19. The actual typed
  Fourier and Darcy fluxes evaluate to minus twelve and minus fourteen.
  The matrix resolves the signed operation and exact correspondence.
- `GL-W38-A04-CHANGE-21` depends on CHANGE-20 and
  `GL-W38-A01-CHANGE-57`. The declared residual evaluates the
  supplied typed divergence minus the original source, with exact
  indices. The actual spatial divergence remains a premise.
- `GL-W38-A04-CHANGE-22` depends on CHANGE-21. The checked
  process evaluates zero and minus three in its actual residual carrier.
  The matrix resolves its operation and exact correspondence.
- `GL-W38-A04-CHANGE-23` depends on CHANGE-22,
  `GL-W38-A01-CHANGE-60` and `GL-W38-A01-CHANGE-63`. The exact
  model region and matched mesh traces yield actual weak-divergence
  and H(div) membership on its real interior.
- `GL-W38-A04-CHANGE-24` depends on CHANGE-23. The actual
  divergence-minus-source residual is L² and vanishes almost everywhere
  exactly when the supplied original fields agree.
- `GL-W38-A04-CHANGE-25` depends on CHANGE-23 and CHANGE-24.
  The admitted original model and exact selected mesh prove spatial
  weak-divergence membership and the actual L² residual equivalence.
- `GL-W38-A04-CHANGE-26` depends on CHANGE-25. The updated
  process and model rows resolve the actual H(div) and residual
  consumers. All 131 declarations, adapters, and roots resolve.
- `GL-W38-A04-CHANGE-27` depends on CHANGE-26 and
  `GL-W38-A01-CHANGE-52`. The original checked H1 space and matched
  P1 mesh carry the actual H1 value and weak gradient. Both underlying
  fields vanish outside the same real region.
- `GL-W38-A04-CHANGE-28` depends on CHANGE-27. The original
  checked H1 space retains the actual P1 state and weak gradient.
  Its actual squared L² norm is the original finite element value.
- `GL-W38-A04-CHANGE-29` depends on CHANGE-27 and CHANGE-28.
  The actual P1 H1 state and squared L² norm resolve in the full
  134-name matrix. Dirichlet completion and installed selection remain
  separate premises.
- `GL-W38-A04-CHANGE-30` depends on CHANGE-12, CHANGE-29 and
  `GL-W38-A01-CHANGE-68`. The selected original weights form
  an actual PMF for each typed parameter and preserve each exact mass.
- `GL-W38-A04-CHANGE-31` depends on CHANGE-30. The original PMF
  has masses one quarter and three quarters, and zero mass outside
  its support. An altered total cannot satisfy the original law.
- `GL-W38-A04-CHANGE-32` depends on CHANGE-30, CHANGE-31 and
  `GL-W38-A01-CHANGE-70`. The original random variable yields the
  actual PMF on its declared carrier with exact preimage masses.
- `GL-W38-A04-CHANGE-33` depends on CHANGE-31 and CHANGE-32.
  Both original samples map to an exact output of mass one. The other
  output has mass zero.
- `GL-W38-A04-CHANGE-34` depends on CHANGE-30, CHANGE-32 and
  CHANGE-33. The law and variable rows resolve the actual finite PMF
  and its exact image in the full 139-name matrix.
- `GL-W38-A04-CHANGE-35` depends on CHANGE-11 and CHANGE-34. Both
  orders of the original finite difference transform and its inverse
  yield the actual input vector. The two declaration audits are recorded.
- `GL-W38-A04-CHANGE-36` depends on CHANGE-35. The two-axis
  rational shear sends (2, 3) to (5, 3) and recovers the original vector.
  Both round-trip directions check on the actual finite carrier.
- `GL-W38-A04-CHANGE-37` depends on CHANGE-35, CHANGE-36 and
  `GL-W38-A01-CHANGE-79`. The 148-name matrix resolves both actual
  difference round trips and the original vector and tensor checks.
- `GL-W38-A04-CHANGE-38` depends on CHANGE-37 and
  `GL-W38-A01-CHANGE-81`. The 150-name matrix resolves the existing
  original vector wire and canonical dimension correspondences.
- `GL-W38-A04-CHANGE-39` depends on CHANGE-35, CHANGE-37 and
  CHANGE-38. The local audit matches 21 original constructor rows and
  150 resolved names. Publication requires exact candidate-source
  matching and compatibility with the W04 handoff.
- `GL-W38-A04-CHANGE-40` depends on CHANGE-39 and
  `GL-W38-A01-CHANGE-91`. The vector and tensor rows include both
  original-byte decoders and their exact typing proofs. The compiled
  matrix matches all 156 names across the 21 rows.
- `GL-W38-A04-CHANGE-41` depends on CHANGE-40 and
  `GL-W38-A02-CHANGE-08`. The target and world rows now include the
  original selection proofs and the exact output reached by a checked
  realization. The compiled matrix resolves 163 names across 21 rows.
- `GL-W38-A04-CHANGE-42` depends on CHANGE-41 and
  `GL-W38-A03-CHANGE-10`. The transport row includes the original
  model and witness checks and the resulting target image. The
  compiled matrix resolves 167 names across the same 21 rows.
- `GL-W38-A04-CHANGE-43` depends on CHANGE-42 and
  `GL-W38-A05-CHANGE-31`. The physical chart row includes the original
  rectangle checks and the actual measure and calibrated weak-form
  roots for both arities. The compiled matrix resolves 175 names.
- `GL-W38-A05-SCOPE` selects the exact real coordinate map and
  measure pushforward of the checked two-axis physical chart.
  [Physical chart scope](../release/formal-handoffs/GL-W38-A05/local-physical-chart.json)
- `GL-W38-A05-CHANGE-01` defines the real chart from its actual
  rational scale, shear, and translation. It proves exact agreement
  on rational coordinates and continuity.
- `GL-W38-A05-CHANGE-02` proves the actual measure pushforward's
  measurable set masses and null conditions from source preimages.
- `GL-W38-A05-CHANGE-03` proves actual integrability of the
  pullback and equality of the source and pushed-forward integrals.
- `GL-W38-A05-CHANGE-04` proves that the finite two-axis map agrees
  exactly with the original real chart and retains its nonzero determinant.
- `GL-W38-A05-CHANGE-05` proves the actual two-axis Lebesgue
  pushforward with reciprocal absolute determinant. Translation
  preserves the factor.
- `GL-W38-A05-CHANGE-06` proves integrability and the exact determinant
  factor for the real Lebesgue integral of an original chart pullback.
  The pinned local audit records its declaration and original source.
- `GL-W38-A05-CHANGE-07` proves that the transpose of the original
  real chart matrix cancels its inverse transpose on every real covector.
- `GL-W38-A05-CHANGE-08` depends on CHANGE-04 and CHANGE-07. It
  proves the actual affine chart derivative and the chain rule for a
  differentiable real field composed with the chart.
- `GL-W38-A05-CHANGE-09` depends on CHANGE-07 and CHANGE-08. It
  proves the exact transpose action on real continuous linear derivative
  forms and recovers the original reference derivative of the pullback.
- `GL-W38-A05-CHANGE-10` depends on CHANGE-06, CHANGE-07 and
  CHANGE-09. It proves exact real diffusion density equality after
  normalizing the operator and transporting both covectors.
- `GL-W38-A05-CHANGE-11` depends on CHANGE-06 and CHANGE-10. It
  proves actual weak-form integral equality and integrability under
  the explicit field correspondence and physical integrability premises.
- `GL-W38-A05-CHANGE-12` depends on CHANGE-09 and CHANGE-11. The
  reflected shear sends (1,2) to (7,3), has determinant minus two, and
  scales the actual pushforward by one half. The fixture refuses factor
  two and checks the derivative of an actual linear scalar field.
  [Reflected shear fixture](../tests/lean/accept/PhysicalChartTransport.lean)
- `GL-W38-A05-CHANGE-13` depends on CHANGE-04 and CHANGE-12. The
  real three-axis chart agrees with every original rational point and
  preserves the exact determinant and continuity.
- `GL-W38-A05-CHANGE-14` depends on CHANGE-05 and CHANGE-13. Both
  real charts share the finite-axis affine measure proof. The new
  three-axis theorem retains the exact original determinant factor.
- `GL-W38-A05-CHANGE-15` depends on CHANGE-06 and CHANGE-14. The
  finite-axis Bochner proof now gives actual integrability and the
  original determinant scaling for both original chart arities.
- `GL-W38-A05-CHANGE-16` depends on CHANGE-07, CHANGE-08, CHANGE-09,
  CHANGE-13 and CHANGE-15. The exact three-axis chart and scalar
  pullback have the stated actual Fréchet derivatives and share the
  finite-coordinate inverse-transpose proof.
- `GL-W38-A05-CHANGE-17` depends on CHANGE-10 and CHANGE-16. The
  original three-axis density preserves the normalized real bilinear
  form with the same finite-coordinate proof as the two-axis case.
- `GL-W38-A05-CHANGE-18` depends on CHANGE-11, CHANGE-15 and
  CHANGE-17. With matched operator and covector fields, the original
  three-axis chart preserves the actual Lebesgue weak-form integrals and
  reference integrability under the audited premises.
- `GL-W38-A05-CHANGE-19` depends on CHANGE-14, CHANGE-16 and
  CHANGE-18. The original reflected three-axis fixture checks the
  exact coordinates, measure factor one sixth, actual derivative,
  and nonzero diffusion density 14. It refuses factor one third.
- `GL-W38-A05-CHANGE-20` depends on CHANGE-16 and CHANGE-19.
  The two original real maps have continuous inverse maps and both
  compositions are the identity.
- `GL-W38-A05-CHANGE-21` depends on CHANGE-14 and CHANGE-20. Both
  original real affine homeomorphisms transport restricted Lebesgue
  measure to their exact chart image with the original factor.
- `GL-W38-A05-CHANGE-22` depends on CHANGE-15 and CHANGE-21.
  Both chart arities transport integrability and actual Lebesgue
  integrals over an original region and its exact chart image.
- `GL-W38-A05-CHANGE-23` depends on CHANGE-18 and CHANGE-22.
  Both exact original real charts preserve actual weak-form integrals
  over a measurable source region and its image under the matched-field
  and physical integrability premises.
- `GL-W38-A05-CHANGE-24` depends on CHANGE-23 and
  `GL-W38-A01-CHANGE-64`. Both original typed chart declarations
  map the related real rectangle to its exact image and retain the
  original domain and determinant.
- `GL-W38-A05-CHANGE-25` depends on CHANGE-23 and CHANGE-24.
  The exact original typed rectangles and their images retain the
  actual weak-form integral identity and integrability under the
  stated matched-field premises.
- `GL-W38-A05-CHANGE-26` depends on CHANGE-19, CHANGE-24 and
  CHANGE-25. The original typed rectangle and reflected chart yield
  the actual restricted measure with factor one half. A changed typed
  domain cannot reuse the original declaration.
- `GL-W38-A05-CHANGE-27` depends on CHANGE-19, CHANGE-25 and
  CHANGE-26. The scoped local audit records 26 actual chart, measure,
  derivative and weak-form declarations and the exact typed fixtures.
- `GL-W38-A05-CHANGE-28` depends on CHANGE-27. Both original chart
  declarations and their requests check the selected domain, frame,
  measure, gradient and diffusion references. The reported source
  volume must equal the exact product of the original rectangle widths.
- `GL-W38-A05-CHANGE-29` depends on CHANGE-28. The checked charts
  transport restricted Lebesgue measure to the actual image and
  give its volume as the source volume times the absolute determinant.
- `GL-W38-A05-CHANGE-30` depends on CHANGE-29. An independently
  approved calibration binds the original chart, region and actual
  field pair. Under the checked operator and covector correspondence
  and integrability premises, both weak-form integrals agree.
- `GL-W38-A05-CHANGE-31` depends on CHANGE-30 and
  `GL-W04-A01-AUDIT`. The original two- and three-axis fixtures
  prove source and image volumes `(2, 4)` and `(6, 36)`, and
  weak-form values `2` and `84`. The replay rejects a changed source
  volume, foreign diffusion source or request, and absent calibration.
  [Original physical chart replay](../release/formal-handoffs/GL-W38-A05/local-original-chart-rectangles.json)
- `GL-W38-A05-HANDOFF` has matching W04 imports. The matching
  installed original chart, calibrated fields and independently
  approved physical interpretation remain open.
- `GL-W38-SCI01-SCOPE` selects the actual real support denoted by
  an admitted axis on either side of an original temporal conversion.
  The contract is `scicert-temporal-target-conversion/0.1`.
  [Temporal coordinate scope](../release/formal-handoffs/GL-W38-SCI01/local-temporal-coordinate.json)
- `GL-W38-SCI01-CHANGE-01` depends on SCOPE. The original forward
  and inverse temporal coordinate algorithms agree over the reals
  and rationals, and are actual inverses in either orientation.
- `GL-W38-SCI01-CHANGE-02` depends on CHANGE-01. The real affine
  image of the original closed interval is exactly the interval
  between its mapped endpoints in either orientation.
- `GL-W38-SCI01-CHANGE-03` depends on CHANGE-02. The accepted
  original conversion bytes preserve actual real support, target kind
  and the declared observation operator.
- `GL-W38-SCI01-CHANGE-04` depends on CHANGE-03. The original
  50–100 BP packet denotes actual support [1850,1900] years CE.
  Independent changes to its epoch, endpoint, and kind are refused.
  [Temporal support fixture](../tests/lean/accept/TemporalTargetSource.lean)
- `GL-W38-SCI01-CHANGE-05` depends on CHANGE-01 and CHANGE-04.
  The exact continuous axis conversion preserves the canonical
  pushforward of every supplied original uncertainty measure.
- `GL-W38-SCI01-CHANGE-06` depends on CHANGE-03 and CHANGE-05. The
  exact accepted axes preserve both actual real support and the selected
  uncertainty law's canonical pushforward.
- `GL-W38-SCI01-CHANGE-07` depends on CHANGE-04 and CHANGE-06.
  Both real uncertainty atoms map to their exact calendar years
  and the original accepted packet preserves the canonical measure.
- `GL-W38-SCI01-CHANGE-08` depends on CHANGE-03 and CHANGE-07.
  The selected actual uniform mean of the same canonical field is
  preserved over the positive-measure original region. Its operator
  and loss declaration remain exact.
- `GL-W38-SCI01-CHANGE-09` depends on CHANGE-04 and CHANGE-08.
  The exact original averaged-state packet gives the actual mean
  seven on a 50-year region. A changed loss declaration is refused.
- `GL-W38-SCI01-CHANGE-10` depends on CHANGE-03 and CHANGE-09.
  Accepted averaged-state bytes prove their actual positive finite
  canonical support from the exact coordinate bounds and inverse.
- `GL-W38-SCI01-CHANGE-11` depends on CHANGE-09 and CHANGE-10.
  The original averaged-state fixture derives its actual duration.
  It independently refuses a collapsed window.
- `GL-W38-SCI01-CHANGE-12` depends on CHANGE-07, CHANGE-10 and
  CHANGE-11. The local audit records ten original temporal-axis, set,
  actual uncertainty-law, and selected mean declarations. It identifies
  the remaining geological and installed correspondence.
- `GL-W38-SCI01-CHANGE-13` depends on CHANGE-12. Original
  affine endpoint order implies order everywhere on the actual real
  support. The existing date and rectangular row proofs also audit.
- `GL-W38-SCI01-CHANGE-14` depends on CHANGE-13. Accepted original
  affine age-depth segments remain ordered throughout their exact real
  parameter support. The original reconstruction theorem also audits.
- `GL-W38-SCI01-CHANGE-15` depends on CHANGE-13 and CHANGE-14.
  Strict order at both original affine endpoints gives strict real
  chronological order everywhere on the selected interval.
- `GL-W38-SCI01-CHANGE-16` depends on CHANGE-14 and CHANGE-15.
  Accepted adjacent depths coincide. Continuous contacts give equal
  ages and original hiatuses give strict gaps across the real support.
- `GL-W38-SCI01-CHANGE-17` depends on CHANGE-14 and CHANGE-16.
  Every accepted original profile has exact ordered segments and the
  stated contacts throughout its real parameter interval.
- `GL-W38-SCI01-CHANGE-18` depends on CHANGE-17. Select the exact
  named profile from the original archive and carry its chronology
  across the registered parameter support. The local evidence records
  both the selection and chronology theorem audits.
- `GL-W38-SCI01-CHANGE-19` depends on CHANGE-18. The already
  required positive segment depth and preserved age order give exact real
  interpolation bounds at every in-range depth and admitted parameter.
- `GL-W38-SCI01-CHANGE-20` depends on CHANGE-18 and CHANGE-19.
  The sampled affine coefficients retain the chosen segment of the
  exact named profile, bounded depth, and checked hiatus and side.
- `GL-W38-SCI01-CHANGE-21` depends on CHANGE-18 through CHANGE-20.
  The exact returned rational coefficients denote the actual selected
  real interpolation. The accepted archive and location give both
  endpoint age bounds across the stated parameter interval.
- `GL-W38-SCI01-CHANGE-22` depends on CHANGE-18 and CHANGE-21.
  The audited exact named raw profile belongs to the admitted original
  history, whose archive retains the bounded byte document.
- `GL-W38-SCI01-CHANGE-23` depends on CHANGE-21 and CHANGE-22.
  The original archive and event sample produce coefficients (12, 1).
  An unspecified hiatus side fails and both explicit sides retain distinct ages.
  [Original archive sample fixture](../tests/lean/accept/ChronologyArchiveSampling.lean)
- `GL-W38-SCI01-CHANGE-24` depends on CHANGE-21 through CHANGE-23.
  Accepted original archive and location bytes retain their exact source
  selection and bound the actual sampled age over the parameter support.
- `GL-W38-SCI01-CHANGE-25` depends on CHANGE-12 and CHANGE-24.
  The declared supported clock and original three-dimensional frames
  select an actual real same-time isometry. Norm and distance are preserved.
- `GL-W38-SCI01-CHANGE-26` depends on CHANGE-25. The supported
  time selects its exact real isometry only with the original clock
  and both original frame references. It preserves Euclidean distance.
- `GL-W38-SCI01-CHANGE-27` depends on CHANGE-25 and CHANGE-26.
  Two supported times select distinct actual real isometries. Independent
  changes to the original clock and frame are refused.
  [Timed frame fixture](../tests/lean/accept/TimedFrameTransform.lean)
- `GL-W38-SCI01-CHANGE-28` depends on CHANGE-12, CHANGE-24,
  CHANGE-26 and CHANGE-27. The scoped audit records exact temporal
  and age-depth originals and the checked real timed frame maps.
- `GL-W38-SCI01-CHANGE-29` depends on CHANGE-28. The original
  instantaneous and averaged target bytes must agree with the selected
  point identity, window and named averaging operator. They retain the
  same original axis, dimension and scale.
- `GL-W38-SCI01-CHANGE-30` depends on CHANGE-29. Lean proves the
  instantaneous target denotes a singleton and the averaged target has
  a distinct identity. An independently approved uniform mean and
  an integrable field within the stated loss bound on the window give
  that bound on the actual difference between mean and point reading.
- `GL-W38-SCI01-CHANGE-31` depends on CHANGE-30 and CHANGE-12.
  The original axis conversions preserve both target identities, the
  approved averaging map, the bound and the actual difference.
- `GL-W38-SCI01-CHANGE-32` depends on CHANGE-31 and
  `GL-W04-A01-AUDIT`. The BP and CE fixtures retain point value
  `9`, mean `7` and loss bound `2`. A foreign point identity,
  loss contract or window and an unsupported bound of `1` are refused.
  [Original temporal average replay](../release/formal-handoffs/GL-W38-SCI01/local-original-temporal-average.json)
- `GL-W38-SCI01-HANDOFF` has matching W04 imports. The matching
  installed originals, interpreted field, and independent geological
  calibration and loss evidence remain open.
- `GL-W38-E2E01-SCOPE` selects the original per-date chronology
  target in `scicert-e2e-scientific-context/0.1`. Use the same BP,
  CE, BP-kiloyear, and round-trip representations that the controlled
  study checks against its original chronology roster.
  [Shared chronology scope](../release/formal-handoffs/GL-W38-E2E01/local-chronology-target.json)
- `GL-W38-E2E01-CHANGE-01` depends on SCOPE and
  `GL-W38-SCI01-CHANGE-03`. The checked row retains each of its four
  accepted target representations. The existing replay projects the
  same original chronology name and target identity.
- `GL-W38-E2E01-CHANGE-02` depends on CHANGE-01. The admitted date
  representations belong to the exact original row and all retain
  their validity and common canonical support.
- `GL-W38-E2E01-CHANGE-03` depends on CHANGE-02. All four checked
  representations have the same actual real canonical support of the
  exact original BP row.
- `GL-W38-E2E01-CHANGE-04` depends on CHANGE-03. Detailed replay
  retains the original typed dates and projects exactly to the existing
  name and identity output.
- `GL-W38-E2E01-CHANGE-05` depends on CHANGE-03 and CHANGE-04.
  Detailed replay preserves the complete original roster order and
  the actual support of every retained date representation.
- `GL-W38-E2E01-CHANGE-06` depends on CHANGE-05. The owned original
  decoder retains exact grammar and limits, ordered dates, and each
  selected real temporal support from the actual context bytes.
- `GL-W38-E2E01-CHANGE-07` depends on CHANGE-05 and CHANGE-06.
  Two original-byte date rows retain the exact original order and
  four actual supports. Swapped order and changed epoch are refused.
  [Shared chronology fixture](../tests/lean/accept/SharedChronologyContext.lean)
- `GL-W38-E2E01-CHANGE-08` depends on CHANGE-06 and CHANGE-07.
  The local audit records seven exact original context, roster, and
  date-support declarations and the independent hostile controls.
- `GL-W38-E2E01-CHANGE-09` depends on CHANGE-06 and CHANGE-08.
  The original group has an actual finite uniform age law with exact
  mass and support in the accepted original BP band.
- `GL-W38-E2E01-CHANGE-10` depends on CHANGE-04 and CHANGE-09.
  The actual original group measure agrees in canonical time under
  both accepted CE and BP-kiloyear conversions.
- `GL-W38-E2E01-CHANGE-11` depends on CHANGE-07, CHANGE-09 and
  CHANGE-10. The original 51-mass group preserves the exact canonical
  uncertainty measure through both accepted coordinates.
- `GL-W38-E2E01-CHANGE-12` depends on CHANGE-09 and CHANGE-11.
  Two accepted original same-group rows have an actual shared draw
  with diagonal support and exact original marginals.
- `GL-W38-E2E01-CHANGE-13` depends on CHANGE-11 and CHANGE-12.
  The two exact original rows share one group and its exact marginals.
  The actual law gives zero mass to the off-diagonal pair (50, 51).
- `GL-W38-E2E01-CHANGE-14` depends on CHANGE-10, CHANGE-12 and
  CHANGE-13. The local audit records the original finite group law,
  both canonical transports, exact joint law and fixture. Physical model
  calibration, measured fields and installed whole-study evidence remain open.
- `GL-W38-E2E01-CHANGE-15` depends on CHANGE-14 and
  `GL-W38-SCI01-CHANGE-05`. Use the existing registered shared-age
  group, its exact scale and the reading's nominal time. Both rational
  conversions are inverse, and calendar order is preserved.
- `GL-W38-E2E01-CHANGE-16` depends on CHANGE-15. The normal
  alignment reader uses an exact bounded rational model-clock field
  and rejects every nonpositive scale.
- `GL-W38-E2E01-CHANGE-17` depends on CHANGE-15 and CHANGE-16.
  Every admitted product age axis has the exact positive scale from the
  original alignment object. The existing header and source checks hold.
- `GL-W38-E2E01-CHANGE-18` depends on CHANGE-15 and CHANGE-17.
  The original age group gives an exact model-time shift of 1/16 and
  round trips to 950 CE. Changing just the clock scale to zero fails.
- `GL-W38-E2E01-CHANGE-19` depends on CHANGE-15, CHANGE-17 and
  CHANGE-18. Both inverse relations hold for the existing registered
  real clocks. The values agree with the exact rational acquisitions.
- `GL-W38-E2E01-CHANGE-20` depends on CHANGE-17 and CHANGE-19.
  The positive real calendar map sends the entire closed source window
  to precisely the interval between its exact model-clock endpoints.
- `GL-W38-E2E01-CHANGE-21` depends on CHANGE-14, CHANGE-19 and
  CHANGE-20. Actual uncertainty measures round trip exactly through
  both measurable real time conversions.
- `GL-W38-E2E01-CHANGE-22` depends on CHANGE-17 and CHANGE-21.
  The matching original date and selected registration instantiate the
  measure round trip for the original finite calendar age law.
- `GL-W38-E2E01-CHANGE-23` depends on CHANGE-14, CHANGE-18 and
  CHANGE-22. The scoped audit records the original joint age law,
  registered model-time inverses, exact support and measure recovery.
  Publication requires the selected spatial fields, installed study
  and compatibility with the W04 handoff.
- `GL-W38-E2E01-CHANGE-24` depends on CHANGE-13, CHANGE-17 and CHANGE-23.
  Push the original single BP age draw through both registered acquisition
  clocks. Check the exact marginal laws and the fixed gap between the two
  readout times. Replay the archived `1/8` and `3/8` calibration readings
  with the common 950 BP atom and a one-reading `1/1600` shift as a zero-mass
  control. Record the named audit and source pins with the local chronology
  evidence. Candidate-bound spatial fields and installed study replay remain open.
- `GL-W38-E2E01-CHANGE-25` depends on CHANGE-24 and
  `GL-E2E-FORWARD-UQ-REPLAY-POSITIVE`. Use the original FEM request and
  forcing registration checked by the existing forward replay. Identify
  its real load almost everywhere on each selected triangle, then
  integrate using the exact area of each cell. Replay the archived loads
  1 and 2 and total 3/2. Change one mesh coordinate in the separate
  request and require rejection. Record the scoped replay and leave field
  units and installed study binding open.
- `GL-W38-E2E01-CHANGE-26` depends on CHANGE-25 and
  `GL-E2E-FORWARD-UQ-REPLAY-POSITIVE`. Identify the original
  FEM output's L² dual field almost everywhere on each checked triangle.
  Show that its signed offset and cell integrals against the real weak
  gradient give the exact continuum output used by the reservoir proof.
  Replay the archived weights (1, 0) and (0, 1/2), and reject a request
  that changes only the second component on the second cell. Keep
  coordinate and field units and installed study binding open.
- `GL-W38-E2E01-CHANGE-27` depends on CHANGE-24 and CHANGE-26.
  Reopen the original affine source, protocol, scientific context and
  readout CSV. Check the protocol and context attachments, the selected
  model and target identities, the dimensionless output declaration, and
  the exact two-channel readout values and partitions at all four
  model times. Prove every retained time is on the source horizon.
  Reject substitutions for the output unit, model clock and one readout.
  Physical-time calibration, the FEM field units and installed binding
  remain open.
- `GL-W38-E2E01-CHANGE-28` depends on CHANGE-27 and
  `GL-E2E-COUPLED-DYNAMICS-AUDIT`. Reopen the exact archived producer
  history and match its embedded affine source and producer model identity
  to the context. Replay the candidate states and both affine maps.
  Prove that evaluating those maps over the real candidate state gives
  each checked observation at its original time. Refuse an altered map
  offset or a changed producer observation. Retain the original open
  tolerance decision and leave physical calibration and installed binding open.
- `GL-W38-E2E01-CHANGE-29` depends on CHANGE-25, CHANGE-26 and
  CHANGE-28. Bind every real triangle vertex to the same ordered vertex
  in the exact original FEM request. Retain the four decoded boundary
  records and the original dimensionless declaration on each record.
  Replay the original forward proof and a separate request with one
  changed boundary dimension while retaining all coordinates and
  coefficient values. Coordinate, load, gradient and output units need
  further original declarations and physical interpretation.
- `GL-W38-E2E01-CHANGE-30` depends on CHANGE-26 and CHANGE-29.
  Recover the affine cell maps from the exact ordered vertices in the
  FEM request. Apply the verified cell change of variables to the
  continuum output density and retain the original offset and dual
  weights. Replay both maps against the archived coordinates and reject
  a request that reverses the second triangle while preserving its
  vertex set. Keep physical scale and field-unit declarations open.
- `GL-W38-E2E01-CHANGE-31` depends on CHANGE-30. Use the edge matrix
  recovered from each original ordered vertex list. Pull the weak
  gradient covector back with the transpose and the output direction
  back with the inverse. Prove their pairing preserves the continuum
  output, including the signed offset. Run `tools/replay_e2e_forward.py`
  on the archived request and audit the named declarations. Check that
  the reference directions are `(1, 0)` and `(1/2, 0)` and that the
  unchanged second physical direction is unequal to its reference case.
  Physical scale and field-unit declarations still require original inputs.
- `GL-W38-LANG01-SCOPE` selects typed quantity comparison under
  the existing optional frame, coordinate, and temporal context. Start
  with the existing GeoLean typed IR and preserve its pure checking path.
  [Quantity context scope](../release/formal-handoffs/GL-W38-LANG01/local-quantity-context.json)
- `GL-W38-LANG01-CHANGE-01` depends on SCOPE. The existing typed
  comparison requires identical original measure type, frame,
  coordinate, and optional time. Checked evaluation retains typing.
- `GL-W38-LANG01-CHANGE-02` depends on CHANGE-01. The existing
  checked pure entry preserves exact comparison contexts and refuses
  an independently changed original time index.
- `GL-W38-LANG01-CHANGE-03` depends on CHANGE-02. The fixture
  checks exact same-clock and nontemporal comparisons. A changed
  clock or one missing clock is refused independently.
  [Typed context fixture](../tests/lean/accept/TypedQuantityContext.lean)
- `GL-W38-LANG01-CHANGE-04` depends on CHANGE-02 and CHANGE-03.
  Accepted original sourced comparison retains its valid span, actual
  denotation and exact checked contexts.
- `GL-W38-LANG01-CHANGE-05` depends on CHANGE-03 and CHANGE-04.
  The exact original source span admits the comparison. Reversing
  only that source span fails.
- `GL-W38-LANG01-CHANGE-06` depends on CHANGE-03 through CHANGE-05.
  The scoped local audit records five original comparison and span
  declarations with independent adverse controls.
- `GL-W38-LANG01-CHANGE-07` depends on CHANGE-01 and CHANGE-06.
  The existing checked pure interval retains exact quantity contexts
  and numeric denotation.
- `GL-W38-LANG01-CHANGE-08` depends on CHANGE-07. The exact
  original frame, coordinate and clock yield the ordered scaled readings
  4 and 5. A changed clock and reversed readings are refused independently.
- `GL-W38-LANG01-CHANGE-09` depends on CHANGE-04, CHANGE-07 and
  CHANGE-08. The sourced interval theorem retains the exact original
  valid span, endpoint indices, normalized type, and pure denotation.
- `GL-W38-LANG01-CHANGE-10` depends on CHANGE-08 and CHANGE-09.
  The sourced interval returns its exact type and values. Independent
  changes to its source span and endpoint clock fail.
- `GL-W38-LANG01-CHANGE-11` depends on CHANGE-06, CHANGE-09 and
  CHANGE-10. The scoped local audit records eight source-typing and
  evaluation statements and their twelve fixture checks. Exact versioned
  compiler correspondence and compatibility with the W04 handoff remain
  required for publication.
- `GL-W38-PIL01-SCOPE` selects exact formal forecast-issue,
  input-availability, and target-availability chronology. The
  host's custody and authenticated clock evidence remain separate inputs.
  [Clocked availability scope](../release/formal-handoffs/GL-W38-PIL01/local-clocked-availability.json)
- `GL-W38-PIL01-CHANGE-01` depends on SCOPE. The total checker
  compares only the three exact original roles on their common clock.
- `GL-W38-PIL01-CHANGE-02` depends on CHANGE-01. All three original
  role-typed events and common clocks are retained. The input strictly
  precedes the target.
- `GL-W38-PIL01-CHANGE-03` depends on CHANGE-01 and CHANGE-02.
  The original issue chronology passes. Foreign clock, late input,
  and an already available target each fail.
  [Forecast chronology fixture](../tests/lean/accept/ForecastChronologySource.lean)
- `GL-W38-PIL01-CHANGE-04` depends on CHANGE-02 and CHANGE-03.
  The exact ordered original roster preserves all inputs on the same
  clock. The issue-target boundary is independently required.
- `GL-W38-PIL01-CHANGE-05` depends on CHANGE-04. The original
  two-input roster retains its supplied order. A changed second clock
  and an invalid issue-target boundary in an empty roster are refused.
- `GL-W38-PIL01-CHANGE-06` depends on CHANGE-03 through CHANGE-05.
  The scoped local audit records four single-event and ordered-roster
  checks and eight exact fixture theorems. Publication requires authenticated
  original clock and source records and compatibility with the W04 handoff.
- `GL-W39-A01-SCOPE` selects the realized `mean-report/v1` root
  and separate `scicert-proof-request/0.5` request. Reuse the
  original typed graph and the actual mean report denotation.
  [Original report scope](../release/formal-handoffs/GL-W39-A01/local-report-denotation.json)
- `GL-W39-A01-CHANGE-01` depends on SCOPE. An exact requested mean
  report retains both original byte documents, the selected claim,
  and the actual report denotation under its selected assumptions.
- `GL-W39-A01-CHANGE-02` depends on CHANGE-01. The owned report
  decoder retains the actual ordered observations, procedure and exact
  error, center, radius and declared roster bounds.
- `GL-W39-A01-CHANGE-03` depends on CHANGE-01 and CHANGE-02.
  The owned byte entry recovers the exact checked observed arithmetic
  and proves that the real recorded average equals the original center.
- `GL-W39-A01-CHANGE-04` depends on CHANGE-01. Preserve the
  separate request's exact original claim field and parsed formula,
  selected root, source and unique declared assumptions.
- `GL-W39-A01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03. The
  exact original inputs and values are 1/4 and 3/4, and the actual
  observed rule retains center 1/2 and radius two.
  [Original report fixture](../tests/lean/accept/OriginalMeanReport.lean)
- `GL-W39-A01-FIXTURE-NEGATIVE` uses the original positive fixture
  and CHANGE-03. A changed center or smaller radius is structurally
  admitted and independently refused by the observed arithmetic rule.
- `GL-W39-A01-CHANGE-05` depends on CHANGE-01, CHANGE-04 and
  both fixtures. The serialized graph retains its exact root and roster.
  The typed report checks with its explicit procedure assumption.
- `GL-W39-A01-CHANGE-06` depends on CHANGE-04 and CHANGE-05.
  The normal request reader retains its exact original header and
  claim value. The staged fields and typed claim give the same result.
- `GL-W39-A01-CHANGE-07` depends on CHANGE-05 and CHANGE-06.
  The staged request preserves the exact normal byte result, and an
  admitted original certificate exposes the same typed staged fields.
- `GL-W39-A01-CHANGE-08` depends on CHANGE-05 and CHANGE-07.
  The exact original separate request selects the pinned graph, report
  root and procedure premise and retains the original raw report claim.
- `GL-W39-A01-CHANGE-09` depends on CHANGE-07 and CHANGE-08.
  The normal byte decoder reconstructs the exact observed report formula
  and the original root, source and procedure assumption.
- `GL-W39-A01-CHANGE-10` depends on CHANGE-05 and CHANGE-09.
  The normal byte projection is equivalent to checked original raw
  packet admission and exact typed root selection.
- `GL-W39-A01-CHANGE-11` depends on CHANGE-09 and CHANGE-10.
  The original graph projects to exactly the typed report node and
  explicit procedure declaration consumed by the separate request.
- `GL-W39-A01-CHANGE-12` depends on CHANGE-09 through CHANGE-11.
  The exact original packet and separate request build one normal
  certificate and derive the report under its original procedure premise.
- `GL-W39-A01-CHANGE-13` depends on CHANGE-11 and CHANGE-12.
  The same exact original graph refuses a changed typed report and a
  dropped procedure assumption independently.
- `GL-W39-A01-CHANGE-14` depends on both original fixtures,
  CHANGE-12 and CHANGE-13. The local audit binds the exact report
  and separate request, its original explicit procedure premise, and
  the separate adverse controls. Candidate and upstream handoffs remain open.
- `GL-W39-A02-SCOPE` selects the exact checked graph replay and
  the host digest function's retained input preimages.
  [Original graph trust scope](../release/formal-handoffs/GL-W39-A02/local-replay-trust.json)
- `GL-W39-A02-CHANGE-01` depends on SCOPE. Agreement on the exact
  retained preimages preserves the original checked data and typed proof.
- `GL-W39-A02-FIXTURE-POSITIVE` uses SCOPE and CHANGE-01.
  The exact original checked request, original preimages and typed
  proof are retained by a replacement provider agreeing on those bytes.
- `GL-W39-A02-FIXTURE-NEGATIVE` uses the same original fixture.
  Changing only the provider output for the original packet preimage
  rejects through the normal replay.
- `GL-W39-A02-CHANGE-02` depends on CHANGE-01 and both provider
  fixtures. The local audit records exact proof and preimage scope,
  agreement, and one independent mismatch. Current installed provider
  approval and upstream handoffs remain open.
- `GL-W39-A03-SCOPE` selects object and original-byte ingress under
  one exact limits record. Legacy authority and assumption migration
  retain their separate original proof obligation.
  [Ingress correspondence scope](../release/formal-handoffs/GL-W39-A03/local-ingress-correspondence.json)
- `GL-W39-A03-CHANGE-01` depends on SCOPE. The accepted canonical
  object bytes reopen through the original byte entry with the same
  limits, unchanged canonical bytes and exact normalized value.
- `GL-W39-A03-FIXTURE-POSITIVE` uses SCOPE and CHANGE-01.
  Both native ingress paths retain the exact normalized object bytes and
  both independently versioned preimages under the same limits.
- `GL-W39-A03-FIXTURE-NEGATIVE` uses the original positive fixture.
  Tightened byte and node bounds both give matching typed refusals.
- `GL-W39-A03-CHANGE-02` depends on CHANGE-01 and the negative
  fixture. The existing checked migration preserves all receipt fields
  and every downstream receipt predicate.
- `GL-W39-A03-CHANGE-03` depends on CHANGE-02. The exact
  original migration retains every receipt field. Promotion and a
  dropped assumption are refused independently.
- `GL-W39-A03-CHANGE-04` depends on CHANGE-01, CHANGE-03 and
  both ingress fixtures. The local audit records exact matching limits,
  typed refusal outcomes, and complete checked receipt preservation.
  The installed candidate and the W06 and W07 handoffs remain open.
- `GL-W40-A01-SCOPE` selects one fixed verifier and independently
  reviewed versioned profile contract for both origin classes.
  [Profile admission scope](../release/formal-handoffs/GL-W40-A01/local-origin-independent-admission.json)
- `GL-W40-A01-CHANGE-01` depends on SCOPE. The exact profile,
  fixed verifier and authenticated independent reviewer give the same
  admission requirements for either producer origin.
- `GL-W40-A01-CHANGE-02` depends on CHANGE-01. The executable
  check accepts exactly the original matching contract, fixed verifier,
  independent reviewer and selected current host authentication result.
- `GL-W40-A01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-02.
  One exact independently authenticated review admits either producer
  origin through the same checker.
  [Profile admission fixture](../tests/lean/accept/OriginIndependentProfile.lean)
- `GL-W40-A01-FIXTURE-NEGATIVE` uses the original positive
  fixture. A changed semantic record, verifier, producer independence
  or authentication is independently refused.
- `GL-W40-A01-CHANGE-03` depends on CHANGE-01, CHANGE-02 and
  both fixtures. The local audit records origin independence, the exact
  review conditions and four independent refusals. Installed third-party
  approval and `GL-W39-A01-HANDOFF` remain separate prerequisites.
- `GL-W40-LANG01-SCOPE` uses `GL-W40-A01-CHANGE-02` and
  selects SCL-107's independently bound proof consumer, typed target,
  logical foundation and answer slot.
  [Proof consumer scope](../release/formal-handoffs/GL-W40-LANG01/local-proof-consumer-binding.json)
- `GL-W40-LANG01-CHANGE-01` depends on SCOPE and
  `GL-W40-A01-CHANGE-02`. The actual typed proof is carried only
  through the exact admitted profile, request, foundation and slot.
- `GL-W40-LANG01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-01.
  The original exact admitted consumer returns a checked proof of its
  requested bound.
- `GL-W40-LANG01-FIXTURE-NEGATIVE` uses the positive fixture.
  A changed original request, logical foundation, answer slot, typed target
  or profile version is refused independently. The changed target still
  carries a valid proof.
- `GL-W40-LANG01-AUDIT` requires positive and negative replay.
  The local audit records the exact proof binding, independent changed
  fields, and selected GeoLean environment. The independent installed
  consumer and `GL-W39-A01-HANDOFF` are open for the candidate handoff.

- `GL-W40-PIL01-SCOPE` uses the exact admission and proof binding
  from W40-A01 and W40-LANG01. Select an exact rational two-cell transfer
  in one explicitly approved free-surface regime. Require a named domain,
  ordered closure and assumption rosters, and separate current authority.
  [Pilot method scope](../release/formal-handoffs/GL-W40-PIL01/local-pilot-method-admission.json)
- `GL-W40-PIL01-CHANGE-01` uses SCOPE and
  `GL-W40-LANG01-CHANGE-01`. The admission interface requires a proof of
  applicability and the method obligation under the exact regime, domain,
  closure and assumption binding and current host authorization.
- `GL-W40-PIL01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-01.
  Check the computed masses of 7/4 and 5/4 and the admitted proof of
  the exact flux-cap applicability, nonnegativity and conservation.
- `GL-W40-PIL01-FIXTURE-NEGATIVE` uses the positive fixture.
  The original proof cannot authorize a withdrawn scope or changed
  regime, domain, closure or ordered assumption roster. An excessive
  flux lacks the required applicability proof.
- `GL-W40-PIL01-AUDIT` requires positive and negative replay.
  The local audit covers the exact two-cell transfer and its six
  refusal controls. Candidate review still requires
  `GL-W39-A01-HANDOFF`, independent current approval and actual
  scoped applicability and method proofs for the selected regimes.

- `GL-W41-A03-SCOPE` selects the seven fixed solver error channels and
  their signed difference decomposition. Require actual evidence of each
  contribution, including a proof for any zero.
  [Solver error budget scope](../release/formal-handoffs/GL-W41-A03/local-solver-error-budget.json)
- `GL-W41-A03-CHANGE-01` uses SCOPE. Each checked allowance
  covers its actual signed difference. A zero allowance proves zero,
  and an unresolved contribution has no allowance.
- `GL-W41-A03-CHANGE-02` uses CHANGE-01. Check every channel and
  prove that the sum of checked allowances bounds the stated exact
  error decomposition. One unresolved channel prevents total admission.
- `GL-W41-A03-CHANGE-03` uses CHANGE-02. Supply the algebraic
  allowance directly from the original discrete operator, right-hand
  side and exact solution and candidate correspondence. Keep all
  other channel evidence explicit.
- `GL-W41-A03-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03.
  The exact discrete solve proves a radius of 1/2. The full error
  budget proves a radius of 7/8 for the exact difference 5/8.
- `GL-W41-A03-FIXTURE-NEGATIVE` uses the original fixture.
  An unresolved proof for any channel refuses the total. The true
  boundary error cannot have a zero radius. An altered reference cannot
  reuse the original signed decomposition.
- `GL-W41-A03-AUDIT` uses both replays. The local audit binds the
  exact one-coordinate problem and all seven channel results. The
  installed source decomposition, sparse resource measurements and
  W09, W10 and W12 candidate handoffs remain open.

- `GL-W41-A02-SCOPE` selects the original finite IEEE residual enclosure
  and separate solver claim. Use the W08 signed finite decoder and prove a
  squared residual bound through the checked outward upper endpoint.
  [Directed solver enclosure scope](../release/formal-handoffs/GL-W41-A02/local-directed-solver-enclosure.json)
- `GL-W41-A02-CHANGE-01` uses SCOPE and `GL-W08-A01-CHANGE-02`.
  The ordinary original packet checker recovers the signed finite
  rationals, original directed bit equalities and containment.
- `GL-W41-A02-CHANGE-02` uses CHANGE-01. The original squared
  residual is bounded by the exact checked outward upper rational
  squared.
- `GL-W41-A02-CHANGE-03` uses CHANGE-02. Successful original solver
  packet and independent request replay preserve the exact outward
  upper bits and certify the original squared residual.
- `GL-W41-A02-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03.
  The original CSR replay validates both adjacent binary32 words for
  5/3 and proves the squared residual is below the exact outward
  upper endpoint squared. The derived coordinate radius is 5/6.
- `GL-W41-A02-FIXTURE-NEGATIVE` uses the positive fixture.
  A wider nonadjacent lower or upper word, or infinity, is refused by
  the arithmetic gate for the same discrete system and request.
- `GL-W41-A02-AUDIT` uses both replays. The local audit binds the
  original IEEE predicate, proof and fixture outputs. All 15 retained
  solver fixture declarations also pass, including rational replay.
  The installed input and W09, W10 and W12 handoffs remain open.

- `GL-W41-A04-SCOPE` selects independently reconstructed scientific
  assembly with explicit model, mesh, material, load and quantity source
  identities. Keep the original solver replay and all error channels.
  [Scientific assembly scope](../release/formal-handoffs/GL-W41-A04/local-scientific-assembly.json)
- `GL-W41-A04-CHANGE-01` uses SCOPE and `GL-W41-A02-CHANGE-03`.
  Exact model identities, independent assembly and selected full solver
  request are mandatory and preserve all original solver consequences.
- `GL-W41-A04-CHANGE-02` uses CHANGE-01. Ordinary replay supplies
  the full original solver result. The composed replay distinguishes
  its refusals from mismatched scientific assembly.
- `GL-W41-A04-CHANGE-03` uses CHANGE-02. Carry the original affine
  quantity's algebraic error proof and radius computed from the same
  original weights and derived coordinate bound.
- `GL-W41-A04-CHANGE-04` uses CHANGE-03 and `GL-W41-A03-CHANGE-02`.
  The original affine algebraic witness joins individually checked
  scientific error channels under their stated exact decomposition.
  Any unresolved contribution prevents a total result.
- `GL-W41-A04-FIXTURE-POSITIVE` uses SCOPE and CHANGE-04.
  The original two-coordinate assembly and exact affine output 21/11
  bind the independently checked algebraic and total budgets.
- `GL-W41-A04-FIXTURE-NEGATIVE` uses the positive fixture.
  Changes to the model, material, assembled operator, load and quantity
  are refused. An independently valid foreign solve is also refused.
  Withholding geometry evidence prevents the total scientific budget.
- `GL-W41-A04-AUDIT` uses both original replays. The local audit
  records all four original solver and request files, the reconstructed
  affine problem and budget, and seven refusal controls. Candidate
  selection and W09, W10 and W12 handoffs are open.

- `GL-W41-PIL01-SCOPE` selects one implicit exact-rational phase
  transfer with positive elapsed time and nonnegative rate and masses.
  Check the actual residual and independently selected event sequence.
  [Implicit phase transfer scope](../release/formal-handoffs/GL-W41-PIL01/local-implicit-phase-transfer.json)
- `GL-W41-PIL01-CHANGE-01` uses SCOPE. The exact implicit update is
  unique, nonnegative and conservative, and its denominator is at
  least one for every admitted rate and positive duration.
- `GL-W41-PIL01-CHANGE-02` uses CHANGE-01. The candidate proves
  nonnegative phases and conservation, and both phase errors are
  bounded by the declared residual tolerance over the denominator.
- `GL-W41-PIL01-CHANGE-03` uses CHANGE-02. Check the independently
  selected original step, versioned regime, common clock and ordered
  switch roster. Refuse a fixed-rate step with an interior switch.
- `GL-W41-PIL01-CHANGE-04` uses CHANGE-03. Against a nonnegative
  reference with the same total mass, propagate the prior donor error
  and current residual through the exact implicit denominator.
- `GL-W41-PIL01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-04.
  Two consecutive fixed-rate steps preserve the selected switch and
  total 101, with propagated error at most 1/100 in both phases.
- `GL-W41-PIL01-FIXTURE-NEGATIVE` uses the positive fixture.
  The checker refuses insufficient residual tolerance, invalid mass,
  a foreign clock or rate, and three independent switch errors.
- `GL-W41-PIL01-AUDIT` uses both original replays. The local audit
  records the exact two-step phase update and eight refusal controls.
  Independent model, installed candidate, measured resources and W09,
  W10 and W12 handoffs remain open.

- `GL-W42-A01-SCOPE` selects exact original simplex mesh, independently
  prescribed nonzero load, zero-boundary candidate and finite flux
  witness. Prove an actual weak-solution error bound without an exact
  solution input.
  [Oracle-free FEM scope](../release/formal-handoffs/GL-W42-A01/local-oracle-free-fem.json)
- `GL-W42-A01-CHANGE-01` uses SCOPE. Original packet and separate
  claim replay produce a certificate after checking exact problem,
  candidate, witness and radius.
- `GL-W42-A01-CHANGE-02` uses CHANGE-01. The actual checked
  rational flux residual, scaled by the independent original model
  diffusion, is at most the requested radius squared.
- `GL-W42-A01-CHANGE-03` uses CHANGE-02. The same original
  certificate establishes the unique real weak solution and
  requested continuum energy error through the checked geometry
  and coercivity witnesses.
- `GL-W42-A01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03.
  The exact unit-triangle originals prescribe load 3, diffusion 2,
  residual square 3/8, and a proved weak energy radius of 1/2.
- `GL-W42-A01-CHANGE-04` uses CHANGE-03 and the positive fixture.
  Staged replay is equal to ordinary original replay after the two
  independently checked source decodes.
- `GL-W42-A01-FIXTURE-NEGATIVE` uses CHANGE-04 and the positive fixture.
  Original-byte edits to load, candidate, requested radius and flux
  divergence are refused with their exact typed causes.
- `GL-W42-A01-AUDIT` uses both original replays. The local audit records
  the actual coercive weak problem, exact rational residual and four
  original-byte refusals. Installed input and W41-A01 and W38-A01
  handoffs remain open.

- `GL-W42-A02-SCOPE` selects the generic original simplex-mesh replay.
  The same proof applies to every admitted nonempty triangular or
  tetrahedral mesh, with its actual coordinates and cellwise loads.
  [General simplex replay scope](../release/formal-handoffs/GL-W42-A02/local-general-simplex-replay.json)
- `GL-W42-A02-CHANGE-01` uses SCOPE and `GL-W42-A01-CHANGE-04`.
  Original admitted claims have ambient dimension two or three with
  no fixed source cell count.
- `GL-W42-A02-CHANGE-02` uses CHANGE-01. All original cells,
  coordinates and load roster are retained by the actual weak
  problem and the continuum error claim.
- `GL-W42-A02-FIXTURE-POSITIVE` uses SCOPE and CHANGE-02.
  Exact two-tetrahedra originals preserve the distinct loads 3 and 6,
  rational residual squared 1/4, actual translated real vertices,
  unique weak solution and energy bound.
- `GL-W42-A02-FIXTURE-NEGATIVE` uses the positive fixture.
  Wrong ambient dimension, degenerate cell, swapped cell loads and
  an out-of-range pairing index are refused by original byte replay.
- `GL-W42-A02-AUDIT` uses both replays. The local audit records
  the original three-dimensional two-cell geometry, ordered loads,
  weak reliability and four typed refusals. Exact installed input and
  the W41-A01 and W38-A01 handoffs remain open.

- `GL-W42-A03-SCOPE` selects a finite refinement roster and exact
  scalar quantity. Compose separately proved refinement, residual
  discretization, solver and statistical errors on the same law.
  [Refinement QoI coverage scope](../release/formal-handoffs/GL-W42-A03/local-refinement-qoi-coverage.json)
- `GL-W42-A03-CHANGE-01` uses SCOPE. Every checked finite refinement
  difference contributes, together with the finest-state tail and
  original coarse solver error.
- `GL-W42-A03-CHANGE-02` uses CHANGE-01. Match the exact scientific
  context, QoI, ordered original meshes, law, procedure and radii.
  Both mesh indices exist for every accepted step.
- `GL-W42-A03-CHANGE-03` uses CHANGE-02. Every original selected
  contribution enters the pointwise actual QoI enclosure.
- `GL-W42-A03-CHANGE-04` uses CHANGE-03. One actual law and two
  independently checked marginal failure risks give measured coverage
  for the same exact selected QoI.
- `GL-W42-A03-FIXTURE-POSITIVE` uses SCOPE and CHANGE-04.
  The exact three-mesh chain has radius 3/4 and verified coverage at
  least 1/2 under the two-atom law, with one actual failed world.
- `GL-W42-A03-FIXTURE-NEGATIVE` uses the positive fixture.
  The proof refuses a changed original selection, omitted contribution,
  understated original solver allowance or understated same-law risk.
- `GL-W42-A03-AUDIT` uses both replays. The local audit records the
  finite original-radius proof, actual two-atom probability and seven
  independent refusal controls. Exact installed proofs and W41-A01
  and W38-A01 handoffs remain open.

- `GL-W42-A04-SCOPE` selects the retained mixed-boundary two-cell
  FEM report and separate request. Bind the actual selected mesh,
  material, boundary, assembly, measure and continuum QoI.
  [Resolved FEM context](../release/formal-handoffs/GL-W42-A04/local-resolved-fem-context.json)
- `GL-W42-A04-CHANGE-01` uses SCOPE. The same exact selected mesh,
  material, boundary, loads and QoI determine the assembled and
  continuous domains and their volume measure.
- `GL-W42-A04-CHANGE-02` uses CHANGE-01. Both original documents
  are tied to the exact resolved physical context and real enclosures.
- `GL-W42-A04-CHANGE-03` uses CHANGE-02. Both ordinary GeoLean
  solver-FEM proof generators emit and audit the exact resolved
  certificate and its compatible enclosure proof.
- `GL-W42-A04-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03.
  The two retained originals yield exact loads, identity tensors,
  mixed boundary assignments, actual physical volume and continuum QoI.
- `GL-W42-A04-FIXTURE-NEGATIVE` uses the positive fixture.
  The retained runner changes material, boundary or quantity in the
  separate request. The kernel refuses all three under the same
  original report and method labels.
- `GL-W42-A04-AUDIT` uses both original replays. The local audit
  records the exact mixed FEM record, actual measure and continuum
  quantity and three refused original-request substitutions. Exact
  installed originals and W41-A01 and W38-A01 handoffs remain open.

- `GL-W42-SCI01-SCOPE` selects exact overlap remapping between two
  independent one-dimensional component cell grids. Prove weighted
  conservation and positivity, and require separate local error evidence.
  [Conservative cell transfer](../release/formal-handoffs/GL-W42-SCI01/local-conservative-cell-transfer.json)
- `GL-W42-SCI01-CHANGE-01` uses SCOPE. Positive support and exact
  overlap row and column sums establish rational conservation and
  nonnegative receiver means.
- `GL-W42-SCI01-CHANGE-02` uses CHANGE-01. Local receiver accuracy
  requires a separate bound for every positively overlapping donor.
- `GL-W42-SCI01-CHANGE-03` uses CHANGE-02. The actual half-open
  cell widths and intersections realize the computed rational overlap
  measures.
- `GL-W42-SCI01-CHANGE-04` uses CHANGE-03. Check both independently
  selected original grids, exact field and complete overlap partitions.
  The full reported receiver field must match the derived values.
- `GL-W42-SCI01-CHANGE-05` uses CHANGE-04. The actual half-open
  cells are disjoint, and the computed piecewise fields have equal
  real Lebesgue integrals.
- `GL-W42-SCI01-CHANGE-06` uses CHANGE-05. Each real restricted
  donor integral equals receiver width times its checked remap average.
- `GL-W42-SCI01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-06.
  The actual two-source and three-receiver grids give means 2, 4 and 6,
  real mass 8 and middle restricted integral 4.
- `GL-W42-SCI01-FIXTURE-NEGATIVE` uses the positive fixture.
  The proof refuses foreign fields, changed values, invalid geometry,
  uncovered donor volume and a false field with the same total mass.
- `GL-W42-SCI01-AUDIT` uses both replays. The local audit records the
  actual interval measures, global and local integrals and five
  refusal controls. Exact installed inputs, physical reconstruction
  and W41-A01 and W38-A01 handoffs remain open.

- `GL-W42-PIL01-SCOPE` selects periodic equal-width scalar upwind
  transport with exact original width, clock interval, velocity, stencil
  and cell values. Check flux, conservation, positivity and entropy.
  [Scalar finite-volume scope](../release/formal-handoffs/GL-W42-PIL01/local-finite-volume-transport.json)
- `GL-W42-PIL01-CHANGE-01` uses SCOPE. Derive the exact Courant
  number, local flux balance and nonnegative receiver values.
- `GL-W42-PIL01-CHANGE-02` uses CHANGE-01. The exact periodic stencil
  conserves the entire finite sum, and the admitted update dissipates
  quadratic entropy.
- `GL-W42-PIL01-CHANGE-03` uses CHANGE-02. Admit only the exact
  independently selected periodic scalar step and complete computed
  report. Zero source state implies zero outgoing flux.
- `GL-W42-PIL01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-03.
  The actual originally dry cell receives mass 2 with no outgoing
  flux; total mass stays 6 and quadratic entropy falls from 20 to 14.
- `GL-W42-PIL01-FIXTURE-NEGATIVE` uses the positive fixture.
  Refuse bad Courant, zero width, foreign clock, wrong stencil,
  false flux/classification and a different field with the same mass
  and lower entropy.
- `GL-W42-PIL01-AUDIT` uses both original replays. The local audit
  records exact periodic scalar flux, admissibility, mass, entropy
  and seven refused controls. Installed model, actual geometry and
  W41-A01 and W38-A01 handoffs remain open.

- `GL-W43-A01-SCOPE` selects the bounded two-step coupled
  Lotka–Volterra explicit midpoint trajectory. Use the exact finite
  solver stages and compare their continuous interpolant against a
  solution of the declared ODE that stays in the selected box.
  [Nonlinear trajectory scope](../release/formal-handoffs/GL-W43-A01/local-vector-quadratic-trajectory.json)
- `GL-W43-A01-CHANGE-01` uses SCOPE. The exact linear half-stage has
  the two stated endpoints and its continuous derivative supplies the
  actual coupled quadratic defect. The checked box Lipschitz bound
  gives the sup-norm estimate throughout the half-stage.
- `GL-W43-A01-CHANGE-02` uses CHANGE-01. Exact state and clock
  sharing are part of the path indices. Compose the continuous bound
  at each joint and prove it at the terminal and interior times.
- `GL-W43-A01-CHANGE-03` uses CHANGE-02. Assemble four segments
  directly from the two actual decoded RK2 midpoints and endpoints.
  Check the box at each state and use all eight componentwise
  residual bounds to justify the declared defect.
- `GL-W43-A01-CHANGE-04` uses CHANGE-03. Prove that the degree-64
  rational accumulated radius dominates the analytical Grönwall
  envelope up to the final time. Apply it to the actual trajectory.
- `GL-W43-A01-CHANGE-05` uses CHANGE-04. Decode the independent
  trajectory request and the original solver packet. Require the
  complete model, box, clock, scheme, exact endpoint and error cap.
  Export the original correspondence and conditional error proof.
- `GL-W43-A01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-05. The
  retained original request and exact solver stages replay in Lean.
  Both midpoint and state vectors were derived independently. The
  true accumulated radius exceeds 1/4 and fits the original 1/3
  demand at the final state and along the path under the stated premises.
- `GL-W43-A01-FIXTURE-NEGATIVE` uses the positive fixture. Both
  original readers reject a changed quadratic coefficient. The exact
  tags distinguish altered clock, convergence-only input, readable
  wrong midpoint, foreign target and tighter 1/4 radius.
- `GL-W43-A01-AUDIT` uses both original replays. The local record
  pins all source and fixture commits, both original byte artifacts,
  the compiled observations and the verified proof premises. The
  independent model and installed evidence, in-box solution premise,
  and W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-A02-SCOPE` selects a finite two-component affine
  exchange history with independent stage models and original consumed
  interface values. Keep the direct solver, initial and interface
  discrepancy channels separate across the admitted clock.
  [Coupled exchange scope](../release/formal-handoffs/GL-W43-A02/local-coupled-exchange-history.json)
- `GL-W43-A02-CHANGE-01` uses SCOPE. Prove the unique exact
  component equations and bound candidate error from the actual
  consumed values. Retain the absolute coefficient on each previously
  uncertain state and on each admitted interface discrepancy.
- `GL-W43-A02-CHANGE-02` uses CHANGE-01. Propagate the initial,
  solver and interface discrepancy vectors independently through
  both absolute model rows. All channels remain nonnegative and
  their sum bounds the actual two-component error.
- `GL-W43-A02-CHANGE-03` uses CHANGE-02. Compute every reference
  and candidate checkpoint. Use each actual stage output as the
  next candidate input. The reference depends only on the selected
  rows and initial reference state, and all bounds hold throughout.
- `GL-W43-A02-CHANGE-04` uses CHANGE-03. Check the exact
  source-indexed clock, initial field, model and exchange identities
  and complete ordered path. Enforce positive contiguous intervals
  and the selected stage budget before claiming the actual trace.
- `GL-W43-A02-CHANGE-05` uses CHANGE-04. Verify that the full
  reported trace, both fields and all accumulated channels equal the
  computed trace. Enforce the independently selected directional
  cap at every checkpoint.
- `GL-W43-A02-FIXTURE-POSITIVE` uses SCOPE and CHANGE-05. The
  first stale delivery contributes 1/2 without solver residual.
  A later current exchange still inherits 1/4 in each direction.
  Omitting the interface yields 7/4 against the actual error of 2.
- `GL-W43-A02-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  a foreign clock, lost or reordered stages, an independently matched
  gap, an exceeded horizon, a missing interface channel and a cap
  that the dropped channel would falsely satisfy.
- `GL-W43-A02-AUDIT` uses both replays. Pin the source changes,
  both fixtures, the executable acceptance and seven typed refusals.
  Installed source and unit authentication, continuous correspondence,
  long-horizon behavior and W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-A03-SCOPE` selects one verifier entry for the bounded
  RK2 trajectory, original affine forced multirate ODE and finite
  affine exchange history. Apply independent resource selection and
  preserve each native model’s checked constants and proof scope.
  [Registered dynamics replay scope](../release/formal-handoffs/GL-W43-A03/local-registered-dynamics-replay.json)
- `GL-W43-A03-CHANGE-01` uses SCOPE. Check the actual total byte
  lengths and five workload caps independently. Prove exactly when
  the common resource gate admits the data.
- `GL-W43-A03-CHANGE-02` uses CHANGE-01 and W43-A02-CHANGE-05.
  Decode the exchange identities, exact consumed and produced values,
  and all reported checkpoint channels through the owned wire parser.
- `GL-W43-A03-CHANGE-03` uses CHANGE-02. Check the original forced
  multirate solve against the independently selected model, complete
  schedule and forcing, observations and bounds. Reuse its actual
  continuous enclosure theorem under the selected assumptions.
- `GL-W43-A03-CHANGE-04` uses CHANGE-03 and W43-A01-CHANGE-05.
  Dispatch all three original-byte methods through the same public
  entry. The type of the result preserves exact branch semantics,
  constants and the checked budget for its original input.
- `GL-W43-A03-FIXTURE-POSITIVE` uses SCOPE and CHANGE-04. Replay
  all three original inputs through the common entry. The observed
  byte and workload counts agree with independent expectations, as
  do the endpoint, continuous and exchange results.
- `GL-W43-A03-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  each independently lowered resource dimension, a replaced model,
  an insufficient output radius, a substituted profile, an omitted
  interface channel, and unexpected original data.
- `GL-W43-A03-AUDIT` uses both original replays. Pin four original
  byte documents, source, the checked workloads, six positive results
  and ten refusal checks. Independent installed resource measurements,
  scientific premises and W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-SCI01-SCOPE` selects a finite periodic upwind split with
  a stiff implicit quadratic reaction, conservatively stored product,
  and algebraic concentration under a boundary volume reset. Keep
  the spatial step, exact local implicit equation, subcycle clock and
  original declarations linked.
  [Reactive transport scope](../release/formal-handoffs/GL-W43-SCI01/local-quadratic-reactive-transport.json)
- `GL-W43-SCI01-CHANGE-01` uses SCOPE. The implicit scalar balance
  represents the declared duration, volume, concentration and rate.
  Prove the actual rational residual encloses mobile mass error
  without a restriction on the implicit reaction size.
- `GL-W43-SCI01-CHANGE-02` uses CHANGE-01. Construct the unique
  nonnegative real root, prove consumption does not increase mobile
  mass, and establish the exact stored product and concentration.
- `GL-W43-SCI01-CHANGE-03` uses CHANGE-02. Admit exact pre- and
  post-step concentration, phase nonnegativity, total balance and
  residual cap. Propagate both incoming mass errors to all three
  actual variables of the real reaction reference.
- `GL-W43-SCI01-CHANGE-04` uses CHANGE-03. Check exact boundary
  clock and reset identity, from and to volumes, and the prepared
  algebraic concentration. Both original masses and their total are
  preserved across the reset.
- `GL-W43-SCI01-CHANGE-05` uses CHANGE-04. Require the exact
  selected source and model and event for each observed substep.
  Its verified actual state advances the clock, preserves total
  mass and propagates the real model error.
- `GL-W43-SCI01-CHANGE-06` uses CHANGE-05. Check all consecutive
  substeps against the selected schedule, maximum count and final
  clock. Construct the real reference trajectory and carry the
  three accumulated errors and mass total to its endpoint.
- `GL-W43-SCI01-CHANGE-07` uses CHANGE-06 and W42-PIL01-CHANGE-03.
  Bind each stiff subcycle to the exact post-transport amount, old
  product stock and independent prior volume. Its real split reference
  starts at that computed state and proves the propagated bound.
- `GL-W43-SCI01-CHANGE-08` uses CHANGE-07. Verify original transport,
  all selected cells and exact terminal field. The full grid conserves
  mass, and each actual output has a real reference enclosure for the
  stated split-discretization scope.
- `GL-W43-SCI01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-08. Replay
  both exact transported cells and the checked implicit subcycles.
  Total mass remains 22. The actual first-cell concentration error
  of 1/32 is within its independently derived bound 25/256.
- `GL-W43-SCI01-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  changed spatial report or initial mass, absent or shifted volume
  reset, stale concentration, foreign rate, missed or excessive
  subcycles, insufficient residual cap and foreign terminal field.
- `GL-W43-SCI01-AUDIT` uses both original replays. Pin the actual
  finite split path, real nonlinear and algebraic enclosure, total
  mass and ten controls. Scientific original inputs, continuum and
  splitting error, and W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-SCI02-SCOPE` selects two-cell coarse graining for the
  same implicit quadratic reaction and common positive volume. Carry
  prior unresolved variation into a uniform closure interval and
  certify the average concentration and conserved product.
  [Quadratic closure scope](../release/formal-handoffs/GL-W43-SCI02/local-quadratic-reaction-coarse-graining.json)
- `GL-W43-SCI02-CHANGE-01` uses SCOPE and W43-SCI01-CHANGE-02.
  Derive the original two-cell reaction total and conservation. The
  unresolved difference has an exact recurrence and bounded magnitude.
- `GL-W43-SCI02-CHANGE-02` uses CHANGE-01. Use the retained
  original spread to compute the uniform closure interval, and
  reconstruct actual mean concentration from aggregate mass and volume.
- `GL-W43-SCI02-CHANGE-03` uses CHANGE-02. The actual reduced
  residual plus closure uncertainty bounds both aggregate masses.
  Exact conservation and reconstruction carry it to stored product
  and the average concentration observable.
- `GL-W43-SCI02-CHANGE-04` uses CHANGE-03. Verify the independent
  original model, state and retained prior spread, and enforce the
  declared duration, coefficient and initial support. Recompute all
  errors and check the exact reported concentration and useful radius.
- `GL-W43-SCI02-CHANGE-05` uses CHANGE-04. Construct the actual real
  reference for every compatible prior. The same reported bound and
  selected maximum enclose every compatible resolved endpoint.
- `GL-W43-SCI02-FIXTURE-POSITIVE` uses SCOPE and CHANGE-05. The
  same report encloses both compatible resolved means, 3/2 and 125/82,
  and retains the independent solver, closure and concentration errors.
- `GL-W43-SCI02-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  foreign or erased memory, out-of-domain duration, coefficient or
  spread, discarded variance or product, substituted concentration,
  and an insufficient requested error.
- `GL-W43-SCI02-AUDIT` uses both original replays. Pin the exact
  source, two verified fine outcomes and ten refusal controls.
  Physical source authority, broader reduction and W41-A01 and W42-A03
  handoffs remain open.

- `GL-W43-SCI03-SCOPE` selects a two-regime duration-weighted
  response mean with exact change point and separate local transient
  and discretization bounds. Keep endpoint and boundary jump claims
  tied to their own evidence.
  [Regime window scope](../release/formal-handoffs/GL-W43-SCI03/local-regime-window-statistics.json)
- `GL-W43-SCI03-CHANGE-01` uses SCOPE. Prove exact adjacent real
  interval mean composition with both selected durations and an
  independent error on each side of the transition.
- `GL-W43-SCI03-CHANGE-02` uses CHANGE-01. The admitted scalar
  signal solves the selected linear decay equation. Local spin-up
  uses its own exact origin and positive margin, and the verified
  rational transient decreases with elapsed start and window length.
- `GL-W43-SCI03-CHANGE-03` uses CHANGE-02. Translate each local
  mean to physical time. The separately established bias of the
  actual physical signal adds to its own checked transient.
- `GL-W43-SCI03-CHANGE-04` uses CHANGE-03. Check exact adjacent
  supports and the new startup origin at the change. The weighted
  report retains independent transient and bias and bounds the real
  integral mean under the selected local evidence.
- `GL-W43-SCI03-CHANGE-05` uses CHANGE-04. The original endpoint
  retains its own pointwise decay and supported bias. The original
  transition compares two actual one-sided limits with separate bounds.
- `GL-W43-SCI03-CHANGE-06` uses CHANGE-05. The public entry
  binds independent original target and report kind. Each result
  requires its exact physical evidence and own error check.
- `GL-W43-SCI03-FIXTURE-POSITIVE` uses SCOPE and CHANGE-06. The
  actual response is 2 on one unit and 6 on three units. The true
  mean 5, endpoint 6 and one-sided jump 4 each pass their own
  proof. The mean retains transient 5/16 and bias 7/16.
- `GL-W43-SCI03-FIXTURE-NEGATIVE` uses the positive fixture. Exact
  failures distinguish wrong report kind, foreign quantity, gap,
  stale origin, false weighting or bias or jump and tight radius.
- `GL-W43-SCI03-AUDIT` uses both replays. Pin the scalar decay,
  the three real targets and their exact proof scopes, and eleven typed
  refusal checks. Installed original assumptions, coupled historical
  compatibility, and W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-PIL01-SCOPE` selects one finite bidirectional
  source-to-reservoir link. Keep exact clock, lag, original pulse and
  in-flight stock separate from the two settled reservoirs.
  [Bidirectional transport scope](../release/formal-handoffs/GL-W43-PIL01/local-two-reservoir-transit.json)
- `GL-W43-PIL01-CHANGE-01` uses SCOPE. Dispatch and exact receipt
  conserve settled and original in-flight mass in each direction.
- `GL-W43-PIL01-CHANGE-02` uses CHANGE-01. Require the exact
  route, positive lag, monotone clock, no skipped due arrival,
  sufficient stock and matched outstanding receipt.
- `GL-W43-PIL01-CHANGE-03` uses CHANGE-02. Execute the actual
  event checks with exact typed outcomes. Unique pending and prior
  dispatch identities survive all steps, and receipt removes the
  one original pending identity.
- `GL-W43-PIL01-CHANGE-04` uses CHANGE-03. Compose all ordered
  events from the original opening. Preserve exact mass, stock
  nonnegativity, prior identity and chronology.
- `GL-W43-PIL01-CHANGE-05` uses CHANGE-04. Check independent
  original clock, opening, routes and complete roster. At the exact
  inclusive close, retain all future cargo and verify the full report.
- `GL-W43-PIL01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-05. The
  shorter return settles first; the later outward arrival raises
  the stock from 2 to 7 and funds a return of 6. Total 16 includes
  3 still in flight after the exact closing time.
- `GL-W43-PIL01-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  foreign originals, route or lag, backwards or skipped delivery,
  premature or duplicated dispatch, changed amount, false close,
  exceeded budget and omission with a preserved claimed total.
- `GL-W43-PIL01-AUDIT` uses both original replays. Pin exact source,
  conserved total 16 with in-flight stock 3, custody and twelve
  refusal controls. Adopted operator evidence, broader coupled
  processes and the W41-A01 and W42-A03 handoffs remain open.

- `GL-W43-LANG01-SCOPE` selects the SCL-115 smooth nontemporal
  scalar quadratic derivative. Bind primal and variable, exact
  domain and normalized unit, and separate the forward and derivative
  approximation obligations.
  [Analytic derivative scope](../release/formal-handoffs/GL-W43-LANG01/local-derivative-meaning.json)
- `GL-W43-LANG01-CHANGE-01` uses SCOPE. The original quadratic
  has the computed affine ordinary derivative by the kernel proof.
  Its actual derivative is unique at every selected coordinate.
- `GL-W43-LANG01-CHANGE-02` uses CHANGE-01. Compute exact separate
  forward and derivative radii and prove both real bounds throughout
  the admitted closed domain.
- `GL-W43-LANG01-CHANGE-03` uses CHANGE-02. Bind exact original
  model, variable, normalization, domain, derivative notion and
  analytic approximation. Derive the output-per-variable dimensions
  and type the three explicit nonapplicable evidence slots.
- `GL-W43-LANG01-CHANGE-04` uses CHANGE-03. The two original
  decoders retain both scientific declarations and independent limits.
  Their proof binds the exact request and submitted byte documents.
- `GL-W43-LANG01-CHANGE-05` uses CHANGE-04. Check exact scope,
  both analytic derivative forms, computed errors and independent
  requested limits. The result supplies both real derivative proofs
  and uniform bounds on the full original domain.
- `GL-W43-LANG01-FIXTURE-POSITIVE` uses SCOPE and CHANGE-05. Both
  independently retained original documents decode. The true forward
  and derivative errors attain 1/100 and 1/5, respectively.
- `GL-W43-LANG01-FIXTURE-NEGATIVE` uses the positive fixture. Refuse
  borrowed forward tolerance, false derivative form and lost error,
  changed source or interval, unsupported notion or approximation,
  wrong dimensions and fabricated or missing applicability.
- `GL-W43-LANG01-AUDIT` uses both original replays in the SCL-115
  profile. Pin both original byte documents, the actual derivative
  witnesses and fourteen controls. Separate SCL-116, SCL-117 and DF04
  profiles and installed candidate handoffs remain open.

- `GL-W43-LANG01-LIMITS-SCOPE` uses the SCL-115 local audit as its
  checkpoint. Select the SCL-116 exact regulator/cutoff observable
  and a separate nontemporal static coupled equation. Keep finite
  evaluation and both limit orders distinct.
  [Regulated observable scope](../release/formal-handoffs/GL-W43-LANG01/local-model-relation-limits.json)
- `GL-W43-LANG01-LIMITS-CHANGE-01` uses LIMITS-SCOPE. The actual
  exact response has distinct inner limits for fixed finite cutoff
  and fixed positive regulator. Rational values realize the same law.
- `GL-W43-LANG01-LIMITS-CHANGE-02` uses LIMITS-CHANGE-01. Each
  order has actual inner and outer filter meaning. Their unique
  values are zero and one, respectively.
- `GL-W43-LANG01-LIMITS-CHANGE-03` uses LIMITS-CHANGE-02. Solve the static
  sum-and-difference equations over the reals. Prove the candidate is the
  unique witness when the optional independent left pin agrees, and prove
  infeasibility otherwise.
- `GL-W43-LANG01-LIMITS-CHANGE-04` uses LIMITS-CHANGE-03. Bind source,
  target, observable map, regime, assumptions and matching proof authority
  to the exact finite, iterated or static relation. Require explicit scope
  for truncation and correlated remainder.
- `GL-W43-LANG01-LIMITS-CHANGE-05` uses LIMITS-CHANGE-04. Decode the original
  selected declaration and original submitted report with exact field
  sets, tags and rationals. Export proof-bearing replay through GeoLean.
- `GL-W43-LANG01-LIMITS-CHANGE-06` uses LIMITS-CHANGE-05. Replay five
  original pairs for the finite half, both limit orders, the static
  half-and-half solution and the incompatible pin. Check each real result.
- `GL-W43-LANG01-LIMITS-CHANGE-07` uses LIMITS-CHANGE-06. Alter original
  order, authority, observable, regime, remainder, time and static results.
  Require the expected refusal for each of fifteen controls.
- `GL-W43-LANG01-LIMITS-AUDIT` uses LIMITS-CHANGE-07. The
  [model relation evidence ledger](../release/formal-handoffs/GL-W43-LANG01/local-model-relation-limits.json)
  pins all five accepted byte pairs, their exact context documents, fifteen
  typed refusals and the independent finite, ordered-limit and static proofs.
  Formal installed correspondence and assessed remainder models remain open.
- `GL-W43-LANG01-HORIZON-SCOPE` uses LIMITS-AUDIT. Scope SCL-117 to the
  same-initial zero trajectory, uniform invariant-law average and distinct
  exact transition and history evidence under the normalized doubling map.
  The [horizon evidence ledger](../release/formal-handoffs/GL-W43-LANG01/local-long-horizon-targets.json)
  states the inputs and remaining formal dependencies.
- `GL-W43-LANG01-HORIZON-CHANGE-01` uses HORIZON-SCOPE. The rational
  modulo step and every exact selected orbit agree with the real unit
  circle map. The canonical scalar observation at initial zero is always zero.
- `GL-W43-LANG01-HORIZON-CHANGE-02` uses HORIZON-CHANGE-01. Prove
  normalized Haar invariance and its one-half angular mean, including at
  every iterate when the initial law is uniform.
- `GL-W43-LANG01-HORIZON-CHANGE-03` uses HORIZON-CHANGE-02. The finite
  history agrees at every selected real orbit step. The threshold checker
  returns an exact first hit offset or proves the whole window stayed below.
- `GL-W43-LANG01-HORIZON-CHANGE-04` uses HORIZON-CHANGE-03. Bind model,
  observable, initial or law, exact metric, transient policy and proof
  authority. Enforce the independent finite-work cap, then prove each
  accepted report has its own selected real meaning.
- `GL-W43-LANG01-HORIZON-CHANGE-05` uses HORIZON-CHANGE-04. The strict
  original decoder binds both documents, the caller's work cap and the
  selected proof-bearing result through the public library.
- `GL-W43-LANG01-HORIZON-CHANGE-06` uses HORIZON-CHANGE-05. Five
  original pairs distinguish exact zero orbit, uniform mean, quarter-state
  history, first hit and trimmed no-hit. Audit the original semantics.
- `GL-W43-LANG01-HORIZON-CHANGE-07` uses HORIZON-CHANGE-06. Eighteen
  adverse originals refuse changed target, observable, initial, threshold,
  window, report, authority or law. Exercise the independent step cap.
- `GL-W43-LANG01-HORIZON-AUDIT` uses HORIZON-CHANGE-07. The
  [doubling-map evidence ledger](../release/formal-handoffs/GL-W43-LANG01/local-long-horizon-targets.json)
  pins the five accepted originals, context references, eighteen
  typed refusals and the real orbit, volume and finite-window proofs.
  Installed correspondence and general mixing or model evidence remain open.
- `GL-W43-LANG01-HORIZON-FIX-01` uses HORIZON-AUDIT. Resolve the public
  import collision by using GeoLean's existing Foundation Haar uniqueness
  theorem for the invariant law. The umbrella build and all five original
  successes and eighteen refusals pass at the corrected source.

- `GL-W43-LANG01-DF04-SCOPE` uses HORIZON-AUDIT, LIMITS-AUDIT and
  GL-W43-A03-AUDIT. The [schedule ledger](../release/formal-handoffs/GL-W43-LANG01/local-scientific-schedule.json)
  identifies the independent model, method and attempt inputs, planned
  sequence and release dependencies.
- `GL-W43-LANG01-DF04-CHANGE-01` uses DF04-SCOPE. Exact temporal and
  static inputs are distinct. A temporal schedule pins its original clock
  and initial source and spans the selected positive contiguous horizon.
- `GL-W43-LANG01-DF04-CHANGE-02` uses DF04-CHANGE-01. Check the exact
  two directed links and compatible observable, unit and chart. The
  original nested rational matrix denotes the same affine vector update.
- `GL-W43-LANG01-DF04-CHANGE-03` uses DF04-CHANGE-02. The selected
  stage keys, directed link identities and initial source reach the
  shared coupled replay. Its checkpoints prove the nested reference
  recurrence and exact original error channels under an independent budget.
- `GL-W43-LANG01-DF04-CHANGE-04` uses DF04-CHANGE-03. Check the ordered
  attempt slots, all original draw and solver outcomes and separate work
  caps. Preserve original solver failures and failures before draw capture.
- `GL-W43-LANG01-DF04-CHANGE-05` uses DF04-CHANGE-04. A completed statistic
  uses the checked terminal response and numerical budget. Failed solves
  retain original draws and use full-support fallback. A missing original
  draw produces an explicit incomplete result.
- `GL-W43-LANG01-DF04-CHANGE-06` uses DF04-CHANGE-05. Prove that the
  reported interval includes every original attempt in its denominator.
  A separate coverage theorem uses the selected law and risk premises.
- `GL-W43-LANG01-DF04-CHANGE-07` uses DF04-CHANGE-06. The independent
  strict byte decoder retains exact separated time or static scope and
  the selected model inputs, budgets and attempt plan.
- `GL-W43-LANG01-DF04-CHANGE-08` uses DF04-CHANGE-07. Strict replay
  decodes exact submitted attempt and checkpoint histories. Dependent
  evidence retains every original and the selected typed dispatch.
- `GL-W43-LANG01-DF04-CHANGE-09` uses DF04-CHANGE-08. Four exact original
  cases retain the temporal stale exchange and both failure patterns,
  plus separate real static feasibility. Audit independent numeric outcomes.
- `GL-W43-LANG01-DF04-CHANGE-10` uses DF04-CHANGE-09. Replay twenty-one
  refused horizon, port, initial, exchange, attempt, effects, resource,
  law and output changes, keeping all four original successes.
- `GL-W43-LANG01-DF04-AUDIT` uses DF04-CHANGE-10. The
  [schedule evidence ledger](../release/formal-handoffs/GL-W43-LANG01/local-scientific-schedule.json)
  pins the four original outcomes and twenty-one refusals. The observed
  final interface discrepancy is 1/16. The realization includes both
  attempts and the conditional law premise stays explicit.
- `GL-W44-A01-SCOPE` uses the DF04 local checkpoint and inventories
  the general real-valued, sequential, dependent, conformal and rare-event
  methods. The [statistical family ledger](../release/formal-handoffs/GL-W44-A01/local-general-statistical-families.json)
  records each existing owner, the remaining gap and the formal prerequisites.
- `GL-W44-A01-DEPENDENCE-CHANGE-01` uses W44-A01-SCOPE. The exact
  registered use list and unique charged rows denote the same union on
  one arbitrary probability law. Each proved marginal pays once.
- `GL-W44-A01-DEPENDENCE-CHANGE-02` uses DEPENDENCE-CHANGE-01. The
  selected failure union is measurable. Check the exact conservative risk
  bound and its complement under the common-law premises.
- `GL-W44-A01-DEPENDENCE-CHANGE-03` uses DEPENDENCE-CHANGE-02. Strict
  original request and report replay retains each source identity and the
  conditional common-law interpretation through GeoLean.
- `GL-W44-A01-DEPENDENCE-CHANGE-04` uses DEPENDENCE-CHANGE-03. Original
  replay counts the repeated left-tail event once. The certified continuous
  exact success is 17/20, less than the product of marginal successes.
- `GL-W44-A01-DEPENDENCE-CHANGE-05` uses DEPENDENCE-CHANGE-04. Eleven
  original controls reject duplicated or omitted risk, different original
  law or marginal, a false product and unsupported report authority.
- `GL-W44-A01-DEPENDENCE-AUDIT` uses DEPENDENCE-CHANGE-05. Pin the exact
  independent requests, marginal warrants and source-bound continuum
  proof. The joint success is 17/20 and the inflated product is 171/200.
- `GL-W44-A01-RARE-SCOPE` uses DEPENDENCE-AUDIT. Specify event-local
  change of measure, square-integrable unbounded weights and the exact
  scope of the numerical and conditional probability guarantees in the
  [rare-event evidence ledger](../release/formal-handoffs/GL-W44-A01/local-unbounded-importance.json).
- `GL-W44-A01-RARE-CHANGE-01` uses RARE-SCOPE. The exact event-target
  restriction is the proposal with its finite density. Prove local
  support and its real expected weight equals the target probability.
- `GL-W44-A01-RARE-CHANGE-02` uses RARE-CHANGE-01. Each actual product
  projection retains its square moment, expectation and variance under
  the explicitly independent proposal law.
- `GL-W44-A01-RARE-CHANGE-03` uses RARE-CHANGE-02. The finite sample
  mean is square integrable with the exact target expectation and the
  single-draw variance divided by the positive count.
- `GL-W44-A01-RARE-CHANGE-04` uses RARE-CHANGE-03. Chebyshev and exact
  per-draw enclosures prove the same bound for the clipped interval under
  the selected probability law and the moment premise.
- `GL-W44-A01-RARE-CHANGE-05` uses RARE-CHANGE-04. The typed original
  scope carries target, proposal, event, density, moment and enclosure.
  Recompute the exact declared bound before using the conditional proof.
- `GL-W44-A01-RARE-CHANGE-06` uses RARE-CHANGE-05. Public replay binds
  the original independent request and exact mathematical risk report
  to the proved conditional meaning.
- `GL-W44-A01-RARE-CHANGE-07` uses RARE-CHANGE-06. The original
  realized interval preserves every ordered bracket, exact clipping and
  a distinct empty outcome from a conditional risk report.
- `GL-W44-A01-RARE-CHANGE-08` uses RARE-CHANGE-07. The continuous
  proposal and target normalize exactly, and the target's selected event
  restriction has the proved power-law density.
- `GL-W44-A01-RARE-CHANGE-09` uses RARE-CHANGE-08. Integrate the exact
  indicator and its square. The selected continuous event probability is
  1/8 and the proposal second moment is 9/32.
- `GL-W44-A01-RARE-CHANGE-10` uses RARE-CHANGE-09. For every finite
  bound, a positive proposal interval has strictly larger weights.
- `GL-W44-A01-RARE-CHANGE-11` uses RARE-CHANGE-10. Original replay
  verifies risk 9/256 for the continuous proposal. The separate numerical
  reports replay a closed and an empty realized interval with exact weights.
- `GL-W44-A01-RARE-CHANGE-12` uses RARE-CHANGE-11. Eighteen original
  controls reject altered evidence, impossible risk, incorrect observation
  custody, false clipping and wrong authority.
- `GL-W44-A01-RARE-AUDIT` uses RARE-CHANGE-12. Pin all exact selected
  and submitted originals. The continuum weights have a second moment
  of 9/32 and exceed each finite cap on a positive proposal set. The
  conditional risk is 9/256, with a separate realized interval.
- `GL-W44-A01-BOUNDED-SCOPE` uses RARE-AUDIT. Review the existing
  original bounded-real risk witness and prove an independent non-atomic
  reference under its own exact acquisition law and numerical enclosure.
  The [bounded-real ledger](../release/formal-handoffs/GL-W44-A01/local-bounded-real.json)
  records the existing typed proof-program route and prerequisites.
- `GL-W44-A01-BOUNDED-CHANGE-01` uses BOUNDED-SCOPE. Direct replay
  verifies the original independent claim and original witness. Its
  certificate reuses the existing general coverage proof.
- `GL-W44-A01-BOUNDED-CHANGE-02` uses BOUNDED-CHANGE-01. The continuous
  product coordinates have support [0,1], mean 1/2 and no atoms. The
  recorded positive offset is exactly the numerical error.
- `GL-W44-A01-BOUNDED-CHANGE-03` uses BOUNDED-CHANGE-02. Apply the
  retained typed original proof to the exact non-atomic continuous
  sample, with positive declared numerical error and exact risk.
- `GL-W44-A01-BOUNDED-CHANGE-04` uses BOUNDED-CHANGE-03. Twelve original
  controls refuse changed scope, malformed source and missing numerical or
  statistical evidence while preserving the continuous result.
- `GL-W44-A01-BOUNDED-AUDIT` uses BOUNDED-CHANGE-04. The two exact
  originals match the retained proof-program leaf. The new standalone
  proof applies to the continuous sample with numerical error 1/1000,
  total radius 51/1000 and risk 1/20 under its verified law.
- `GL-W44-A01-BUILD-FIX-01` uses RARE-AUDIT and BOUNDED-AUDIT. Add the
  two continuous reference modules to the normal statistical examples
  build. Verify both original fixture replays on the standard load path.

- `GL-W44-A01-SEQUENCE-SCOPE` uses BOUNDED-AUDIT. Audit the existing
  predictable-variance proof route and define the exact original
  sequence, stopping, law and numerical witness scope in the
  [predictable-variance ledger](../release/formal-handoffs/GL-W44-A01/local-predictable-sequence.json).
- `GL-W44-A01-SEQUENCE-CHANGE-01` uses SEQUENCE-SCOPE. The exact
  law, filtration and process are shared with the geometric variance
  declaration. Separate all-times and stopping proofs require the selected
  original scope and exact mathematical premises.
- `GL-W44-A01-SEQUENCE-CHANGE-02` uses SEQUENCE-CHANGE-01. The public
  source replay retains both strict original byte documents through the
  typed variance claim and exact selected goal.
- `GL-W44-A01-SEQUENCE-CHANGE-03` uses SEQUENCE-CHANGE-02. The first
  continuous observation is nonconstant. Its centered moment and later
  conditional zero moments hold in the exact original filtration.
- `GL-W44-A01-SEQUENCE-CHANGE-04` uses SEQUENCE-CHANGE-03. The exact
  threshold rule is a valid stopping time with two half-mass branches.
  Its first three proxy sums and confidence radii are independently proved.
- `GL-W44-A01-SEQUENCE-CHANGE-05` uses SEQUENCE-CHANGE-04. Both exact
  original reports replay with the same verified continuous process and
  the independently registered stopping rule.
- `GL-W44-A01-SEQUENCE-CHANGE-06` uses SEQUENCE-CHANGE-05. Fourteen
  original controls refuse wrong temporal authority, risk, variance,
  output type or source identity. Both original proofs remain valid.
- `GL-W44-A01-SEQUENCE-AUDIT` uses SEQUENCE-CHANGE-06. The exact
  original all-times and stopped certificates both apply at risk 1/20.
  The valid threshold rule stops at zero or two with probability 1/2 each.
- `GL-W44-A01-CONFORMAL-SCOPE` uses SEQUENCE-AUDIT. Bind exact original
  training, calibration, test and exchangeable score law to the existing
  rank and cutoff theorems. The [split-conformal ledger](../release/formal-handoffs/GL-W44-A01/local-split-conformal.json)
  specifies the tied and full-set original references and controls.
- `GL-W44-A01-CONFORMAL-CHANGE-01` uses CONFORMAL-SCOPE. Exact disjoint
  original roles and the original exchangeable-score and error-premise
  interpretation support the general conditional risk theorem.
- `GL-W44-A01-CONFORMAL-CHANGE-02` uses CONFORMAL-CHANGE-01. The checked
  exact ordered originals, tied cutoff or full-set rank, and both
  numerical error margins characterize membership in the observed region.
- `GL-W44-A01-CONFORMAL-CHANGE-03` uses CONFORMAL-CHANGE-02. Separate
  original-byte replay retains exact documents and typed mismatches for
  both the conditional risk and observed region.
- `GL-W44-A01-CONFORMAL-CHANGE-04` uses CONFORMAL-CHANGE-03. The
  continuous shared-draw score law is atomless in each coordinate,
  exchangeable, and has an empty exact failure event with the chosen
  predictor and registered error budgets.
- `GL-W44-A01-CONFORMAL-CHANGE-05` uses CONFORMAL-CHANGE-04. Four
  original replays cover both report kinds for the tied finite interval
  and the full-set rank. The exact numerical region and continuous
  conditional coverage follow from the checked originals.
- `GL-W44-A01-CONFORMAL-CHANGE-06` uses CONFORMAL-CHANGE-05. Twenty-five
  typed controls refuse source reuse, reordered or missing originals,
  altered risk, cutoff and region, and promotion to fixed-target coverage.
- `GL-W44-A01-CONFORMAL-AUDIT` uses CONFORMAL-CHANGE-06. All thirteen
  original documents match the retained candidate. Independent rational
  arithmetic gives the tied range [11/50, 39/50]. Four original positives
  and 25 typed refusals passed. Actual-study sampling stays open.
- `GL-W44-A02-SCOPE` selects the parameter-indexed procedure. The
  [complete-execution ledger](../release/formal-handoffs/GL-W44-A02/local-complete-execution.json)
  assigns the parameter-indexed law, all-execution risk theorem, observed
  and conditional wire reports, continuous counterexample and audit.
- `GL-W44-A02-CHANGE-01` uses A02-SCOPE. The selected nonempty parameter
  space carries one law and typed target per parameter. Each complete
  execution retains ordinary, fallback and typed failure branches. Every
  typed failure lies in the common declared execution envelope.
- `GL-W44-A02-CHANGE-02` uses A02-CHANGE-01. The proved measurable
  common success event simultaneously covers all complete executions on
  each declared parameter law. The failure union is bounded by the exact
  sampling and execution total. Fixed-target membership has its own proof.
- `GL-W44-A02-CHANGE-03` uses A02-CHANGE-02. Public replay checks the
  original risk and observed-report formats separately. Observed replay
  retains the exact parameter, input, attempt, endpoints or typed failure.
- `GL-W44-A02-CHANGE-04` uses A02-CHANGE-03. Each real unit-interval
  parameter induces a shifted continuous observation law. The ideal
  interval misses with mass 1/4, and the fixed data-dependent interruption
  rule contributes at most 1/4. All three execution kinds satisfy the contract.
- `GL-W44-A02-CHANGE-05` uses A02-CHANGE-04. Four original replays retain
  the conditional total risk 1/2, the ordinary interval excluding its fixed
  target 1/2, the conservative fallback and the interrupted execution.
- `GL-W44-A02-CHANGE-06` uses A02-CHANGE-05. Twenty-two typed controls
  reject scope substitutions, malformed or overspent risk, reversed
  endpoints, omitted failure information and claimed realized membership.
- `GL-W44-A02-LOCAL-AUDIT` uses A02-CHANGE-06. Twenty exact originals
  establish the mathematical selection and four original replays. The
  closed observed interval [5/8, 11/8] excludes its fixed target 1/2.
  All 22 typed refusal controls passed. Installed handoff remains open.
- `GL-W44-A03-SCOPE` selects adaptive risk accounting across registered
  original data roles, stopping authority and importance-sampling premises.
  The [adaptive risk ledger](../release/formal-handoffs/GL-W44-A03/local-adaptive-risk-use.json)
  gives the proof, source-admission, controls and exact audit steps.
- `GL-W44-A03-CHANGE-01` uses A03-SCOPE. Distinct original protected
  attempts bind every input, method and scientific warrant. Each attempt
  has exactly one selected risk ticket, and its inputs exclude development.
- `GL-W44-A03-CHANGE-02` uses A03-CHANGE-01. A conditional claim issued by
  any enrolled data-dependent selector is covered by the same charged
  original-event union. Reusing an event preserves that union.
- `GL-W44-A03-CHANGE-03` uses A03-CHANGE-02. Registered stopping and
  importance warrants apply only after law, method, original scope and
  exact failure events are bound. Acquired sampling has separate evidence.
- `GL-W44-A03-CHANGE-04` uses A03-CHANGE-03. Original-byte replay retains
  the exact plan, ordered attempts, typed status and unique-ticket risk.
  Issuance must name a completed original attempt.
- `GL-W44-A03-CHANGE-05` uses A03-CHANGE-04. Exact issued and declined
  reports retain three attempts and two risk tickets. The selected failure
  on the continuous reference is 3/20, above both fixed-candidate risks.
- `GL-W44-A03-CHANGE-05-WARRANTS` uses A03-CHANGE-03 and A03-CHANGE-05.
  The original stopped request bounds its exact ticket at 1/20. The
  original continuous importance request bounds its exact ticket at 9/256
  with the correct proposal sample law and measurable failure.
- `GL-W44-A03-CHANGE-06` uses A03-CHANGE-05 and CHANGE-05-WARRANTS.
  Twenty-four typed refusals cover original role, event, ticket, scope,
  support, attempt order, issuance and unsupported sampling conclusions.
- `GL-W44-A03-LOCAL-AUDIT` uses A03-CHANGE-06. Twenty-five source artifacts
  bind the conditional references and attempt outcomes. Two original
  reports, two alternate method formats, 24 typed refusals and both
  exact transport theorems passed. Acquired-study sampling remains open.
- `GL-W44-A04-BOUND-SCOPE` selects the candidate, original law, procedure,
  selector, five primitive risk sources and calibrated stopping scope.
  The [joint-risk ledger](../release/formal-handoffs/GL-W44-A04/local-joint-risk.json)
  specifies source binding, proof, original replay and control tasks.
- `GL-W44-A04-BOUND-CHANGE-01` uses BOUND-SCOPE. The exact candidate,
  law, procedure and selector select every direct and calibration row.
  The rational per-channel and total budget maps exactly to JointRisk.
- `GL-W44-A04-BOUND-CHANGE-02` uses BOUND-CHANGE-01. All five channels
  share the measured law. Each branch needs its legal stop and all-times
  bound. The exact total gives both coverage bounds and charges refusal.
- `GL-W44-A04-BOUND-CHANGE-03` uses BOUND-CHANGE-02. Original-byte
  replay preserves the exact candidate, roles and calibration order,
  along with the proved risk upper and complementary success lower bound.
- `GL-W44-A04-BOUND-CHANGE-04` uses BOUND-CHANGE-03. The original
  dependent continuous reference proves failure at most 21/32 and
  success at least 11/32. The selected branch and original refusal remain.
- `GL-W44-A04-BOUND-CHANGE-05` uses BOUND-CHANGE-04. Twenty-two typed
  refusals cover authority, execution and calibration scope, risk,
  stopping, and attempted actual-study or realized success claims.
- `GL-W44-A04-BOUND-LOCAL-AUDIT` uses BOUND-CHANGE-05. The exact
  reference has 22 pinned original artifacts, conditional risk 21/32
  and success lower bound 11/32. Its original and all 22 typed refusal
  controls passed. Actual study and shared-FEM correspondence remain open.
- `GL-W44-RSI01-SCOPE` selects original inference blocks and irreversible
  shared risk across prompt, checkpoint, source-family and generation
  adaptation. The [checkpoint campaign ledger](../release/formal-handoffs/GL-W44-RSI01/local-checkpoint-campaign.json)
  specifies the staged proof, original replay and audit.
- `GL-W44-RSI01-CHANGE-01` uses RSI01-SCOPE. Each original protected
  dependence block has exact physical support and distinct observations
  disjoint from development. Exact whole-block lookup is unique.
- `GL-W44-RSI01-CHANGE-02` uses RSI01-CHANGE-01. The full recorded
  comparison identity and whole protected blocks bound every ordinal and
  charge. Freeze precedes reservation, and exposure follows it.
- `GL-W44-RSI01-CHANGE-03-HISTORY` uses RSI01-CHANGE-02. Integrating
  the exact prior-history conditional false-promotion bound gives the
  marginal bound on the same law.
- `GL-W44-RSI01-CHANGE-03` uses RSI01-CHANGE-03-HISTORY. Exact original
  history witnesses justify the summable ordinal and weighted family
  bound for all recorded opportunities and any selected comparison.
- `GL-W44-RSI01-CHANGE-04` uses RSI01-CHANGE-03. Replay the exact
  original journal and receipts, distinguish charged risk from the
  conditional family limit, and allow issuance only from a completed slot.
- `GL-W44-RSI01-CHANGE-05` uses RSI01-CHANGE-04. The two original
  reports retain four reservations and charged risk 1/15. The false
  promotion mass 1/60 exceeds either completed opportunity's 1/120.
- `GL-W44-RSI01-CHANGE-06` uses RSI01-CHANGE-05. Thirty typed refusals
  cover original blocks, scope, chronology, failed receipt and ordinal
  reuse, risk arithmetic and issuance through inadmissible dispositions.
- `GL-W44-RSI01-LOCAL-AUDIT` uses RSI01-CHANGE-06. The exact candidate
  binds 57 original files, two reports, 30 typed refusals and the
  selected-risk counterexample. Actual physical blocks, independent
  chronology and deployment conditional validity remain open.
- `GL-W44-SCI01-SCOPE` selects original shared archive, random chronology,
  calibration, forcing and observation lineage. The
  [joint proxy ledger](../release/formal-handoffs/GL-W44-SCI01/local-joint-proxy-inference.json)
  specifies bounded variable resolution, censoring, joint inference and
  exact original proof and replay tasks.
- `GL-W44-SCI01-CHANGE-01` uses SCI01-SCOPE. Each use resolves to one
  exact product. A shared archive or specimen determines one effective
  unit across encodings and cannot be reused from development.
- `GL-W44-SCI01-CHANGE-02` uses SCI01-CHANGE-01. Propagate each signed
  affine age window and widened original observation through an exact
  interval. The theorem applies to all reading kinds and exposes conflict.
- `GL-W44-SCI01-CHANGE-03` uses SCI01-CHANGE-02. Source-keyed chronology
  and errors share one world. The joint-law theorem applies simultaneously
  to all registered projections and any permitted adaptive selection.
- `GL-W44-SCI01-CHANGE-04` uses SCI01-CHANGE-03. Original replay checks
  scope, ordered bands, physically enrolled and informative unit counts,
  conditional risk and the original selected attempt.
- `GL-W44-SCI01-CHANGE-05` uses SCI01-CHANGE-04. The original shared-law
  and conflict cases preserve two enrolled units and one informative
  unit, one-sided and missing readings, and a separate empty projection.
- `GL-W44-SCI01-CHANGE-06` uses SCI01-CHANGE-05. Twenty-seven typed refusals
  preserve original physical grouping, source scope, censoring, projection,
  risk, informative counts and the incompatible observation.
- `GL-W44-SCI01-LOCAL-AUDIT` uses SCI01-CHANGE-06. Fifty-four original
  files and independent arithmetic confirm both reports, shared
  original ages, the late selected miss and 27 rejection controls.
  Actual-study law and source correspondence remain separate premises.
- `GL-W44-PIL01-SCOPE` selects the per-endpoint dependent risk and
  prospective whole-event or whole-site evidence route. The
  [pilot endpoint ledger](../release/formal-handoffs/GL-W44-PIL01/local-pilot-endpoint-risk.json)
  specifies frozen criteria, separate decisions, conditional risk and audit.
- `GL-W44-PIL01-CHANGE-01` uses PIL01-SCOPE. Each selected domain,
  regime and lead has distinct required endpoints and eligible whole
  physical blocks, with explicit no-event controls.
- `GL-W44-PIL01-CHANGE-02` uses PIL01-CHANGE-01. Each passing endpoint
  preserves the original metric, timing, power, independent block floor
  and calibrated frequentist scope. Exact adverse and open outcomes remain.
- `GL-W44-PIL01-CHANGE-03` uses PIL01-CHANGE-02. Every original criterion
  must pass for overall success. A single adverse result persists, and
  one conditional joint-law theorem bounds failure of any target.
- `GL-W44-PIL01-CHANGE-04` uses PIL01-CHANGE-03. Original replay binds
  frozen physical supports, regime, lead, evidence authority and every
  separate observed endpoint decision to the exact declared joint risk.
- `GL-W44-PIL01-CHANGE-05` uses PIL01-CHANGE-04. Five mathematical
  original portfolios preserve the separate wildfire, bloom, river and
  reservoir outcomes, including adverse spread and interim toxin.
- `GL-W44-PIL01-CHANGE-06` uses PIL01-CHANGE-05. Twenty-seven typed controls
  reject duplicated support, omitted endpoints, premature exposure,
  posterior promotion, overclaimed power and changed original risk.
- `GL-W44-PIL01-LOCAL-AUDIT` uses PIL01-CHANGE-06. The mathematical
  candidate binds 115 original artifacts, five original reports and
  27 typed refusals. Adverse spread, unresolved interim toxin and each
  independent formation endpoint remain explicit.
- `GL-W44-LANG01-SCOPE` selects original typed statistical programs,
  frozen random-stream roles and complete realized traces. The
  [statistical program ledger](../release/formal-handoffs/GL-W44-LANG01/local-statistical-program.json)
  gives task dependencies and the remaining inference, discovery, measured
  gain and frontier bindings.
- `GL-W44-LANG01-CHANGE-01` uses LANG01-SCOPE. The typed original
  stochastic program binds disjoint fit/calibration and held-out roles,
  exact random-state stream roots and normalized ordered weights.
- `GL-W44-LANG01-TRACE-CHANGE-02` uses LANG01-CHANGE-01. Exact total
  traces preserve original random state, timing, stop authority, weights,
  failed slots and pending fallback under the selected program.
- `GL-W44-LANG01-TRACE-CHANGE-03` uses TRACE-CHANGE-02. Every enrolled
  slot contributes to the exact weighted real enclosure. Law-specific
  risk, independence and registered stopping require separate witnesses.
- `GL-W44-LANG01-TRACE-CHANGE-04` uses TRACE-CHANGE-03. The public
  bounded replay retains the exact selected request, complete trace and
  observed report and recomputes weighted enclosure, count and risk.
- `GL-W44-LANG01-TRACE-CHANGE-05` uses TRACE-CHANGE-04. The two
  original reports retain all weights and distinguish fixed execution
  from measurable registered stopping. One shared continuous draw
  supplies the analytical conditional failure bound for both.
- `GL-W44-LANG01-TRACE-CHANGE-06` uses TRACE-CHANGE-05. Thirty-one
  original-document controls reject substituted streams, timing, missing
  attempts, weights, laws, risks and unsupported observed membership.
  Physical stream aliases share initial state, generator and successor state.
- `GL-W44-LANG01-TRACE-LOCAL-AUDIT` uses TRACE-CHANGE-06. The exact
  local candidate binds 37 originals, two original reports and 31 typed
  refusals. Both mathematical traces retain the declared joint law,
  all three weights and each observed or fallback disposition.
- `GL-W44-LANG01-INFERENCE-TARGETS` uses TRACE-LOCAL-AUDIT. The
  statistical program ledger maps 19 slices to the exact source,
  procedure, dependencies and exit evidence for full and summary
  inference, approximation, identified sets and the seven statistical
  procedure families. It reuses existing importance, posterior,
  predictable-risk and protected-cohort proofs.
- `GL-W44-LANG01-INFERENCE-CHANGE-01` uses INFERENCE-TARGETS. Native
  requests bind the original method and typed target. A descriptive
  diagnostic retains exact request correspondence and the target
  evidence branch requires the registered proposition.
- `GL-W44-LANG01-INFERENCE-CHANGE-02` uses INFERENCE-CHANGE-01.
  The exact finite joint law gives separately normalized posterior
  queries for the chosen observation, summary preimage or tolerance.
- `GL-W44-LANG01-INFERENCE-CHANGE-03` uses INFERENCE-CHANGE-02.
  The proposal correction preserves every positive target atom, and
  the finite numerator, denominator and numeric errors bound the
  reported query under the original warrants.
- `GL-W44-LANG01-INFERENCE-CHANGE-04` uses INFERENCE-CHANGE-02 and
  INFERENCE-CHANGE-03. The exact binary control distinguishes full
  and summary conditioning and proves why uniform marginal ranks can
  coexist with an incorrect conditional sampler.
- `GL-W44-LANG01-INFERENCE-CHANGE-05` uses INFERENCE-CHANGE-01.
  The deterministic inverse image and the causal compatible-effect
  image have separate propositions. Each endpoint distinguishes outer,
  sharp and attained bounds.
- `GL-W44-LANG01-INFERENCE-CHANGE-06` uses INFERENCE-CHANGE-05.
  Exact controls retain distinct compatible binary intervention effects,
  sharp unattained continuous endpoints and exact deterministic preimages.
- `GL-W44-LANG01-INFERENCE-CHANGE-07` uses INFERENCE-CHANGE-01.
  Observational and learned measures bind the original population,
  support, predictor, loss and protected evaluation roles. Transport
  has a separate same-functional law correspondence.
- `GL-W44-LANG01-INFERENCE-CHANGE-08` uses INFERENCE-CHANGE-01 and
  TRACE-CHANGE-03. The full aligned study roster retains its denominator
  and missing fallback. Shared threats retain one exact law and charge.
- `GL-W44-LANG01-INFERENCE-CHANGE-09` uses INFERENCE-CHANGE-01.
  Exact null exclusion, both equivalence margins and unresolved
  decisions retain the same registered experiment and interval risk.
- `GL-W44-LANG01-INFERENCE-CHANGE-10` uses INFERENCE-CHANGE-01.
  Optimization preserves the signed objective, feasible candidate,
  numerical and search errors, and whole-domain or feasible adverse proof.
- `GL-W44-LANG01-INFERENCE-CHANGE-11` uses INFERENCE-CHANGE-01 and
  TRACE-CHANGE-04. The original finite window and actual complete trace
  distinguish fixed and lawful time-uniform inference. The predictable
  predecessor must preserve the exact law, filtration and target.
- `GL-W44-LANG01-INFERENCE-CHANGE-12` uses INFERENCE-CHANGE-01 and
  TRACE-CHANGE-04. The strict original target and diagnostic decoders
  retain each role and require exact request correspondence. Diagnostics
  expose descriptive evidence.
- `GL-W44-LANG01-INFERENCE-CHANGE-13` uses INFERENCE-CHANGE-03,
  INFERENCE-CHANGE-05 and INFERENCE-CHANGE-12. Original Bayesian, inverse
  and causal reports retain the matched method and exact output scope.
  The mathematical certificate preserves posterior error bounds and
  separate endpoint and feasibility evidence.
- `GL-W44-LANG01-INFERENCE-CHANGE-14` uses INFERENCE-CHANGE-07 through
  INFERENCE-CHANGE-09, INFERENCE-CHANGE-12 and INFERENCE-CHANGE-13. The
  original evidence retains the exact population, protected rows, pooled
  study lineage and registered comparison.
- `GL-W44-LANG01-INFERENCE-CHANGE-15` uses INFERENCE-CHANGE-10 through
  INFERENCE-CHANGE-13. The original optimization verdict retains its
  exact global or feasible peer evidence. The stream result binds
  the exact finite cutoff, trace, stopping and issuance.
- `GL-W44-LANG01-INFERENCE-CHANGE-16` uses INFERENCE-CHANGE-04,
  INFERENCE-CHANGE-06 and INFERENCE-CHANGE-13. Nine exact original results
  and one descriptive diagnostic replay with six scoped mathematical
  witnesses and sixteen original-document refusals.
- `GL-W44-LANG01-INFERENCE-CHANGE-17` uses INFERENCE-CHANGE-14.
  Seven original results retain supported and protected predictive
  outcomes, signed dependent pooling, and four hypothesis verdicts.
  Thirteen controls reject changed roles, risk and authority.
- `GL-W44-LANG01-INFERENCE-CHANGE-18` uses INFERENCE-CHANGE-15. Seven
  original optimization and streaming results retain direction, cutoff,
  lawful stopping and declined issuance. Twelve substitutions are refused.
- `GL-W44-LANG01-INFERENCE-LOCAL-AUDIT` uses INFERENCE-CHANGE-16 through
  INFERENCE-CHANGE-18. The original mathematical candidate preserves all
  registered scopes with 26 positive checks and 41 typed refusals.
  The artifact closure pins 202 original files.
- `GL-W44-LANG01-DISCOVERY-SIGNIFICANCE` uses TRACE-LOCAL-AUDIT.
  Eight bounded slices in the statistical program ledger cover exact
  original hypotheses, search scope, calibration, local and global
  tails, expected and observed evidence, and entity identification.
- `GL-W44-LANG01-DISCOVERY-CHANGE-01` uses DISCOVERY-SIGNIFICANCE.
  The frozen hypotheses, nuisance and calibration roles determine the
  exact local or global roster and the authorized input chronology.
- `GL-W44-LANG01-DISCOVERY-CHANGE-02` uses DISCOVERY-CHANGE-01. Each
  admissible nuisance law preserves exact local tail arithmetic and the
  complete registered union with once-charged event risk.
- `GL-W44-LANG01-DISCOVERY-CHANGE-03` uses DISCOVERY-CHANGE-01 and
  DISCOVERY-CHANGE-02. Expected detection, observed calibrated signal
  and independent acquisition have distinct native evidence.
- `GL-W44-LANG01-DISCOVERY-CHANGE-04` uses DISCOVERY-CHANGE-01,
  DISCOVERY-CHANGE-03 and INFERENCE-CHANGE-05. Entity identification
  requires the complete matching compatible class and a separate warrant.
  A compatible rival can coexist with statistical significance.
- `GL-W44-LANG01-DISCOVERY-CHANGE-05` uses DISCOVERY-CHANGE-02 through
  DISCOVERY-CHANGE-04. Strict replay binds the original request, complete
  search and each result to its scoped native mathematical warrant.
- `GL-W44-LANG01-DISCOVERY-CHANGE-06` uses DISCOVERY-CHANGE-05. Six
  original packets preserve local and global null mass, anticipated
  detection, independent identification and a compatible rival.
- `GL-W44-LANG01-DISCOVERY-CHANGE-07` uses DISCOVERY-CHANGE-06. Six
  exact reports and a native binding pass. Twenty-six refusals preserve
  original scope, chronology, acquisition and identity authority.
- `GL-W44-LANG01-DISCOVERY-LOCAL-AUDIT` uses DISCOVERY-CHANGE-07.
  Six exact discovery reports and 26 typed refusals pin 91 original
  files. Local and full-search null tails, expected detection and
  compatible-entity outcomes retain their selected scope.
- `GL-W44-LANG01-MEASURED-RSI-GAIN` uses TRACE-LOCAL-AUDIT.
  Nine slices in the statistical program ledger cover matched resource
  and data roles, original comparison and uncertainty, independent
  confirmation, eligible reward and exact promotion.
- `GL-W44-LANG01-GAIN-CHANGE-01` uses MEASURED-RSI-GAIN. Distinct
  arm receipts bind one exact evaluator, allowed inputs, platform and
  matched resource ceilings.
- `GL-W44-LANG01-GAIN-CHANGE-02` uses GAIN-CHANGE-01 and
  GL-W44-RSI01-LOCAL-AUDIT. The original reservation and each protected
  whole-block attempt bind the matched arm captures.
- `GL-W44-LANG01-GAIN-CHANGE-03` uses GAIN-CHANGE-02 and
  TRACE-CHANGE-03. Exact paired arithmetic retains all frozen weights
  and separate nonregression and positive-primary conclusions.
- `GL-W44-LANG01-GAIN-CHANGE-04` uses GAIN-CHANGE-03. A separate
  confirmation protects new whole-block inputs and binds the exact
  conditional family risk under the registered sampling or stopping rule.
- `GL-W44-LANG01-GAIN-CHANGE-05` uses GAIN-CHANGE-04. Formal validity,
  unwithdrawn eligible reward, confirmed measured gain and an authorized
  reversible checkpoint update each have their own witness.
- `GL-W44-LANG01-GAIN-CHANGE-06` uses GAIN-CHANGE-05. Strict original
  replay retains exact arms, whole blocks, weighted score projections and
  independent validity, eligible credit, gain and checkpoint decisions.
- `GL-W44-LANG01-GAIN-CHANGE-07` uses GAIN-CHANGE-06. Replay five
  original cases and bind the authorized packet to exact native trials,
  conditional confirmation, retained reward and reversible transition.
- `GL-W44-LANG01-GAIN-CHANGE-08` uses GAIN-CHANGE-07. Forty mutated
  originals exercise typed scope, access, budget, case, score,
  confirmation, eligibility, gain, and checkpoint guards.
- `GL-W44-LANG01-GAIN-LOCAL-AUDIT` uses GAIN-CHANGE-08. The recorded
  candidate pins 217 original files, five recomputed outcome cases, and
  forty guards. The exact-candidate suite passed with 98 accepted proofs,
  17 expected rejections, and 301 axiom audits.

- `GL-W44-LANG01-FRONTIER-SCOPE` uses W44 inference and the W43 schedule
  audit. The [frontier task register](../release/formal-handoffs/GL-W44-LANG01/local-statistical-program.json)
  pins the original coverage requirements and assigns twelve slices through
  independent reference and adverse replay.
- `GL-W44-LANG01-FRONTIER-CHANGE-01` uses FRONTIER-SCOPE. The exact
  original review binds separate, same-subject method and source roles.
  Device and diagnostic evidence has descriptive authority.
- `GL-W44-LANG01-FRONTIER-CHANGE-02` uses FRONTIER-CHANGE-01 and
  INFERENCE-LOCAL-AUDIT. Paired original inference and diagnostic
  profiles retain one exact conditioning target and output type.
- `GL-W44-LANG01-FRONTIER-CHANGE-03` uses FRONTIER-CHANGE-01 and the
  W43 derivative audit. Exact original referents share one derivative
  declaration with distinct native forward and derivative bounds.
- `GL-W44-LANG01-FRONTIER-CHANGE-04` uses FRONTIER-CHANGE-01 and
  GL-W43-LANG01-LIMITS-AUDIT. Finite, ordered-limit and static
  results now bind one exact original model correspondence.
- `GL-W44-LANG01-FRONTIER-CHANGE-05` uses FRONTIER-CHANGE-01 and
  GL-W43-LANG01-HORIZON-AUDIT. Exact original pair preserves horizon,
  initial or invariant law, metric, transient and event authority.
- `GL-W44-LANG01-FRONTIER-CHANGE-06` uses FRONTIER-CHANGE-01 and
  GL-W43-LANG01-DF04-AUDIT. Temporal and static original schedules bind
  the exact selected method, work, attempt and error evidence.
- `GL-W44-LANG01-FRONTIER-CHANGE-07` uses FRONTIER-CHANGE-01. The
  original ideal evaluator now proves proper states, ordered transitions,
  accepted event mass and supported scoped outcome probabilities.
- `GL-W44-LANG01-FRONTIER-SHOT-ACCOUNTING` uses FRONTIER-CHANGE-07.
  Every original outcome retains its count. Exact bounded denominators
  distinguish acceptance, conditional, joint and unconditional rates.
- `GL-W44-LANG01-FRONTIER-CHANGE-08` uses FRONTIER-SHOT-ACCOUNTING.
  Reopen the canonical ideal claim, native probabilities and separate
  complete shot ledger under its registered independent reference.
- `GL-W44-LANG01-FRONTIER-CHANGE-09` uses FRONTIER-CHANGE-02 through
  FRONTIER-CHANGE-06 and FRONTIER-CHANGE-08. Twenty-three exact original
  pairs replay inference, derivative, relation, horizon, schedule and
  ideal instrument reference calculations.
- `GL-W44-LANG01-FRONTIER-CHANGE-10` uses FRONTIER-CHANGE-09.
  Thirty-three typed original controls reject changed scopes, mistaken
  authority, incorrect scientific results, and shot lineage substitutions.
- `GL-W44-LANG01-FRONTIER-LOCAL-AUDIT` uses FRONTIER-CHANGE-10.
  The candidate pins 474 original paths, 23 paired cases, and 33 scoped
  refusals. Exact-candidate regression passed with 101 accepted proofs,
  17 expected rejections, and 301 axiom audits.
- `GL-W44-LANG01-AUDIT` uses the local trace, inference, discovery,
  measured gain and frontier evidence. The standalone candidate is
  verified. Formal delivery still requires the three registered upstream
  handoffs and adopted current candidate originals.

- `GL-W08-A01-SCOPE` selects the finite binary32 and binary64 array values
  and the `csr/v1` solver operator. `GL-W08-A01-CHANGE-01` proves that
  decoding retains the original width, sign bit, and unsigned magnitude.
  Both directions hold, and signed zero retains its sign field.
  [Signed IEEE proof evidence](../release/formal-handoffs/GL-W08-A01/local-exact-arrays.json)
- `GL-W08-A01-CHANGE-02` proves `checkEnclosure_exact`. Acceptance is
  equivalent to finite decodes of both endpoints, the exact directed
  words, and rational containment. The signed IEEE fixture replays both
  signed zeros, subnormals, finite limits, and directed rounding controls.
- `GL-W08-A01-CHANGE-03` proves `decodeCSR_exact`. It ties acceptance to
  the exact `csr/v1` fields, decoded dimension, row offsets, columns,
  rational values, and `CSR.Valid`.
- `GL-W08-A01-CHANGE-04` proves uniqueness of accepted row columns and
  binds the original request's required operator field to the exact
  decoded CSR value.
- `GL-W08-A01-FIXTURE-POSITIVE` checks both zero signs for binary32 and
  binary64, signed subnormals, finite limits, directed enclosures, and the
  original CSR request and operator.
  [IEEE fixture](../tests/lean/accept/SignedIEEE.lean)
  · [CSR fixture](../tests/lean/accept/ExactCSRSource.lean)
- `GL-W08-A01-FIXTURE-NEGATIVE` checks nonfinite and out-of-width words,
  upward overflow, the altered zero sign, duplicate and out-of-range CSR
  columns, an incomplete operator, and a numerically valid foreign
  operator in the same fixtures.
- `GL-W08-A01-READY` pins the exact decoder and fixture sources, compiler,
  and build commands to the scoped standalone replay and the W02 audit.
  Cross-platform candidate correspondence remains open.
- `GL-W08-A01-AUDIT` records six exact Lean signatures, five positive
  fixture declarations, and ten adverse declarations. It binds the
  proof objects, selected imports, and compiler to the replay sources.
  `GL-W08-A01-HANDOFF` proves the CSR comes from the same admitted original
  document as W02 and publishes the exact IEEE and CSR fixture identities
  for `GEOLEAN-IN-W08-A01`.
  [W08 formal handoff](../release/formal-handoffs/GL-W08-A01/exact-arrays-handoff.json)
- `GL-W09-A01` through `GL-W12-A01` have a typed method replay across 14
  legacy rules. The macOS and offline Linux runs matched all 84 cases and
  their hash requests, including a case with a deliberately incorrect
  digest. The fixed-count report checker covers the mathematical interval.
  Source run admission and process provenance remain open.
  [macOS method replay](../release/formal-handoffs/GL-W10-A01/macos-typed-method-replay.json)
  · [Linux method and report replay](../release/formal-handoffs/GL-W10-A01/linux-typed-method-replay.json)
- `GL-W09-A01-CHANGE-01`, after `GL-W09-A01-SCOPE`, computes the
  minimum exact rational row margin of the selected operator and proves
  both the row inequalities and attainment. The typed stability rule
  checks the declared positive bound against that minimum. The fixed
  source request has margin `2`, squared original residual `5/32` and
  coordinate radius `1/4`. Its controls cover asymmetry, non-dominance,
  a foreign operator, and an understated residual.
  [Fixed SPD record](../release/formal-handoffs/GL-W09-A01/local-fixed-spd-residual.json)
- `GL-W09-A01-READY` and both fixture tasks pin the GeoLean candidate,
  exact inputs and expected outcomes. `GL-W09-A01-REPLAY-POSITIVE` uses
  `GL-W08-A01-AUDIT` to prove the original request's CSR identity.
  `GL-W09-A01-REPLAY-NEGATIVE` records the packet and request digests and
  the failed premise for each changed-input pair. The asymmetric and
  non-dominant controls each satisfy the original residual limit.
  `GL-W09-A01-AUDIT` records the compiled signatures, imports and named
  axioms. `GL-W09-A01-HANDOFF` pins the original-request CSR proof to the
  published W08 decoder and gives `GEOLEAN-IN-W09-A01` the exact fixed-system
  proof and replay evidence.
  [Scoped W09 audit](../release/formal-handoffs/GL-W09-A01/local-scoped-audit.json)
  · [W09 formal handoff](../release/formal-handoffs/GL-W09-A01/spd-residual-handoff.json)
- `GL-W10-A01-CHANGE-01` exposes exact rational pointwise bounds and proves
  that a checked sealed report retains the original model's total-procedure
  interval. The positive and adverse fixtures resolve a typed procedure
  from the original packet and use the W09 matrix, RHS and candidate.
  Both Bernoulli intervals, mixed and full fallback reports, and the
  narrowed fallback and missing-support refusals replay in Lean.
  `GL-W10-A01-AUDIT` records the compiled signatures, imports and axioms.
  `GL-W10-A01-HANDOFF` pins the shared W09 proof and supplies the fixed
  replay to `GEOLEAN-IN-W10-A01`.
  [W10 formal handoff](../release/formal-handoffs/GL-W10-A01/bernoulli-enclosure-handoff.json)
- `GL-W11-A01` proves the fixed 16-draw and retained 10,000-draw
  product Bernoulli guarantees in Lean. The original packet and the
  small-count case replay with empty assumption lists. Six changed
  cases elaborate and pass their pointwise and exponential subproofs
  independently, then fail the exact coverage binding. The handoff
  checks the published W04 typing signatures and imports and pins the
  retained W12 Taylor witness.
  [W11 formal handoff](../release/formal-handoffs/GL-W11-A01/bounded-mean-handoff.json)
- `GL-W12-A01` proves the retained Taylor lower bound and binds its exact
  argument and lower bound to the fixed count, support, radius and risk.
  The named fixtures check degree zero, the exact partial sum and all four
  refusal cases. `GL-W12-A01-HANDOFF` supplies this audit to
  `GEOLEAN-IN-W12-A01`. Whole-packet export and installed consumption
  remain open.
  [W12 formal handoff](../release/formal-handoffs/GL-W12-A01/taylor-bound-handoff.json)
- `GL-W13` proves that the selected risk atoms preserve exactly the source
  event roster and retain one bound per event. The original two-event packet
  replays with failure budget `1/50`. The duplicate-event control retains
  the `1/3` bound and the exact remaining assumption of its active premise.
  `GL-W13-AUDIT` includes the checked one-draw interval that misses the mean
  with probability `1/4` and the expected refusals for changed risk and
  invalid proof uses. `GL-W13-HANDOFF` pins the reproduced W07 and W11
  records for `GEOLEAN-IN-W13`. Installed SciCert validation remains open.
  [W13 formal handoff](../release/formal-handoffs/GL-W13/event-risk-handoff.json)
- `GL-W06` proves that changed canonical statements fail the exact original
  request. The bounded kernel replay checks the complete retained Taylor
  packet and proves the selected statement with an empty assumption list.
  Lean and Python agree on the original packet and all request vectors.
  `GL-W06-AUDIT` reproduces the W02, W03 and W04 fixture objects.
  `GL-W06-HANDOFF` supplies the checked proposition and replay to
  `GEOLEAN-IN-W06`. Installed SciCert validation remains open.
  [W06 formal handoff](../release/formal-handoffs/GL-W06/exact-method-handoff.json)
- `GL-E2E-SOLVER-FEM` replays the archived affine-remapped report and its
  separate original request. It checks the assembled reduced solve, mixed
  weak problem, conforming trial, and continuum output interval
  `[-125/64, 131/64]`. The kernel confirms rejection of the substituted
  published bound and the changed request.
  [macOS replay](../release/formal-handoffs/GL-E2E-SOLVER-FEM/macos-retained-two-cell.json)
  · [Offline Linux replay](../release/formal-handoffs/GL-E2E-SOLVER-FEM/linux-retained-two-cell.json)
- `GL-E2E-COUPLED-DYNAMICS` has a source-bound composition theorem for the
  registered continuum output and the complete checked trajectory. Lean
  decodes both frozen registrations and rejects a zero gain. The development
  kernel replay checked 32 archived macrosteps, 33 trajectory points and
  four readout rows under the legacy declared forcing. Lean proves the
  maximum radius lies in `(1/10, 6]` and the replay refuses the usefulness
  claim. A second kernel replay checks the frozen registration and affine
  source with a GeoLean-assembled numerical report and the full 32-stage
  publication. It proves the registered enclosure and confirms the
  usefulness decision at tolerance `1/10`. The SciCert candidate request
  and independent host approval remain open.
  [Composition theorem](../lean/GeoLean/Dynamics/RegisteredFEMReplay.lean)
  · [Published bound checker](../lean/GeoLean/Dynamics/RegisteredFEMPublication.lean)
  · [Registration fixtures](../tests/lean/accept/RegisteredFEMInputs.lean)
  · [Archived history replay](../release/formal-handoffs/GL-E2E-COUPLED-DYNAMICS/local-retained-history.json)
  · [Registered development replay](../release/formal-handoffs/GL-E2E-COUPLED-DYNAMICS/local-registered-publication.json)
  · [Owned replay with fresh inputs](../release/formal-handoffs/GL-E2E-COUPLED-DYNAMICS/local-owned-registered-publication.json)
- `GL-E2E-CHRONOLOGY` and `GL-E2E-FOSSIL-LIKELIHOOD` replay the archived
  protocol, temporal context and original observation CSVs. Lean checks the
  calendar conversions and shared-age covariance for three date groups,
  and 12 conditional likelihood bands for six counts across two histories.
  Both replays also prove four input refusals. Composition with the
  registered numerical and trajectory results remains open.
  [macOS replay](../release/formal-handoffs/GL-E2E-CHRONOLOGY/macos-retained-observations.json)
  · [Offline Linux replay](../release/formal-handoffs/GL-E2E-CHRONOLOGY/linux-retained-observations.json)
- `GL-E2E-FOSSIL-LIKELIHOOD-CHANGE-02` uses
  GL-E2E-FOSSIL-LIKELIHOOD-CHANGE-01. Build
  `GeoLean.Statistics.E2EFossilCounts` and compile
  `tests/lean/accept/E2EFossilCountSource.lean` with the pinned compiler.
  The source theorem pairs every decoded specimen with its exact CSV
  fields in row order. The fixture checks six original counts, preserves
  leading zeroes in the raw cells, and refuses a changed uncensored bound,
  a nonzero left lower endpoint, and a finite right upper endpoint.
  [Development record](../release/formal-handoffs/GL-E2E-FOSSIL-LIKELIHOOD/local-count-source.json)
- `GL-E2E-FOSSIL-LIKELIHOOD-CHANGE-03` uses
  GL-E2E-FOSSIL-LIKELIHOOD-CHANGE-02. The verified likelihood exposes
  those ordered source cells alongside the dating and likelihood
  consequences. The fitted-count replay certified the original 12
  count bands and passed the four typed refusals. The standalone
  roster passed 592 named axiom audits.
- `GL-E2E-FOSSIL-LIKELIHOOD-BIND-REQUEST` uses
  GL-E2E-FOSSIL-LIKELIHOOD-AUDIT, GL-E2E-CHRONOLOGY-HANDOFF and
  GL-W46-SCI02-HANDOFF. Match the exact SciCert proof request and
  original-input publication to these scoped proofs before
  replaying the independently selected candidate.
- `GL-W45-A01` replays the original `forward/v2` certificate, request and
  law artifacts. The execution theorem combines all six checked increments
  and both failure events under the same joint law. The continuous fixture
  proves exact coverage of `7/10` and refuses the tighter ceiling implied by
  multiplying the two marginal success probabilities. The SciCert
  consumer needs candidate-specific marginal and execution evidence.
  [Execution theorem](../lean/GeoLean/UQ/ForwardExecution.lean)
  · [Development handoff](../release/formal-handoffs/GL-W45-A01/local-forward-execution.json)
- `GL-W45-A01-JOINT-SCOPE` starts from the existing forward execution
  and W44 joint-risk proofs. Select the exact reference and six successive
  error roles, one joint law and a separate once-charged event roster.
  [Joint execution task register](../release/formal-handoffs/GL-W45-A01/local-forward-execution.json)
- `GL-W45-A01-JOINT-CHANGE-01` uses JOINT-SCOPE. Prove the final
  output enclosure and retain one original charge for each failure event.
- `GL-W45-A01-JOINT-CHANGE-02` uses JOINT-CHANGE-01. Match original
  forward and risk inputs, approved law, exact roles, and requested bound.
- `GL-W45-A01-JOINT-CHANGE-03` uses JOINT-CHANGE-02. The exact
  continuous originals preserve all seven roles, charge three uses of
  one tail once, and verify the requested coverage of 7/10.
- `GL-W45-A01-JOINT-CHANGE-04` uses JOINT-CHANGE-03. Nineteen controls
  reject changed original law, role, risk, and output scope.
- `GL-W45-A01-JOINT-LOCAL-AUDIT` uses JOINT-CHANGE-04. Pin the candidate,
  native proof and 51 original files. Exact recomputation verifies 7/10
  coverage across seven uses and three event charges. The standalone replay
  passed 103 accepted proofs, 17 expected rejections and 301 axiom audits.

- `GL-W45-A02` replays the continuous posterior and global dual certificates
  from their original requests and artifacts. The continuous fixture proves
  a normalized atomless posterior with mean `32/63`, an exact global dual
  bound with an attaining feasible law, and refusal of a dual whose residual
  fails at its interior vertex. Candidate-specific application evidence
  remains open.
  [Replay procedure](proof-environment.md#continuous-posterior-and-global-dual)
  · [Development handoff](../release/formal-handoffs/GL-W45-A02/local-continuous-uq.json)
- `GL-W45-A02-PARTITIONED-SCOPE` selects an exact continuous interval
  with an ordered piecewise quadratic objective and a fixed moment law.
  The existing continuous posterior remains a separate scoped proof.
  [Partitioned global bound task register](../release/formal-handoffs/GL-W45-A02/local-continuous-uq.json)
- `GL-W45-A02-PARTITIONED-CHANGE-01` uses PARTITIONED-SCOPE. Strict
  closed cells cover the real domain and agree at every checked seam.
- `GL-W45-A02-PARTITIONED-CHANGE-02` uses PARTITIONED-CHANGE-01. Check
  every whole-cell residual and integrate one exact global dual bound.
- `GL-W45-A02-PARTITIONED-CHANGE-03` uses PARTITIONED-CHANGE-02. Exact
  weighted support provides a probability law with the fixed affine moment
  and feasible objective. Zero gap gives an attained optimum.
- `GL-W45-A02-PARTITIONED-CHANGE-03A` uses PARTITIONED-CHANGE-02.
  Measurability and compact-domain bounds give integrability under every
  probability law on the interval.
- `GL-W45-A02-PARTITIONED-CHANGE-04` uses PARTITIONED-CHANGE-03 and
  PARTITIONED-CHANGE-03A. Decode the five original documents, bind the
  approved identities and reject incorrect scope, arithmetic or ceilings.
- `GL-W45-A02-PARTITIONED-CHANGE-05` uses PARTITIONED-CHANGE-04. The
  two original fixtures distinguish the attained optimum of 1/2 from a
  feasible value of zero with gap 1/2. Both retain the expanded bound 11/20.
- `GL-W45-A02-PARTITIONED-CHANGE-06` uses PARTITIONED-CHANGE-05. Thirty-two
  original controls exercise all typed failures, including a dual that
  passes both endpoints and fails at its interior vertex.
- `GL-W45-A02-PARTITIONED-LOCAL-AUDIT` uses PARTITIONED-CHANGE-06. Pin
  113 original paths, covering 110 distinct byte contents. Recompute both
  feasible laws and the interior residual. The standalone suite passed 105
  accepted proofs, 17 expected rejections and 301 axiom audits.

- `GL-W45-A03` selects the exact UQ theorem profile from the original
  request and carries the checked law and evidence premises through the
  receipt. Owned replays distinguish conditional posterior transport,
  affine enclosure and global moment bounds. They record refusals for a
  sample-only submission, a local optimum, an unresolved surrogate and
  changed profile or premise claims. Installed candidate consumption
  remains open.
  [Replay procedure](proof-environment.md#guarded-uq-requests)
  · [Development handoff](../release/formal-handoffs/GL-W45-A03/local-uq-guards.json)

- `GL-W45-A03-PARTITIONED-SCOPE` builds on the partitioned W45-A02
  proof and existing guarded replay. Select the profile, exact request and
  candidate independently. Retain the registered moment and model inputs.
- `GL-W45-A03-PARTITIONED-CHANGE-01` uses PARTITIONED-SCOPE. Named
  accepted and refusal claims bind the original bytes and premises and keep
  attainment conditional on the checked gap.
- `GL-W45-A03-PARTITIONED-CHANGE-02` uses PARTITIONED-CHANGE-01. Expose
  the selected request and candidate through the owned guarded replay.
- `GL-W45-A03-PARTITIONED-CHANGE-03` uses PARTITIONED-CHANGE-02. The
  guarded command proved both original claims and six typed refusals in
  the pinned development environment. The formal return needs independently
  selected candidate evidence and the two upstream handoffs.

- `GL-W45-SCI01-SCOPE` uses the original chronology, physical likelihood
  and labelled posterior proofs. Select next the independent numerical
  approximation to order within each retained mode and prior.
  [Development handoff](../release/formal-handoffs/GL-W45-SCI01/local-mode-order-approximation.json)
- `GL-W45-SCI01-CHANGE-01` uses GL-W45-SCI01-SCOPE. Intersect the
  original and numerical mass enclosures and check the shared normalizer
  before issuing an order probability.
- `GL-W45-SCI01-CHANGE-02A` uses GL-W45-SCI01-CHANGE-01. Rebuild
  the original affine coverage, prior lookup and finite box constraints.
- `GL-W45-SCI01-CHANGE-02B` uses GL-W45-SCI01-CHANGE-02A. Restore
  the signed flow, exact mesh integral, calibrated probe and shared
  likelihood proofs under the pinned compiler.
- `GL-W45-SCI01-CHANGE-02C` uses GL-W45-SCI01-CHANGE-02B. Restore
  original coupled trajectory existence and the pinned conjunction API.
- `GL-W45-SCI01-CHANGE-02D` uses GL-W45-SCI01-CHANGE-02C. Restore
  the calibrated sensor, order integration and coupled product proofs.
- `GL-W45-SCI01-CHANGE-02E` uses GL-W45-SCI01-CHANGE-02D. Restore
  the original world decoder, dated physical signal and exact clock events.
- `GL-W45-SCI01-CHANGE-02F` uses GL-W45-SCI01-CHANGE-02E. Recover the
  original chart and instrument selection in the calibrated joint law.
- `GL-W45-SCI01-CHANGE-02G` uses GL-W45-SCI01-CHANGE-02F. Restore
  the original shared-clock integrals on the registered lag windows.
- `GL-W45-SCI01-CHANGE-02H` uses GL-W45-SCI01-CHANGE-02G. Rebuild
  the original jointly normalized chronology mixture and named prior law.
- `GL-W45-SCI01-CHANGE-02I` uses GL-W45-SCI01-CHANGE-02H. Restore and
  build the labelled mode posterior with its exact conditioning sections.
  The exact upstream build matched 82 GeoLean source files.
- `GL-W45-SCI01-CHANGE-02` uses GL-W45-SCI01-CHANGE-02I. The
  projection refers to the original labelled mixture, named prior and
  clock pair. It issues bounds only after a positive mode normalizer.
- `GL-W45-SCI01-CHANGE-03` uses GL-W45-SCI01-CHANGE-02. Recompute
  the complete ordered prior, mode and before, after and tie roster.
- `GL-W45-SCI01-CHANGE-04` uses GL-W45-SCI01-CHANGE-03. Reopen
  the five original documents and bind the current selection, model and
  exact row warrants to the reconstructed order tables.
- `GL-W45-SCI01-CHANGE-05` uses GL-W45-SCI01-CHANGE-04. The
  original synthetic two-world case retains 12 rows, two distinct sets of
  prior weights, both chronology modes and opposed orders under the shared
  fitted proxy and fossil likelihood.
- `GL-W45-SCI01-CHANGE-06` uses GL-W45-SCI01-CHANGE-05. Sixteen
  typed controls reject changed target, priors, chronology modes, selected
  witnesses, normalized order results and missing original predecessors.
- `GL-W45-SCI01-LOCAL-AUDIT` uses GL-W45-SCI01-CHANGE-06. Pin 45
  original paths, covering 43 distinct byte contents. Recompute all 12
  conditional rows. The standalone suites passed 107 accepted proofs,
  17 expected rejections, 307 axiom audits and 98 Python tests.

- `GL-W45-SCI01-APPROXIMATION-ARITHMETIC` uses GL-W45-SCI01-CHANGE-01.
  Exact examples cover positive, certain zero and unresolved normalizers,
  and reject a disjoint estimate and a negative error radius.

- `GL-W45-SCI02-SCOPE` uses the exact continuous dual and original
  forward path. Select competing physical histories with a common target
  and independently warranted forcing, boundary and numerical increments.
  [Development handoff](../release/formal-handoffs/GL-W45-SCI02/local-competing-history-transport.json)
- `GL-W45-SCI02-CHANGE-01` uses GL-W45-SCI02-SCOPE. Transport the
  exact continuous dual through six independently warranted increments on
  the same draw. Reuse the forward path theorem and charge each radius once.
- `GL-W45-SCI02-CHANGE-02` uses GL-W45-SCI02-CHANGE-01. The exact
  roster covers each model and prior. The verified maximum covers every
  admitted member and any adopted convex combination.
- `GL-W45-SCI02-CHANGE-03` uses GL-W45-SCI02-CHANGE-02. Bind the common
  original target and recheck every independently selected dual and member
  bound. Retain the selected identities of the six physical warrants.
- `GL-W45-SCI02-CHANGE-04` uses GL-W45-SCI02-CHANGE-03. Match each
  original warrant to the same approved execution, stage and radius.
- `GL-W45-SCI02-CHANGE-05` uses GL-W45-SCI02-CHANGE-04. The original
  synthetic family keeps three history and prior combinations and eighteen
  stage warrants. The exact negative maximum is -27/40.
- `GL-W45-SCI02-CHANGE-06` uses GL-W45-SCI02-CHANGE-05. Twenty-two
  original controls exercise rejected model and prior substitutions,
  numerical budgets, family maxima and the selected execution warrants.
- `GL-W45-SCI02-LOCAL-AUDIT` uses GL-W45-SCI02-CHANGE-06. Recompute
  all member bounds from the original duals and full witness closure. The
  independent inventory pins 45 baseline and 31 altered paths, with 72
  distinct byte identities. The exact standalone suite passed with 108
  accepted proofs, 17 expected rejections and 312 axiom audits.
- `GL-W45-SCI02-HANDOFF` uses GL-W45-SCI02-LOCAL-AUDIT,
  GL-W41-A01-HANDOFF and GL-W44-A01-HANDOFF. Select the actual common
  target, approved histories and priors, original physical trajectories
  and independent error evidence on the same law before signing.

- `GL-W45-PIL01-SCOPE` selects a coupled pilot usefulness gate for
  the exact registered output supports, time windows and each structural
  history, conditional prior and chronology mode.
  [Development handoff](../release/formal-handoffs/GL-W45-PIL01/local-pilot-uncertainty-utility.json)
- `GL-W45-PIL01-CHANGE-01` uses GL-W45-PIL01-SCOPE. The
  per-row physical width, conditional coverage and inverse interval
  checks keep adverse and unresolved criteria separate.
- `GL-W45-PIL01-CHANGE-02` uses GL-W45-PIL01-CHANGE-01. The checked
  roster keeps each frozen criterion and scope in order. One adverse row
  makes the family adverse. Every row must pass for family usefulness.
- `GL-W45-PIL01-CHANGE-03` uses GL-W45-PIL01-CHANGE-02. The joint
  branch theorem retains every input marginal and simultaneous output
  enclosure on one law. It charges each original event digest once.
- `GL-W45-PIL01-CHANGE-04` uses GL-W45-PIL01-CHANGE-03. The
  inverse route selects an exact original mode-order estimate and checks
  the retained conditional interval. Zero and unresolved modes stay
  distinct in that original proof.
- `GL-W45-PIL01-CHANGE-05` uses GL-W45-PIL01-CHANGE-04. Reopen
  the measured original forward source, request, law and pushforward.
  Use only its certified interval and the original risk report.
- `GL-W45-PIL01-CHANGE-06` uses GL-W45-PIL01-CHANGE-05. Verify the
  original risk declaration and ordered forward roles for each branch.
  Prove simultaneous coverage reaches every passing row's frozen floor.
- `GL-W45-PIL01-CHANGE-07` uses GL-W45-PIL01-CHANGE-06. The
  original request and report select the exact ordered criteria, forward
  and inverse receipts and branch risk. Replay recomputes every decision.
- `GL-W45-PIL01-CHANGE-08` uses GL-W45-PIL01-CHANGE-07. Reopen
  the exact forward, inverse and risk evidence. Preserve ordered branch,
  selection and published rosters and exact original inverse status.
- `GL-W45-PIL01-CHANGE-09` uses GL-W45-PIL01-CHANGE-08. An original
  synthetic graph keeps three ordered scale and alternative rows, three
  shared risk sources, opposite before probabilities and one adverse width.
- `GL-W45-PIL01-CHANGE-10` uses GL-W45-PIL01-CHANGE-09. Fifteen
  typed controls refuse tampered criteria, lost branches, invalid
  precision or coverage claims and mismatched exact inverse evidence.
- `GL-W45-PIL01-LOCAL-AUDIT` uses GL-W45-PIL01-CHANGE-10. Recompute
  the exact branch risks and each original width and conditional result.
  The independent audit binds 30 fixture paths and 25 predecessor paths.
  The full GeoLean suite passed with 108 accepted proofs, 17 expected
  rejections and 322 axiom audits.
- `GL-W45-PIL01-HANDOFF` uses GL-W45-PIL01-LOCAL-AUDIT,
  GL-W41-A01-HANDOFF and GL-W44-A01-HANDOFF. Select authentic criteria,
  trajectories, original inverse inputs and applicable joint error
  warrants for each branch before publishing an issued proof.

- `GL-W46-A02-SCOPE` selects shared systematic calibration error for
  each required world. Intersect the compatible signed bias intervals
  from the adopted readings under explicit model and residual premises.
  [Development handoff](../release/formal-handoffs/GL-W46-A02/local-shared-systematic-consistency.json)
- `GL-W46-A02-CHANGE-01` uses GL-W46-A02-SCOPE. The exact signed
  interval for each original reading is equivalent to an admissible
  separately bounded residual under the same shared bias.
- `GL-W46-A02-CHANGE-02` uses GL-W46-A02-CHANGE-01. The closed
  intersection is the exact shared bias for the adopted calibration and
  all its valid readings. An inverted bound proves incompatibility.
- `GL-W46-A02-CHANGE-03` uses GL-W46-A02-CHANGE-02. The exact
  intersection keeps its two decisive original source identities and
  can prove contradiction using only that sourced pair.
- `GL-W46-A02-CHANGE-04` uses GL-W46-A02-CHANGE-03. The exact
  world roster keeps missing observations open and retains a proved
  contradiction even with a missing reading. A complete compatible
  result supplies a real bias under the selected premises.
- `GL-W46-A02-CHANGE-05` uses GL-W46-A02-CHANGE-04. The family
  retains every required world. Known contradictions block it and absent
  inspections keep coverage open.
- `GL-W46-A02-CHANGE-06` uses GL-W46-A02-CHANGE-05. Decode the
  original calibration limits, separately selected prediction and
  measured interval and residual. Enforce common scope and exact pins.
- `GL-W46-A02-CHANGE-07` uses GL-W46-A02-CHANGE-06. The original
  world, group and unit are pinned. Each required reading has a reopened
  pair or an explicit missing slot in its registered position.
- `GL-W46-A02-CHANGE-08` uses GL-W46-A02-CHANGE-07. The original
  family report binds all worlds, absent records, signed limits and the
  exact original sources for both endpoints.
- `GL-W46-A02-CHANGE-09` uses GL-W46-A02-CHANGE-08. The original
  fixtures retain a contradicted world, an exact-bias boundary case and
  an unavailable world. The contradiction survives missing evidence.
- `GL-W46-A02-CHANGE-10` uses GL-W46-A02-CHANGE-09. Sixteen typed
  refusals cover missing worlds and readings, incorrect source roots,
  invalid registration and stale original predictions and measurements.
- `GL-W46-A02-LOCAL-AUDIT` uses GL-W46-A02-CHANGE-10. Recompute
  each signed interval, decisive source and explicit open scope. The
  audit matches 46 synthetic fixture paths and sixteen typed refusals.
  The exact standalone suite passed with 109 accepted proofs, 17 expected
  rejections and 331 axiom audits.
- `GL-W46-A02-HANDOFF` uses GL-W46-A02-LOCAL-AUDIT and
  GL-W38-A01-HANDOFF. Select the independently adopted candidate and
  authentic calibration and measurement originals before issuing scope.

- `GL-W46-A03-SCOPE` selects conditional discrepancy transfer from an
  adopted validation anchor through location extrapolation, a scale
  change and an unobserved regime. The mathematical bound and separate
  empirical decision have distinct types.
  [Development handoff](../release/formal-handoffs/GL-W46-A03/local-validation-discrepancy-transfer.json)
- `GL-W46-A03-CHANGE-01` uses GL-W46-A03-SCOPE. The mathematical
  bound preserves signed discrepancy across location, scale and regime
  and adds each independently warranted error once.
- `GL-W46-A03-CHANGE-02` uses GL-W46-A03-CHANGE-01. Classify location,
  scale and regime using exact registered supports. Extrapolation and a
  new regime depend on original cover at the applicable scale and regime.
- `GL-W46-A03-CHANGE-03` uses GL-W46-A03-CHANGE-02. The exact
  independently scoped warrants supply each changed stage's type and
  radius. Original source digests are used once.
- `GL-W46-A03-CHANGE-04` uses GL-W46-A03-CHANGE-03. Interpret the
  exact scoped warrants and derive the conditional target bound on the
  original candidate and corresponding physical quantity.
- `GL-W46-A03-CHANGE-05` uses GL-W46-A03-CHANGE-04. The original
  scope and warrant documents bind exact source and evidence identities.
- `GL-W46-A03-CHANGE-06` uses GL-W46-A03-CHANGE-05. The original
  request fixes exact physical and numerical criteria. The mathematical
  result distinguishes a sufficient bound from an unresolved one.
- `GL-W46-A03-CHANGE-07` uses GL-W46-A03-CHANGE-06. Reopen the
  independently selected context, observed evidence and role originals.
  Derive the exact conditional bound and verify the original report.
- `GL-W46-A03-CHANGE-08` uses GL-W46-A03-CHANGE-07. Four original
  fixtures cover extrapolation, changed scale, unresolved tolerance,
  unchanged scope and an observed interior location. The exact path
  reaches the conditional upper of 6/5.
- `GL-W46-A03-CHANGE-09` uses GL-W46-A03-CHANGE-08. Twenty typed
  controls refuse missing or swapped warrants, unsupported coverage,
  forged bounds and empirical status in the conditional report.
- `GL-W46-A03-LOCAL-AUDIT` uses GL-W46-A03-CHANGE-09. Recompute exact
  support and scope, original warrant identities and each conditional
  boundary. The independent audit covers 57 exact fixture paths and
  twenty refusals. The exact full replay passed with 110 accepted proofs,
  17 expected rejections and 341 axiom audits.
- `GL-W46-A03-HANDOFF` uses GL-W46-A03-LOCAL-AUDIT and
  GL-W38-A01-HANDOFF. Bind real adopted location, scale, regime and
  independent physical warrants to the candidate. Select separate
  original target evidence for empirical qualification.

- `GL-W46-A04-SCOPE` selects the paired calibration-to-prediction
  discrepancy under one joint law. Original shared bias, correlation,
  prospective selection and held-out partitions remain explicit.
  [Development handoff](../release/formal-handoffs/GL-W46-A04/local-calibration-prediction-composition.json)
- `GL-W46-A04-CHANGE-01` uses GL-W46-A04-SCOPE. The paired variance
  keeps the residual covariance and both bias cross terms. Equal loadings
  cancel the bias on the same draw.
- `GL-W46-A04-CHANGE-02` uses GL-W46-A04-CHANGE-01. The same
  joint law combines the original empirical failures and held-out
  eligibility. The independent physical discrepancy enters separately.
- `GL-W46-A04-CHANGE-03` uses GL-W46-A04-CHANGE-02. The exact
  held-out release retains each enrolled forecast and block. Check
  cross-partition original, physical, bias and dependence separation.
- `GL-W46-A04-CHANGE-04` uses GL-W46-A04-CHANGE-03. Reopen the
  exact original block, forecast and observed records. Require both
  the study freeze and forecast to precede held-out availability.
- `GL-W46-A04-CHANGE-05` uses GL-W46-A04-CHANGE-04. The exact
  original study and release retain every prospective trial, and reject
  calibration or forecast reuse of observed payloads.
- `GL-W46-A04-CHANGE-06` uses GL-W46-A04-CHANGE-05. The exact
  independent physical transfer supplies the scoped correction radius.
- `GL-W46-A04-CHANGE-07` uses GL-W46-A04-CHANGE-06. Reopen the
  same-law original empirical risk, event and witness records.
- `GL-W46-A04-CHANGE-08` uses GL-W46-A04-CHANGE-07. The rational
  Gram witness proves the covariance positive semidefinite, including
  singular cases, and gives the exact correlated contrast variance.
- `GL-W46-A04-CHANGE-09` uses GL-W46-A04-CHANGE-08. Bind the moment
  basis before the freeze and the variance report to the exact study,
  release and law.
- `GL-W46-A04-CHANGE-10` uses GL-W46-A04-CHANGE-09. The original
  combined request selects exact study, empirical, physical and covariance
  roots and freezes the numerical error and coverage criteria.
- `GL-W46-A04-CHANGE-11` uses GL-W46-A04-CHANGE-10. The exact original
  certificates report conditional coverage and variance under the same
  selected law. Independent premises cannot alias held-out originals.
- `GL-W46-A04-CHANGE-12` uses GL-W46-A04-CHANGE-11. The original
  synthetic study freezes both held-out blocks. Its joint coverage is
  7/10, the upper is 17/10 and the correlated variance is 17. A higher
  original coverage requirement remains unresolved.
- `GL-W46-A04-CHANGE-13` uses GL-W46-A04-CHANGE-12. Eighteen typed
  controls preserve exact prospective chronology, separation, original
  risk, physical scope and covariance.
- `GL-W46-A04-LOCAL-AUDIT` uses GL-W46-A04-CHANGE-13. Independently
  verify original chronology, shared risk, all signed covariance terms,
  physical error and separate conditional outcomes. The audit covers
  70 original fixture paths and 18 typed refusals. The full combined
  candidate replay passed with 111 accepted proofs, 17 expected rejections
  and 358 axiom audits.
- `GL-W46-A04-HANDOFF` uses GL-W46-A04-LOCAL-AUDIT and
  GL-W38-A01-HANDOFF. Select genuine approved study and independently
  justified risk, physical and covariance premises. Retain the separate
  original real negative-control replay and its adverse decision.

- `GL-W46-RSI01-SCOPE` selects exact rational covariance witnesses at the
  native quantitative validation entry point. A singular covariance has
  a separately checked nonzero null direction.
  [Development handoff](../release/formal-handoffs/GL-W46-RSI01/local-quantitative-covariance-witness.json)
- `GL-W46-RSI01-CHANGE-01` uses GL-W46-RSI01-SCOPE. Exact rational
  elimination yields unit lower and diagonal candidates. A zero pivot uses
  triangular back substitution for its null direction.
- `GL-W46-RSI01-CHANGE-02` uses GL-W46-RSI01-CHANGE-01. The independent
  checker verifies each matrix entry, nonnegative pivots and a nonzero
  singular null direction over the original matrix.
- `GL-W46-RSI01-CHANGE-03` uses GL-W46-RSI01-CHANGE-02. The default
  source decoder accepts only checked factors and classifies an exact
  original matrix with a proved real meaning.
- `GL-W46-RSI01-CHANGE-04` uses GL-W46-RSI01-CHANGE-03. Seven original
  covariance fixtures and a full original assessment retain exact
  correlated and singular matrices, including the nonzero null direction.
- `GL-W46-RSI01-CHANGE-05` uses GL-W46-RSI01-CHANGE-04. The native
  complete validation report carries proofs for both original roles.
- `GL-W46-RSI01-CHANGE-06` uses GL-W46-RSI01-CHANGE-05. Twenty
  native guards cover unsupported original matrices, altered factors,
  invalid null directions and the retained adverse assessment.
- `GL-W46-RSI01-LOCAL-AUDIT` uses GL-W46-RSI01-CHANGE-06. Independently
  recompute exact factors and null directions across 21 original fixture
  paths. The full combined candidate replay passed with 111 accepted
  proofs, 17 expected rejections and 358 axiom audits.
- `GL-W46-RSI01-HANDOFF` uses GL-W46-RSI01-LOCAL-AUDIT and
  GL-W38-A01-HANDOFF. Bind the exact adopted measurement covariance and
  operator to the selected field application.

- `GL-W46-RSI02-SCOPE` selects a pre-outcome original validation
  contract with separate uncertainty, discrepancy, tolerance, threshold
  and physical support. A revision requires a new original contract and
  an independent subsequent evaluation.
  [Development handoff](../release/formal-handoffs/GL-W46-RSI02/local-registered-validation-allowances.json)
- `GL-W46-RSI02-CHANGE-01` uses GL-W46-RSI02-SCOPE. The scalar
  criterion applies the adopted measurement and discrepancy radii plus
  tolerance to the exact observation interval. Its theorems retain strict
  rejection and a closed within-threshold result, with missing and
  threshold-straddling intervals unresolved.
- `GL-W46-RSI02-CHANGE-02` uses GL-W46-RSI02-CHANGE-01. Each
  probabilistic radius matches its original event and marginal on one
  selected joint law. The family coverage theorem applies to both roles on
  the joint success event and charges any shared event once.
- `GL-W46-RSI02-CHANGE-03` uses GL-W46-RSI02-CHANGE-02. Preflight
  the exact original selected criteria, protocol, physical scope and
  clock against the host approval. Replaying the same adoption bytes
  always gives the same criterion.
- `GL-W46-RSI02-CHANGE-04` uses GL-W46-RSI02-CHANGE-03. The adopted
  original basis binds both radius warrants and the tolerance and
  threshold rationales to the exact criteria, scope and adoption time.
- `GL-W46-RSI02-CHANGE-05` uses GL-W46-RSI02-CHANGE-04. Check the
  exact prospective evaluation and exclude its nonempty held-out roster
  from the registered fitting groups.
- `GL-W46-RSI02-CHANGE-06` uses GL-W46-RSI02-CHANGE-05. A revision
  names its exact predecessor, advances the common clock, separates both
  original identities and excludes groups exposed by any earlier attempt.
- `GL-W46-RSI02-CHANGE-07` uses GL-W46-RSI02-CHANGE-06. The
  original forecast and released observation match the permitted scope,
  release time and exact groups. Reopening the same three originals
  preserves the fixed decision and explicitly retains rejection.
- `GL-W46-RSI02-CHANGE-08` uses GL-W46-RSI02-CHANGE-07. Export the
  phased original route through GeoLean. The adopted criterion, basis and
  prospective evaluation share an exact scope before release admission.
  [Replay procedure](proof-environment.md#registered-validation-allowances)
- `GL-W46-RSI02-CHANGE-09` uses GL-W46-RSI02-CHANGE-08. Original
  fixtures retain rejection at `[2, 3]`, an unresolved crossing, a
  closed threshold equality and missing evidence. The new evaluation
  passes on separate groups with conditional failure upper `1/10`.
- `GL-W46-RSI02-CHANGE-10` uses GL-W46-RSI02-CHANGE-09. Twenty-five
  controls refuse substituted allowances, unsupported radius meanings,
  faulty chronology, mismatched evidence, event double-counting and
  reuse of a prior held-out group or release.
- `GL-W46-RSI02-CHANGE-11` uses GL-W46-RSI02-CHANGE-10. Add eleven
  audited declarations for allowance soundness, joint coverage, original
  custody, independent groups and retained rejection to the standalone suite.
- `GL-W46-RSI02-LOCAL-AUDIT` uses GL-W46-RSI02-CHANGE-11. The
  independent audit verifies 56 committed fixture originals and 421
  internal references and recomputes the five output bands and joint
  risk. The exact standalone replay passed with 112 accepted proofs,
  17 expected rejections and 369 axiom audits.
- `GL-W46-RSI02-HANDOFF` uses GL-W46-RSI02-AUDIT and
  GL-W38-A01-HANDOFF. Bind the selected real adopted criteria, physical
  warrant originals and independent releases to the agreed scope and
  verifier. Authentic inputs remain open.

- `GL-W46-RSI03-SCOPE` selects the original instantaneous Flooding R03
  co-datum survey. It uses the registered water and bed elevation vector,
  covariance, exact patch support and nonlinear depth and extent.
  [Development handoff](../release/formal-handoffs/GL-W46-RSI03/local-codatum-flood-observation.json)
- `GL-W46-RSI03-CHANGE-01` uses GL-W46-RSI03-SCOPE. The same shared
  datum offset cancels from the signed elevation vector. The proof
  bounds physical nonnegative depth using the original residual interval.
- `GL-W46-RSI03-CHANGE-02` uses GL-W46-RSI03-CHANGE-01. Missing and
  one-sided elevations retain their exact evidence forms. The proof
  yields only justified depth endpoints.
- `GL-W46-RSI03-CHANGE-03` uses GL-W46-RSI03-CHANGE-02. Pointwise
  coverage on the registered patch bounds physical wet area. Missing
  depth leaves the full possible patch area at a positive threshold.
- `GL-W46-RSI03-CHANGE-04` uses GL-W46-RSI03-CHANGE-03. Physical
  extent over the exact measurable disjoint support is bounded by the
  registered sum of patch areas.
- `GL-W46-RSI03-CHANGE-05` uses GL-W46-RSI03-CHANGE-04. Exact patch
  areas and endpoints bound the normalized physical depth integral.
  Missing patch upper endpoints leave the upper mean open.
- `GL-W46-RSI03-CHANGE-06` uses GL-W46-RSI03-CHANGE-05. The original
  two-role covariance retains its factor witness and the signed
  same-law contrast variance retains the cross term.
- `GL-W46-RSI03-CHANGE-07` uses GL-W46-RSI03-CHANGE-06. The exact
  original freezes the model, chart, datum, time, units and target map.
  Patch supports and named cells are unique and their areas close.
- `GL-W46-RSI03-CHANGE-08` uses GL-W46-RSI03-CHANGE-07. The original
  measured hydraulic run matches the published prospective scope and
  recorded implementation, input, workload, receipt and output roots.
- `GL-W46-RSI03-CHANGE-09` uses GL-W46-RSI03-CHANGE-08. The patch
  basis binds both instruments, equal datum loading, the original matrix
  and law, and a separate signed residual warrant.
- `GL-W46-RSI03-CHANGE-10` uses GL-W46-RSI03-CHANGE-09. The original
  prospective partition reserves each water and bed role over the exact
  patch calibration and excludes prior observation keys.
- `GL-W46-RSI03-CHANGE-11` uses GL-W46-RSI03-CHANGE-10. The later
  original release binds each reserved reading or its explicit absence
  and excludes public and previously exposed original digests.
- `GL-W46-RSI03-CHANGE-12` uses GL-W46-RSI03-CHANGE-11. Original
  elevations match the reserved instrument, scope, support and release
  clock. Missing source bodies require explicit release absence.
- `GL-W46-RSI03-CHANGE-13` uses GL-W46-RSI03-CHANGE-12. The adopted
  method retains every patch calibration, signed role and tolerance. All
  conditional warrants match the exact selected joint law and events.
- `GL-W46-RSI03-CHANGE-14` uses GL-W46-RSI03-CHANGE-13. Joint coverage
  applies to the signed residual bands on their same-law success event.
  Deterministic premises apply throughout their admitted support.
- `GL-W46-RSI03-CHANGE-15` uses GL-W46-RSI03-CHANGE-14. The exact
  measured output supplies the original prediction vector on the same
  scope and input, with the complete named targets and area limit.
- `GL-W46-RSI03-CHANGE-16` uses GL-W46-RSI03-CHANGE-15. Exact
  discrepancy bounds support a strict adverse result or a closed
  within-threshold result and retain an unknown upper endpoint.
- `GL-W46-RSI03-CHANGE-17` uses GL-W46-RSI03-CHANGE-16. Prepare the
  exact candidate, run, output, calibration, and published survey lineage
  from public originals and host-authenticated metadata.
- `GL-W46-RSI03-CHANGE-18` uses GL-W46-RSI03-CHANGE-17. The exact
  released pair supplies the corresponding ordered patch projection.
  Missing and censored evidence, covariance and residual warrants remain
  visible in the source-bound result.
- `GL-W46-RSI03-CHANGE-19` uses GL-W46-RSI03-CHANGE-18. Export the
  phased original survey route and derive the fixed cell-depth and
  extent comparisons from exact candidate, release and method lineage.
  [Replay procedure](proof-environment.md#flooding-r03-co-datum-observation)
- `GL-W46-RSI03-CHANGE-20` uses GL-W46-RSI03-CHANGE-19. The exact
  originals retain the repeated bed reading, bounded wet patch, censored
  dry patch, missing patch, and conditional failure upper `1/10`.
  Alpha depth passes, beta depth stays unresolved and extent is adverse.
- `GL-W46-RSI03-CHANGE-21` uses GL-W46-RSI03-CHANGE-20. Twenty-seven
  controls exercise geometry, scope, covariance, time, custody, risk and
  original reading roles, including four typed original reading refusals.
- `GL-W46-RSI03-CHANGE-22` uses GL-W46-RSI03-CHANGE-21. Register 30
  verified declarations from the nonlinear proof, covariance, risk and
  original custody path in the standalone audit.
- `GL-W46-RSI03-LOCAL-AUDIT` uses GL-W46-RSI03-CHANGE-22. The
  independent audit verifies 67 fixture originals and 548 original
  references and recomputes the exact patch, cell and extent bounds,
  decisions and covariance. The exact standalone candidate passed 113
  accepted proofs, 17 expected rejections and 399 axiom audits.
- `GL-W46-RSI03-HANDOFF` uses GL-W46-RSI03-AUDIT and
  GL-W38-A01-HANDOFF. The accepted formal return needs the genuine
  independently measured hydraulic run, adopted survey scope, joint
  calibration and sealed field releases on the exact patch supports.

- `GL-W46-SCI01-SCOPE` selects original calibrated dated controls and
  the named age-depth model. Preserve applicable reservoir and shared
  error warrants, epoch and orientation, hiatus sides, reworking and
  mixing, and the custody distinction for independent and tuned dates.
  [Development handoff](../release/formal-handoffs/GL-W46-SCI01/local-source-bound-dated-controls.json)
- `GL-W46-SCI01-CHANGE-01` uses GL-W46-SCI01-SCOPE. The original
  calibrated date range uses its exact epoch, unit and orientation. The
  material enclosure retains signed laboratory, reservoir and shared
  systematic corrections in the same years.
- `GL-W46-SCI01-CHANGE-02` uses GL-W46-SCI01-CHANGE-01. The adopted
  in-situ or reworking mechanism projects the warranted two-sided or
  one-sided deposition constraint. Mixed attribution remains open.
- `GL-W46-SCI01-CHANGE-03` uses GL-W46-SCI01-CHANGE-02. Retain every
  labelled mixture component whose original source age support intersects
  the material date. An empty retained set is conditionally adverse.
- `GL-W46-SCI01-CHANGE-04` uses GL-W46-SCI01-CHANGE-03. The shared
  original sampler exposes the exact location, contact side and full
  calibration support with the existing sampled age coefficients.
- `GL-W46-SCI01-CHANGE-05` uses GL-W46-SCI01-CHANGE-04. The
  calibrated profile and signed hiatus gap retain one common parameter
  across the exact two sides of the contact.
- `GL-W46-SCI01-CHANGE-06` uses GL-W46-SCI01-CHANGE-05. Project the
  separate laboratory and reservoir corrections onto the adopted signed
  systematic interval for an exact checked material-age witness.
- `GL-W46-SCI01-CHANGE-07` uses GL-W46-SCI01-CHANGE-06. The original
  study reserves precise contacts and controls. It separates independent
  specimens from fitting, calibration, tuned and prior specimens.
- `GL-W46-SCI01-CHANGE-08` uses GL-W46-SCI01-CHANGE-07. The
  original calibration binds the exact authorized calendar axis, curve
  alternatives and separate signed correction evidence.
- `GL-W46-SCI01-CHANGE-09` uses GL-W46-SCI01-CHANGE-08. The original
  mechanism binds the same specimen and horizon with separately checked
  reworking or mixture support.
- `GL-W46-SCI01-CHANGE-10` uses GL-W46-SCI01-CHANGE-09. Bound the exact
  original archive and both endpoints of the declared continuous contact
  or hiatus. The fixture retains the hiatus gap `[4, 6]` and zero
  continuous gap, and refuses a wrong kind or interior point.
- `GL-W46-SCI01-CHANGE-11` uses GL-W46-SCI01-CHANGE-10. The
  `geolean-dated-control-release/1` manifest binds the exact study,
  custody clock, and complete control, specimen and role roster before
  opening any date. It preserves explicit absences and guards independent
  dates against reuse of diagnostic, prior and public originals.
- `GL-W46-SCI01-CHANGE-12` uses GL-W46-SCI01-CHANGE-11. Select the
  exact registered control and open only its admitted date body. Check
  the original pin, study, specimen, location, mechanism, calibration,
  availability and the authorized calendar axis. Preserve every named
  curve alternative with its ordered interval and retain explicit absence.
- `GL-W46-SCI01-CHANGE-13` uses GL-W46-SCI01-CHANGE-12. Join each
  verified reading with the matching registered curve and signed offset
  terms. Preserve mode order, exact calendar-year material age bounds
  and explicit missingness. The standalone original-byte fixture checks
  two distinct correction ranges, absence and 17 refusals.
- `GL-W46-SCI01-CHANGE-14` uses GL-W46-SCI01-CHANGE-09 and
  GL-W46-SCI01-CHANGE-13. Join each material alternative with the
  prospectively registered mechanism for the same control. The
  original-byte fixture checks in-situ, bounded and one-sided reworking,
  mixed source compatibility, absence, and original-role refusals.
- `GL-W46-SCI01-CHANGE-15` uses GL-W46-SCI01-CHANGE-10 and
  GL-W46-SCI01-CHANGE-14. Intersect the original affine parameter
  interval at each enrolled horizon with each applicable deposition
  constraint. Preserve possible, adverse and unresolved modes and
  absent dates. Verify both slope directions, flat ages and a boundary.
- `GL-W46-SCI01-CHANGE-16` uses GL-W46-SCI01-CHANGE-06 and
  GL-W46-SCI01-CHANGE-15. At the common archive parameter, compute the
  exact signed systematic range for in-situ and bounded reworked modes.
  Reconstruct the original apparent age, material age and separate
  laboratory and reservoir errors. Test exact, empty and unresolved
  ranges, absent dates and parameters outside the archive domain.
- `GL-W46-SCI01-CHANGE-17` uses GL-W46-SCI01-CHANGE-16. A registered
  one-sided reworking mechanism uses the original calibrated material
  upper age to recover the exact signed systematic interval. The
  fixture checks a feasible lead, the zero-lead boundary, and an empty
  intersection at an infeasible deposition age.
- `GL-W46-SCI01-CHANGE-18` uses GL-W46-SCI01-CHANGE-07 and
  GL-W46-SCI01-CHANGE-17. For one selected alternative per released
  control, check the exact group roster at a common archive parameter.
  Prove that intersected systematic ranges use the same signed bias.
  Retain each role and distinguish adverse and incomplete results.
- `GL-W46-SCI01-CHANGE-19` uses GL-W46-SCI01-CHANGE-18. Construct each
  control's entire checked alternative roster from the original release.
  Preserve exact curve pins, order, roles, and a single choice for an
  explicitly absent date. Verify the complete nonempty choice roster.
- `GL-W46-SCI01-CHANGE-20` uses GL-W46-SCI01-CHANGE-19. Verify the
  registered group and its branch count before enumeration. The exact
  ordered product preserves all admitted choices. Two original controls
  verify four branches, the exact cap boundary, roster refusals and the
  difference between incomplete and adverse branches.
- `GL-W46-SCI01-CHANGE-21` uses GL-W46-SCI01-CHANGE-20. Assess all
  admitted branches at the fixed archive coordinate. A possible result
  retains one exact branch and a common-correction witness. An adverse
  result excludes every branch. Incomplete remains explicit. A cap
  refusal carries no assessment.
- `GL-W46-SCI01-CHANGE-22` uses GL-W46-SCI01-CHANGE-11 and
  GL-W46-SCI01-CHANGE-21. Evaluate the exact registered independent
  subsequence of each branch separately. Preserve original roles and
  distinguish a missing independent reading from a group with no
  independent controls. Prove each original reading's release clock.
- `GL-W46-SCI01-CHANGE-23` uses GL-W46-SCI01-CHANGE-12,
  GL-W46-SCI01-CHANGE-15 and GL-W46-SCI01-CHANGE-22. Reopen the original
  study, release, epoch and registered control packets in the compiled
  group replay. Verify the input roster and independent-source aliases
  before preparing capped branches and their role-scoped decisions.
- `GL-W46-SCI01-CHANGE-24` uses GL-W46-SCI01-CHANGE-10 and
  GL-W46-SCI01-CHANGE-23. Reopen every registered contact at the same
  archive coordinate. The original replay retains a signed hiatus and
  zero continuous gap and refuses missing, reordered, swapped or
  hidden contact evidence.
- `GL-W46-SCI01-CHANGE-25` uses GL-W46-SCI01-CHANGE-08 and
  GL-W46-SCI01-CHANGE-24. Prove exact age-band invariance for the same
  authorized canonical endpoints under unit and direction changes.
  Original BP and CE replays agree on held-out decisions and the
  registered contact gap. An unregistered calendar epoch is refused.
- `GL-W46-SCI01-LOCAL-AUDIT` uses GL-W46-SCI01-CHANGE-25. The pinned
  standalone candidate passed 115 accepted proofs, 17 expected
  rejections and 465 named axiom audits, including 66 declarations
  from the source-bound chronology path.
- `GL-W46-SCI01-HANDOFF` uses GL-W46-SCI01-AUDIT and
  GL-W38-A01-HANDOFF. It requires the selected adopted calibration and
  chronology sources, independent released date originals and the
  corresponding exact approval and proof return.

- `GL-W46-SCI02-SCOPE` selects the finite original joint fossil
  observation likelihood and its adopted shared response. Retain
  terminal detection and classifier uncertainty, explicit reporting
  outcomes, and the independent specimen and calibration premises.
  [Development handoff](../release/formal-handoffs/GL-W46-SCI02/local-joint-assemblage-observations.json)
- `GL-W46-SCI02-CHANGE-01` uses GL-W46-SCI02-SCOPE. Prove exact
  terminal-call compatibility and the admitted path sum. The positive
  and adverse fixtures distinguish negative, unreported and unknown
  observations and check their exact likelihoods at one shared fraction.
- `GL-W46-SCI02-CHANGE-02` uses GL-W46-SCI02-CHANGE-01. Prove the
  original assay preserves the physical subset order and two normalized
  endmember laws. Their convex mixture is normalized, with exact
  observed-event likelihood bounds. Refuse adverse original masks and
  terminal weights.
- `GL-W46-SCI02-CHANGE-03` uses GL-W46-SCI02-CHANGE-02. Bind the exact
  normalized latent-history weights to their truth responses. The two
  ordered likelihoods use the same shared fraction and the posterior
  normalizes under a positive conditioning event. Original packets
  verify four observed calls and reject invalid conditioning and mass.
- `GL-W46-SCI02-CHANGE-04` uses GL-W46-SCI02-CHANGE-03. Bind the
  selected packet and complete measured evidence roster. The admitted
  result preserves original bytes and decoded role order. Refuse
  reordered, missing, stale, aliased and rejected originals.
- `GL-W46-SCI02-CHANGE-05` uses GL-W46-SCI02-CHANGE-04. Decode the
  bound original acquisition. Check the same assay, classifier,
  opportunity, genealogy, specimen, event, association, unit effort
  and calls. Distinguish unreported and unknown original observations.
- `GL-W46-SCI02-CHANGE-06` uses GL-W46-SCI02-CHANGE-05. Bind the
  original observation register to its chronology and assay and each
  exact acquisition to its registered fit, withheld or tuned role.
  Refuse duplicate source, specimen or deposit-family identities and
  preserve the registered fitting roster.
- `GL-W46-SCI02-CHANGE-07` uses GL-W46-SCI02-CHANGE-06. Reopen the
  entire acquisition and genealogy roster at its exact assay. Bind the
  active acquisition bytes and prove withheld source and deposit-family
  separation. Refuse missing, altered and reused originals.
- `GL-W46-SCI02-CHANGE-08` uses GL-W46-SCI02-CHANGE-07. Bind the
  selected original ancestry warrant and complete acquisition and
  genealogy roster. Refuse shared specimen, image crop and site roots,
  including a shared crop parent with distinct acquisition files.
- `GL-W46-SCI02-CHANGE-09` uses GL-W46-SCI02-CHANGE-08. Reopen the
  exact calibration plan and register, including the selected assay,
  regime, risk, precision and original trial and stream rosters. Check
  reference-family and source separation from observation custody.
- `GL-W46-SCI02-CHANGE-10` uses GL-W46-SCI02-CHANGE-09. Bind each
  original reference, taphonomy and classification stream to its method
  and complete registered trial roster. Preserve nullable masks, unit
  opportunity, unknown and unreported calls, and original upstream pins.
- `GL-W46-SCI02-CHANGE-11` uses GL-W46-SCI02-CHANGE-10. Reopen all
  three streams and the exact upstream and genealogy originals. Require
  distinct acquisition identities and separation from occupied observed
  or ancestry sources.
- `GL-W46-SCI02-CHANGE-12` uses GL-W46-SCI02-CHANGE-11. Join the three
  original role streams by registered trial and family in plan order.
  Check known truth, physical containment, process blanks and positive
  reference support while retaining explicit missing measurements.
- `GL-W46-SCI02-CHANGE-13` uses GL-W46-SCI02-CHANGE-12. Derive the exact
  compatible truth and terminal paths for every original reference trial.
  Preserve missing truth, coarsened calls and adverse empty support.
- `GL-W46-SCI02-CHANGE-14` uses GL-W46-SCI02-CHANGE-02 and
  GL-W46-SCI02-CHANGE-13. Enforce unique physical path identities and
  positive support in at least one endmember. Refuse duplicate physical
  paths with different weights and paths with two zero weights.
- `GL-W46-SCI02-CHANGE-15` uses GL-W46-SCI02-CHANGE-14. Enumerate
  the distinct nontrivial calibration events from the adopted assay.
  Prove exact membership and both endmember mass bounds.
- `GL-W46-SCI02-CHANGE-16` uses GL-W46-SCI02-CHANGE-13 and
  GL-W46-SCI02-CHANGE-15. Count original possible opportunities and
  certain hits or exclusions for each fixed event. Preserve missing
  truth, ambiguity and adverse path support.
- `GL-W46-SCI02-CHANGE-17` uses GL-W46-SCI02-CHANGE-16. Compute the
  exact finite binomial upper-tail numerator and compare it to rational
  risk. Prove the normalization and check the inclusive cutoff and
  boundary probabilities.
- `GL-W46-SCI02-CHANGE-18` uses GL-W46-SCI02-CHANGE-17. Split the
  exact upper tail by success or failure on the last trial. Prove the
  normalized recurrence for both adjacent cutoffs and check edge cases.
- `GL-W46-SCI02-CHANGE-19` uses GL-W46-SCI02-CHANGE-18. Prove that the
  normalized tail decreases with the cutoff and increases with success
  weight at fixed positive total weight. Check the dyadic endmembers.
- `GL-W46-SCI02-CHANGE-20` uses GL-W46-SCI02-CHANGE-19. Prove the exact
  zero and full success endmembers and assemble the initial registered
  dyadic bracket for a positive attainable cutoff and risk in (0, 1).
- `GL-W46-SCI02-CHANGE-21` uses GL-W46-SCI02-CHANGE-20. Bisect using the
  inclusive integer risk comparison, prove strict width decrease, and
  certify the greatest admitted index from the adjacent final pair.
- `GL-W46-SCI02-CHANGE-22` uses GL-W46-SCI02-CHANGE-16 and
  GL-W46-SCI02-CHANGE-21. Derive both exact rational event limits from the
  original feasible counts. Keep the separate zero-count convention and
  the proof of each positive-count search.
- `GL-W46-SCI02-CHANGE-23` uses GL-W46-SCI02-CHANGE-15 and
  GL-W46-SCI02-CHANGE-22. Allocate the original family risk across both
  bounds of every adopted event. Prove exact roster membership and the
  total risk budget, including the empty roster case.
- `GL-W46-SCI02-CHANGE-24` uses GL-W46-SCI02-CHANGE-23 and
  GL-W46-SCI01-CHANGE-15. Restrict the shared mixture by one exact affine
  event interval and prove membership for every real mixture fraction.
- `GL-W46-SCI02-CHANGE-25` uses GL-W46-SCI02-CHANGE-16,
  GL-W46-SCI02-CHANGE-22 and GL-W46-SCI02-CHANGE-24. Bind each enrolled
  event restriction to the original joined trials, the two certified
  dyadic limits and the original exact endmember masses.
- `GL-W46-SCI02-CHANGE-26` uses GL-W46-SCI02-CHANGE-23 and
  GL-W46-SCI02-CHANGE-25. Replay the whole assay roster with the exact
  original reference precision and family risk. Retain all incompatible
  trial identities and prove the exact event order.
- `GL-W46-SCI02-CHANGE-27` uses GL-W46-SCI02-CHANGE-26. Intersect the
  entire exact event roster on one shared unit-interval fraction. Prove
  exact real membership and distinguish narrowed and empty support.
- `GL-W46-SCI02-CHANGE-28` uses GL-W46-SCI02-CHANGE-26 and
  GL-W46-SCI02-CHANGE-27. Report incompatible original trials separately
  from empty shared support. Prove exactly when a supported band exists.
- `GL-W46-SCI02-CHANGE-29` uses GL-W46-SCI02-CHANGE-28 and
  GL-W46-SCI02-CHANGE-04. Require the packet's declared mixture interval
  to match the recomputed calibration, and bind the normalized
  original observation likelihood to that same shared fraction.
- `GL-W46-SCI02-CHANGE-30` uses GL-W46-SCI02-CHANGE-03 and
  GL-W46-SCI02-CHANGE-29. Derive both histories' endpoint likelihoods
  and conditioning masses and prove affinity on the same calibrated
  mixture, keeping zero endpoint conditioning visible.
- `GL-W46-SCI02-CHANGE-31` uses GL-W46-SCI02-CHANGE-30. Certify exactly
  where conditioning is positive on the calibrated band, including
  singleton support and a zero-conditioning endpoint.
- `GL-W46-SCI02-CHANGE-32` uses GL-W46-SCI02-CHANGE-31. Prove sharp
  posterior bounds from the positive-conditioning endpoints and retain
  exact endpoint witnesses, including the one-endpoint case.
- `GL-W46-SCI02-CHANGE-33` uses GL-W46-SCI02-CHANGE-29 and
  GL-W46-SCI02-CHANGE-32. Bind both sharp posterior bands to the
  calibrated original packet and enclose its registered posterior.
- `GL-W46-SCI02-CHANGE-34` uses GL-W46-SCI02-CHANGE-31 and
  GL-W46-SCI02-CHANGE-33. Decide the target comparison with one half
  on the positive-conditioning band and prove its uniform or witnessed
  status with exact original endpoint evidence.
- `GL-W46-SCI02-CHANGE-35` uses GL-W46-SCI02-CHANGE-08,
  GL-W46-SCI02-CHANGE-11, GL-W46-SCI02-CHANGE-29 and
  GL-W46-SCI02-CHANGE-34. Compose one owned original-study entry point
  with staged scope and custody failures and the exact posterior result.
- `GL-W46-SCI02-CHANGE-36` uses GL-W46-SCI02-CHANGE-35. Decode and bind
  one separately selected original manifest for every input role,
  including the exact exposure scope and ordered reference originals.
- `GL-W46-SCI02-CHANGE-37` uses GL-W46-SCI02-CHANGE-35 and
  GL-W46-SCI02-CHANGE-36. Require manifest agreement before the original
  study, and retain the exact manifest and selected roles with its result.
- `GL-W46-SCI02-CHANGE-38` uses GL-W46-SCI02-CHANGE-37. Render the exact
  selected study and source roles as a versioned report with reduced
  rational values and explicit conditioning and preference.
- `GL-W46-SCI02-CHANGE-39` uses GL-W46-SCI02-CHANGE-38. Resolve and measure
  the separately approved manifest and exact role attachments. Use
  structural dyadic recursion for bounded kernel reduction and verify
  the fixed positive and typed refusal proof sources.
- `GL-W46-SCI02-CHANGE-40` uses GL-W46-SCI02-CHANGE-39. Run the owned
  proof against the selected installation and bind its emitted exact
  report and independent refusal receipts to the measured proof.
- `GL-W46-SCI02-CHANGE-41` uses GL-W46-SCI02-CHANGE-40. Run
  `tools/replay_assemblage_study.py` over the separately pinned manifest,
  original content store and proof environment. Publish the exact manifest,
  source closure, proof, execution and scientific report or typed refusal.
  For a synthetic rerun use
  `tests/fixtures/assemblage_original_study.json`. Write each case's
  manifest string as ASCII, add the original attachment strings as exact
  ASCII bytes to the content store, and use the case's selected digest.
- `GL-W46-SCI02-LOCAL-AUDIT` uses GL-W46-SCI02-CHANGE-41. The pinned
  standalone candidate passed 116 accepted proofs, 17 expected
  rejections and 590 named axiom audits, including 125 public fossil
  declarations. The original fossil fixture checked 235 conditions
  and printed 126 audits. The installed synthetic study retained its
  exact report, and the stale-calibration replay retained its refusal.
- `GL-W46-SCI02-HANDOFF` uses GL-W46-SCI02-AUDIT and
  GL-W38-A01-HANDOFF. Select the adopted response and deposit evidence,
  independent reference and held-out originals, complete specimen
  ancestry, and the registered transfer and shift controls. Bind these
  to the approved release environment and an independent signed return.

- `GL-W47-A02` replays an original two-world historical packet and proves
  the corresponding nonempty point or set warrant from compatible
  readings under its declared model. The fixtures warrant the point `4`
  and the enclosure `[3, 4]` with mechanism abstention, and handle the
  empty-world case. The replay refuses the stale point claim, reused
  fitting source and unsupported causal claim. The controlled study's
  exact upstream bindings remain open.
  [Replay procedure](proof-environment.md#two-world-identification-warrants)
  · [Development handoff](../release/formal-handoffs/GL-W47-A02/local-identification-warrants.json)
- `GL-E2E-IDENTIFICATION` composes the forward and inverse proof paths on
  the same original protocol, FEM report, request, registration and
  ordered histories. It derives confirmation support from the original
  checked age cells and separates an outer support set from a witnessed
  point. The archived development replay binds the forward result to
  the resolved inverse inputs and refuses a cross-protocol substitution.
  A positive replay of the complete candidate inverse and identification
  publications in the same run remains open.
  [Replay procedure](proof-environment.md#registered-study-identification)
  · [Development handoff](../release/formal-handoffs/GL-E2E-IDENTIFICATION/local-study-binding.json)
- `GL-E2E-IDENTIFICATION-CHANGE-02` uses GL-E2E-IDENTIFICATION-CHANGE-01,
  GL-E2E-FORWARD-UQ-CHANGE-02 and GL-E2E-INVERSE-UQ-CHANGE-03.
  Generate one proof over both original invocations and the exact
  identification document. Audit the shared files and FEM bounds and
  prove refusal of a byte-different request. The combined soundness
  declaration type-checks given successful replay.
  [Owned replay record](../release/formal-handoffs/GL-E2E-IDENTIFICATION/local-owned-shared-study.json)
- `GL-E2E-IDENTIFICATION-CHANGE-03` uses GL-E2E-IDENTIFICATION-CHANGE-02.
  Decode the original fitted identification publication before the
  forward and inverse replays. Prove refusal of the incomplete original,
  then check that successful replay still compares the published fitted
  result against the checked inverse result.
- `GL-E2E-IDENTIFICATION-CHANGE-04` uses GL-E2E-IDENTIFICATION-CHANGE-03,
  GL-E2E-FORWARD-UQ-CHANGE-03 and GL-E2E-INVERSE-UQ-CHANGE-03.
  Select both published inventories and their proof requests, the
  original identification digest, and a pinned proof environment.
  Run the combined command and preserve the exact selection and object
  for an accepted study. Check the stale pin and incomplete controls.
- `GL-E2E-FORWARD-UQ` binds the forward publication to the source and
  execution protocols, the separate numerical request, and the registered
  FEM loads. Its proof covers the exact diffusion mean and both reservoirs
  in both histories at the same continuum output. It proves the exact
  continuous-time response integral and constructs solutions for the
  registered coefficients. SciCert candidate binding remains open.
  [Forward checker and proofs](../lean/GeoLean/Dynamics/E2EForwardPublication.lean)
  · [Development replay](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-registered-forward-publication.json)
  · [Replay command](proof-environment.md#registered-forward-publication)
- `GL-E2E-FORWARD-UQ-CHANGE-02` uses GL-E2E-FORWARD-UQ-CHANGE-01.
  Measure the six original forward documents and all five custody
  digests. Compile `RegisteredForwardInput.certified` in the selected
  installation and verify the original replay and three adverse controls.
- `GL-E2E-FORWARD-UQ-CHANGE-03` uses GL-E2E-FORWARD-UQ-CHANGE-02 and
  the prepared forward request and role map. Check the independently
  selected inventory, remeasure the declared files, and replay the
  exact original publication through the candidate command.
  [Owned replay record](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-owned-forward-ingress.json)
- `GL-E2E-FORWARD-UQ-CHANGE-04` uses `GL-E2E-FORWARD-UQ-CHANGE-03` and
  `GL-W48-E2E01-CHANGE-05`. Reopen the selected execution protocol and
  alignment, match their declared affine and FEM registration to the
  checked base replay, and require the exact registered horizon. Derive
  the two prospective coupled models from the original offsets. Project
  both terminal coordinates using the same Taylor and forcing error
  calculation used for fitted trajectory replay. Prove that a later
  original candidate with the same law, initial state and time lies in
  its projected box. Run both histories and refuse foreign alignment,
  changed terminal time and decoupled model controls. The candidate
  publication and its statistical consumer need the same coupled law.
  [Coupled forward projection](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-coupled-forward-projection.json)
- `GL-E2E-FORWARD-UQ-CHANGE-05` uses `GL-E2E-FORWARD-UQ-CHANGE-04` and
  `GL-W48-E2E01-CHANGE-06`. Decode the selected original forward report
  and diffusion source. Require the coupled forcing transfer, match the
  registration and original affine source, and compare the exact ordered
  terminal rows, horizon, diffusion mean and FEM bounds with the same
  projection used by the inverse fit. Require the published forward
  replay before checking the original statistics and prove coverage at
  the published values. Replay the retained scaled report through its
  original rule, then check local coupled report bytes and reject one-field
  changes to the law, gain, FEM packet, horizon, terminal rows and
  observation-use flag. A released coupled publication remains required
  for `GL-E2E-FORWARD-UQ-BIND-REQUEST` and the selected composed root.
  [Coupled forward report evidence](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-coupled-forward-publication.json)
- `GL-E2E-INVERSE-UQ` has a proof binding the fitted count products to
  the original observation replay. The development kernel replay verifies
  eight fit and calibration count factors across the two registered histories,
  positive count products for both histories, and exclusion of all
  confirmation count factors. The development replay also reconstructs
  both archived affine age modes, retains their four history-mode pairs,
  and checks that the normalizer enclosure contains the published nominal
  value. The registered readout theorem covers every time in a mode using
  the intersecting trajectory segments and the continuum FEM forcing law.
  The development replay now uses the same registered publication for
  both continuous modes. It encloses a positive common normalizer and
  the four history-mode probabilities using the original fitted counts.
  The proof constructs an affine ODE solution at the registered initial
  state and rejects a changed readout digest. A fresh CLI run rebuilt
  all four proof modules from the original inputs.
  [Source-bound fitted count theorem](../lean/GeoLean/Statistics/E2EFossilPosterior.lean)
  · [Joint mode theorems](../lean/GeoLean/Statistics/E2EJointFittedModes.lean)
  · [Registered readout bound](../lean/GeoLean/Statistics/E2ETrajectoryReadout.lean)
  · [Development fitted-count replay](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-fitted-counts.json)
  · [Archived affine mode replay](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-affine-modes.json)
  · [Registered posterior replay](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-registered-posterior.json)
  · [Replay command](proof-environment.md#registered-affine-posterior)
- The shared-age checker proves that the registered dyadic cells cover
  the entire continuum interval. Its outer fit projection requires an
  audited trajectory and age set for every cell. A kernel fixture keeps
  the fitted cell despite an empty confirmation window, rejects an omitted
  cell and an invented age set, and checks the singleton partition for an
  exact continuum value. A fresh replay reconstructs all three archived
  shared-age groups, the two equal prior weights and the four closed
  continuum cells. The fit publication checker uses the complete registered
  history roster and verifies each mask, the union, and the attained
  histories against the original replay. Its kernel fixture proves
  one compatible history and excludes the other at the same continuum
  quantity. The fitted posterior checker reuses each history's verified
  fit trajectories. It bounds the normalizer and any published
  probabilities across the full partition using the fitted count products.
  The ordering checker verifies the published ordering and registered
  lag-window probabilities with those weights on the same continuum
  cells. For a positive lag lower bound it encloses both updated history
  weights. The signed age-difference checker verifies exact per-cell
  age extrema, their union, and complete age assignments for every
  ordering claimed at the physical continuum quantity. The combined
  inverse checker reads a single original report and checks all four
  sections using one fit replay and one set of posterior cells.
  The input resolver reconstructs the checked context, trajectories and
  fossil terms from the submitted documents. The archived-input run
  resolves three age groups, six fossil observations, and four cells
  per history under a development registration. Binding to a published
  SciCert candidate request remains open.
  [Projection theorem](../lean/GeoLean/Dynamics/ForcedSharedAgeSupport.lean)
  · [Positive and adverse controls](../tests/lean/accept/RegisteredSharedAge.lean)
  · [Archived registration replay](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-registration.json)
  · [Fit publication checker](../lean/GeoLean/Dynamics/SharedAgeFitPublication.lean)
  · [Fit publication controls](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-fit-publication.json)
  · [Posterior publication checker](../lean/GeoLean/Dynamics/SharedAgePosteriorPublication.lean)
  · [Posterior publication controls](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-posterior-publication.json)
  · [Ordering and lag publication checker](../lean/GeoLean/Dynamics/SharedAgeOrderingPublication.lean)
  · [Ordering and lag controls](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-ordering-publication.json)
  · [Signed age-difference checker](../lean/GeoLean/Dynamics/SharedAgeDifferencePublication.lean)
  · [Signed age-difference controls](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-difference-publication.json)
  · [Combined inverse checker](../lean/GeoLean/Dynamics/SharedAgeInversePublication.lean)
  · [Combined inverse replay](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-inverse-publication.json)
  · [Original input resolver](../lean/GeoLean/Dynamics/SharedAgeInverseInputs.lean)
  · [Archived input-resolution run](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-shared-age-input-resolution.json)
  · [Candidate ingress controls](../release/formal-handoffs/GL-E2E-INVERSE-UQ/local-candidate-ingress-controls.json)
- `GL-E2E-STATISTICAL-COVERAGE` has a kernel proof bound to the original
  17-byte-row registration. It proves the fixed nominal row threshold and
  at least `19/20` joint coverage of the four targets under the registered
  enclosures and uniform product law. The retained tape replay checks all
  20 campaign intervals and their successful containment. The candidate
  binding still requires the shared-FEM study publication and independent
  acquisition and custody evidence.
  [Original registration and tape replay](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-joint-confirmation.json)
  · [Replay procedure](proof-environment.md#retained-joint-confirmation)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-02` uses
  GL-E2E-STATISTICAL-COVERAGE-CHANGE-01. Prove that a checked report
  preserves the frozen campaign order and tape-derived counts, and that
  each declared success covers all four targets under the registered
  enclosures. The retained replay refuses a false success and keeps an
  honest failure in the campaign roster.
  [Campaign evidence](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-campaign-evidence.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-03` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-02`. Replay the same registered design,
  fitting protocol, fitted prior request, tape and report through one Lean
  entry point. Audit the theorem that derives both the conditional `19/20`
  bound and the containment implications for the reported campaigns from
  that replay. Require a fitting-specific refusal for a changed branch prior.
  The local replay reproduced all 20 archived campaign results and passed
  the changed-prior control. Candidate publication and upstream handoffs
  remain prerequisites for `GL-E2E-STATISTICAL-COVERAGE-BIND-REQUEST`.
  [Original study evidence](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-campaign-evidence.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-04` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-03`. Build the shared-history word-law
  module against the current bounded-IID interface and include it in the
  public library. Verify the uniform threshold mass, conditional joint
  coverage and equivalence of the compressed report to indexed intervals
  with failed slots. Run the 256-slot fixture and named axiom audits.
  The fixture preserves one unavailable slot with its full support band.
  Next, combine this arithmetic with `GL-W49-E2E01-CHANGE-06` so the
  witnessed publication supplies the exact ordered slots used for coverage.
  [Shared-history word-law proof](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-shared-history-word-law.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-05` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-04` and `GL-W49-E2E01-CHANGE-06`.
  Resolve the signed execution protocol, fitted statistical procedure, word
  transcript, outcomes and published statistics in the same replay. Derive
  the design from the fitted source, require the exact frozen roster and
  ordered witnessed words, and check the four interval rows, their record
  endpoints and the registered risk budget. Prove that the observed tally
  and conditional coverage come from these checked originals. Run the
  signed 256-slot fixture and controls for replaced words, outcomes,
  roster, posterior bounds, record endpoints, interval, risk and coverage
  below `19/20`.
  Candidate publication and the identification and joint-risk handoffs
  remain prerequisites for `GL-E2E-STATISTICAL-COVERAGE-BIND-REQUEST`.
  [Witnessed statistical replay](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-witnessed-statistics.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-06` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-05` and `GL-E2E-IDENTIFICATION-CHANGE-04`.
  Reuse both original-input proofs on a byte-identical execution protocol.
  Match the direct sampler to the positive fitted normalizer, ordered
  posterior weights, half-even grid cutoff, both histories' forward
  terminal bands and the exact FEM and forcing anchors. Require the
  registered transport limit and fit-only posterior. Run the direct-sampler
  fixture and adverse original controls, then audit the theorem that
  transfers coverage to the matched posterior and physical reference rows.
  Candidate custody and the final upstream handoffs remain prerequisites
  for `GL-E2E-STATISTICAL-COVERAGE-BIND-REQUEST`.
  [Shared-study coverage binding](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-shared-study-coverage.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-07` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-06`, `GL-E2E-IDENTIFICATION-CHANGE-04`
  and `GL-W49-E2E01-CHANGE-06`. Add a verifier-owned command that measures
  the selected forward and inverse inventories, identification, witnessed
  campaign and original statistics. Authenticate the signed proposal before
  opening outcomes, reuse the exact execution bytes, and measure the frozen
  sampler proposal. Compile the combined theorem in the independently pinned
  environment. Retain the proof, object, original identities and named axiom
  audits on acceptance. Exercise stale selection, reserialized execution and
  kernel refusal of an incomplete study using local controls. The candidate
  request, publication and upstream handoffs remain prerequisites for
  `GL-E2E-STATISTICAL-COVERAGE-BIND-REQUEST`.
  [Owned coverage replay](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-owned-shared-study-coverage.json)
  · [Replay procedure](proof-environment.md#shared-study-coverage-binding)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-08` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-07` and `GL-E2E-FORWARD-UQ-CHANGE-04`.
  Decode the selected procedure and identification bytes before replaying
  confirmation outcomes. Match the fitted posterior, both ordered terminal
  rows, the registered horizon and forcing transfer, the direct sampler
  cutoff, and the frozen transport and confirmation roster. Compose the
  preflight with the witnessed replay on the same execution bytes. Audit
  joint coverage conditional on the posterior and terminal enclosures.
  Check a decoded positive and refuse the legacy forcing tag, attenuated
  forcing, changed terminal time and a stale terminal row. Recheck the
  historical witnessed replay. The coupled candidate publication and
  composed root proof remain prerequisites for
  `GL-E2E-STATISTICAL-COVERAGE-BIND-REQUEST`.
  [Coupled coverage development record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-forward-coverage.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-09` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-08` and `GL-E2E-FORWARD-UQ-CHANGE-05`.
  Build a preflight that checks the selected inverse fit, both original
  endpoints, the published forward rows and the frozen statistical design
  without the result, transcript or outcome bytes. After authenticating
  the campaign, give the verifier the unchanged execution and procedure
  to compile that check before the host opens either statistics file or
  outcome file. Bind the resumed Lean replay to the original preflight
  indices. Check a signed local gate with both result files absent and
  verify the owned kernel refusal of an unsuitable study. The authorized
  coupled candidate request and its original publications remain required
  for the installed candidate route.
  [Preflight verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-publication-preflight.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-10` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-09` and `GL-W48-E2E01-CHANGE-07`.
  In the owned replay, use the signed campaign reader to run preflight
  before opening its result files. Resume with the byte-identical execution
  and procedure, and build the final proof from the same verifier-generated
  preflight declarations and the authenticated statistical originals.
  Require both phases to use the measured compiler, environment and import
  cohort. Audit the published coverage theorem, then retain the two sources,
  objects and their joint receipt together. Exercise host controls for an
  absent preflight, changed procedure, refused replay, substituted artifact,
  and changed checker. The authorized request and released coupled
  originals are needed for the candidate run.
  [Owned coupled verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-owned-coupled-coverage.json)
- `GL-E2E-STATISTICAL-COVERAGE-CHANGE-11` uses
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-10`. Emit a canonical handoff manifest
  that records the selected study, authenticated campaign, measured
  checker and retained artifacts. On independent replay, use the external
  manifest digest and compare the authenticated campaign and selected
  statistics pin before either result read. Generate both proof sources
  from the selected originals and check their identities at the two
  stages. Compile in the approved compiler and library environment and
  verify the producer's retained files before publishing the independent
  receipt. Exercise a replaced manifest, changed request or compiler,
  switched campaign, changed preflight or completion source and replaced
  proof object. The installed
  handoff still needs the authorized candidate publications and deployment.
  [Independent handoff verification record](../release/formal-handoffs/GL-E2E-STATISTICAL-COVERAGE/local-coupled-coverage-handoff.json)
- `GL-W49-E2E01` replays the original fixed-count study database and its
  3,844-event hash chain. The proof checks all 768 declared slots across
  the three partitions, registration and exposure order, and uniqueness of
  reward and observation identities. It preserves failed and aborted slots,
  proves replay idempotence, and checks the effect of a supplied withdrawal.
  Independent chronology, acquisition and exact shared-FEM candidate
  binding remain open.
  [Fixed-count lineage replay](../release/formal-handoffs/GL-W49-E2E01/local-fixed-campaign-lineage.json)
  · [Replay procedure](proof-environment.md#retained-fixed-count-campaign-lineage)
- `GL-W49-E2E01-CHANGE-02` uses `GL-W49-E2E01-CHANGE-01` and the
  retained ledger and report from `GL-W49-E2E01-REPLAY-POSITIVE`. Resolve
  the original generation, protocol, activation and per-slot signing
  statements from SQLite. Check the pinned local trust snapshot, signer
  and statement roles, exact attachments and Ed25519 signatures before
  constructing the existing Lean projection. Reuse the same projection
  digest and require rejection of altered or transplanted signatures even
  with matching attachment digests. The replay verified 2,307 historical
  signatures and all 768 original slots. Independent trust and current
  candidate lineage remain open.
  [Archived attestation evidence](../release/formal-handoffs/GL-W49-E2E01/local-archived-attestations.json)
- `GL-W49-E2E01-CHANGE-03` uses `GL-W49-E2E01-CHANGE-02`. Require
  the recorded first feedback event to occur in the exact projected rows
  and prove all declared exposures precede all feedback events. Run the
  protected replay on the authenticated archive and on a control that
  exchanges the last confirmation exposure and the first fit feedback
  without changing the chronological order within each run. The first
  accepted replay reproduced the original projection and the interleaved
  input was refused by the feedback boundary check.
  [Protected feedback evidence](../release/formal-handoffs/GL-W49-E2E01/local-protected-feedback-boundary.json)
- `GL-W49-E2E01-CHANGE-04` uses `GL-W49-E2E01-CHANGE-03`. Accept the
  witnessed projection with its original audit indices and exactly one
  additional event. Prove the witness is after every registration and before
  every exposure, and keep the existing feedback boundary. Run the kernel
  against a synthetic witness inserted at the retained ledger's registration
  boundary, a colliding position, and a late witness with a complete event
  roster. The witnessed input retained all 768 slots and both controls were
  refused. The next continuation binds the witness words to the original
  confirmation outcomes.
  [Witnessed chronology](../release/formal-handoffs/GL-W49-E2E01/local-witnessed-chronology.json)
- `GL-W49-E2E01-CHANGE-05` uses `GL-W49-E2E01-CHANGE-04`. Decode the
  witnessed projection, original request, word transcript and outcomes.
  Match the pinned request to the generation, confirmation roster and
  unopened registration head. Prove that the ordered rows match the words
  by run, specimen, status and reward digest, including exactly one failed
  row for each unavailable word. Replay the fixture with a changed word,
  reordered word and outcome pairs, dropped failure, stale head and changed
  reward. Local proof verification passed. The selected candidate still
  requires authenticated witness and original outcome measurements.
  [Confirmation word correspondence](../release/formal-handoffs/GL-W49-E2E01/local-confirmation-words.json)
- `GL-W49-E2E01-CHANGE-06` uses `GL-W49-E2E01-CHANGE-04` and
  `GL-W49-E2E01-CHANGE-05`. Supply independently selected original ledger,
  report and procedure digests and the approved word source. Reconstruct
  the signed unopened request from the SQLite audit prefix. After verifying
  the witness and its original position, measure the outcome file and match
  every signed reward to its original outcome before invoking Lean. Replay
  a signed fixture and require refusal of a forged signature, stale prefix,
  changed outcome and signed transcript with a mismatching word. The local
  controls passed. The current candidate and upstream handoffs remain open.
  [Witnessed original intake](../release/formal-handoffs/GL-W49-E2E01/local-witnessed-original-intake.json)
- `GL-W44-A04` has a joint coverage theorem on one declared law for
  numerical, sampling, execution, calibration and selection failures.
  The proof requires each marginal bound and charges calibration across
  the selectable family and all stopping times. Lean checks the retained
  adaptive packet and request and proves continuous-law controls where a
  single-branch or fixed-time bound is too small after adaptation.
  Candidate-specific law, procedure and marginal witness binding remain open.
  [Joint-risk proof and replay](../release/formal-handoffs/GL-W44-A04/local-joint-risk.json)
  · [Replay procedure](proof-environment.md#joint-risk-under-adaptation)
- `GL-W48-E2E01` reconstructs the selected common graph from original bytes
  and checks all eight branch roots and their required direct edges. It
  compares each handoff with the selected candidate, request, environment
  and trust scope. The composition theorem requires confirmed object hashes
  and proofs of the exact branch and root propositions. The archived graph
  supplies four marginal bounded-IID nodes only. Replaying the full
  candidate still requires the same-candidate branch proofs and root rule.
  [Graph binding and archive replay](../release/formal-handoffs/GL-W48-E2E01/local-controlled-study-graph.json)
  · [Replay procedure](proof-environment.md#controlled-study-proof-graph)
- `GL-W48-E2E01-CHANGE-02` uses `GL-W48-E2E01-CHANGE-01`. Check the complete
  selected graph and root request against independently supplied digests.
  Verify every object preimage in the packet and compare each branch's
  original request, source, compiled proof and receipt bytes with the
  selected branch identities. Index the composition rule by those branch
  originals and the root request. Replay the matching packet and controls
  for a stale graph, an altered unselected object and different request,
  source, object or receipt files. The completed handoff still requires
  fresh candidate branch proofs and the selected scientific root rule.
  [Original graph and proof files](../release/formal-handoffs/GL-W48-E2E01/local-original-proof-files.json)
- `GL-W48-E2E01-CHANGE-03` uses `GL-W48-E2E01-CHANGE-02` and
  `GL-E2E-STATISTICAL-COVERAGE-CHANGE-06`. Start with the checked shared
  study and its exact ordered inverse history roster. Derive the first
  history's normalized weight from the registered prior, original paired
  fit readouts and fitted fossil count product. Apply the published joint
  bound to the terminal coordinates of those same trajectories, under their
  forward terminal enclosures. Retain the exact published report and its
  minimum coverage. Check a weight that differs from the prior, an excluded
  confirmation count and a swapped history order. Next prove that the
  original registered trajectory laws and horizon discharge the terminal
  enclosure premise, then attach the rule to the selected root request.
  [Paired fitted coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-paired-fitted-coverage.json)
- `GL-W48-E2E01-CHANGE-04` uses `GL-W48-E2E01-CHANGE-03` and the original
  trajectory replay from `GL-E2E-COUPLED-DYNAMICS`. Decode each fitted
  trajectory, recheck the registered FEM forcing over its stages and
  recover the final center and combined numerical and forcing radius.
  Require its exact terminal time and one forward row with the same
  history name. Compare both coordinate enclosures to that row, preserving
  separate disjoint and unresolved containment outcomes. Use both checked
  endpoints to prove coverage for the original fitted pair. Replay the
  matching fixture, changed time, narrowed interval, disjoint interval and
  missing or duplicate row controls. Replay the retained gradual history
  against its original forward bands. The candidate root requires matching
  physical publications or a new certified enclosure of its fitted traces.
  [Terminal coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-original-terminal-coverage.json)
- `GL-W48-E2E01-CHANGE-05` uses `GL-W48-E2E01-CHANGE-04`. When the
  producer's endpoint box overlaps but extends beyond the forward row,
  build the Taylor trajectory from the original affine coefficients and
  initial state at the registered time. Bound its first omitted residual
  term and propagate the initial and original FEM forcing errors over the
  verified stage horizon. Recheck both coordinates with the refined box.
  Run containment, disjointness and uncertainty retention controls, then
  replay the retained gradual history against the same forward publication.
  Its certified terminal bands are disjoint in both coordinates. The
  candidate needs coherent physical laws and publications before root binding.
  [Affine terminal refinement](../release/formal-handoffs/GL-W48-E2E01/local-affine-terminal-refinement.json)
  · [Prospective coupled projection](../release/formal-handoffs/GL-E2E-FORWARD-UQ/local-coupled-forward-projection.json)
- `GL-W48-E2E01-CHANGE-06` uses `GL-W48-E2E01-CHANGE-05`,
  `GL-E2E-FORWARD-UQ-CHANGE-04` and `GL-E2E-STATISTICAL-COVERAGE-CHANGE-08`.
  Require byte-identical execution protocols and matching inverse selection
  and forcing pins before replay. Construct the forward rows from the inverse
  replay's checked FEM and base trajectory. Match each ordered fitted
  trajectory to its prospective model, initial state, horizon and forcing
  bounds. Derive the simultaneous coverage theorem on those same fitted
  trajectories, using the weight computed from the registered prior and
  original fitted readouts and counts. Audit the theorem and verify the
  retained primary endpoint plus controls for a history transplant,
  a changed horizon, reserialized execution and a foreign posterior.
  The full candidate and its authorized graph root still require released
  original forward, inverse and witnessed statistical evidence.
  [Coupled fitted coverage evidence](../release/formal-handoffs/GL-W48-E2E01/local-coupled-fitted-coverage.json)
- `GL-W48-E2E01-CHANGE-07` uses `GL-W48-E2E01-CHANGE-02`,
  `GL-W48-E2E01-CHANGE-06` and `GL-E2E-FORWARD-UQ-CHANGE-05`.
  In the selected root replay, use the verifier's interpretation of the
  independently pinned original request. Compare its graph digest,
  selected index and root, candidate scope and eight branch proof
  selections with the checked graph. Measure every scientific input in
  its original role and order, including the history and cell sequence
  and witnessed confirmation documents. Run the published coupled study
  on those originals and require the published bound to meet the
  requested minimum. Audit the theorem on the same graph, branch files,
  and published values. Check altered graph, root, proof object,
  execution scope, minimum, transcript, cell order and request bytes.
  `GL-W48-E2E01-HANDOFF` still requires the authorized `E2E-COMPOSE`
  request interpreter, released candidate originals and actual branch
  proofs for that candidate.
  [Coupled root evidence](../release/formal-handoffs/GL-W48-E2E01/local-coupled-root.json)
- `GL-W41-A01` replays original solver packets and separate requests for the
  retained dominance and approximate-inverse profiles. The checker binds
  the CSR operator, RHS, candidate and affine quantity of interest. It
  computes the transformed residual bound and proves the reported
  algebraic radius. The controls reject a singular operator even when its
  residual is zero, as well as substituted inputs and a changed IEEE bound.
  Physical error channels and large sparse capacity remain open.
  [Solver replay record](../release/formal-handoffs/GL-W41-A01/local-solver-replay.json)
  · [Replay procedure](proof-environment.md#original-solver-certificates)
