# GeoLean implementation plan for SciCert

## Completion target

An installed SciCert release can replay every required formal obligation
against the original scientific input on an independently configured host.
Each replay binds the exact proposition and remaining premises to the
request, proof source/object, compiler, library, environment, named axiom
audit, and actual outcome. SciCert combines this proof evidence with its
simulation, statistical, empirical, and review evidence and owns profile
admission, qualification, release, and training decisions.

The plan uses SciCert's requirements at
`70bedd863f9854d7c922280b2efc7a35a4ca5fca`. It preserves all 55 work items,
186 named checks with 274 written test scenarios, the 46 preparatory tasks
and six language tasks, and their existing owners. The [pinned references](../provenance/scicert-plan/README.md)
include SciCert's full implementation and completion plans, the ten
package instructions, and the canonical contracts and acceptance ledger.

## Execute the plan

1. Use the [execution procedure](work-plan/execution.md) to select a task,
   start the first parallel handoffs, and prepare evidence for its consumer.
2. Read the task's [package implementation](work-plan/packages.md) and
   [acceptance entry](work-plan/acceptance-index.md). Tasks are listed by
   dependency order. Select an ID and open the instructions for that ID.

   ```sh
   python3 tools/work_plan.py list BUILD-LINUX
   python3 tools/work_plan.py list W39-LANG03
   python3 tools/work_plan.py show W39-LANG03-T02-FIXTURE
   python3 tools/work_plan.py list PILOT-FLOODING-R03
   python3 tools/work_plan.py show E2E-INVERSE-UQ-RUN
   python3 tools/work_plan.py show RELEASE-G07
   python3 tools/work_plan.py check
   ```

3. Use the [pilot tasks](work-plan/pilots.md) for all 36 regime cells and
   seven cross-pilot links. Use the [integration tracks](work-plan/tracks.md)
   for the eight controlled study proof branches, real-use demonstrations,
   research and scientific cases, language and Earth portfolio, and release gates.
4. Record completion and blockers in the existing owner handoff with the
   exact command, candidate and observed result. Preparation can begin as
   soon as inputs are available. A `HANDOFF` or `CLOSE` that claims
   acceptance requires the listed prerequisite evidence for that candidate.
   See [dependency order](work-plan/execution.md#dependency-order) for
   installed replay inputs, external evidence and release gates.

### Task size and continuation

The task register targets 15–25 minutes of active work per task. Each entry
defines a single scope decision, fixture, code/proof change, test, audit
or artifact handoff. The package and track headings are delivery groups
that contain multiple tasks. Host provisioning, scientific decisions,
long builds and external producer runs can take longer in elapsed time.

- Take one subgoal, one fixture mutation, one import failure, or one
  command invocation at a time. For a long run, record the command and
  job or log path and review its result in a separate task.
- At the end of the interval, record the partial result, exact next file
  or command, expected observation, and upstream blocker if any. Add a
  numbered continuation under the same ID. For example,
  `W39-LANG03-CHANGE-02` depends on `W39-LANG03-CHANGE-01`. Use
  `python3 tools/work_plan.py show W39-LANG03-CHANGE-02` to view its template.
  Attach all required continuations in the existing handoff as they are
  identified. A `READY` review requires the resolved chain and its evidence.
- If a scientific input or adoption decision is missing, name the
  responsible owner and continue work that uses an available reference.
  Required proof or empirical gaps stay open at acceptance.

## Starting evidence

- GeoLean extraction `24e36b4` compiled 40 core/example modules using the
  pinned local Lean objects. It passed 37 Python tests, 19 Lean proof
  fixtures, and 74 named axiom audits. Fresh Lake installation and
  independent-host and installed-SciCert adoption still need evidence.
- [The research import list](../lean/GeoLean/Research.lean) preserves
  additional developments with inherited elaboration errors. Triage each
  required module against its consumer and preserve original theorem
  statements and proof provenance.
- The pinned SciCert handoffs provide the three bounded-iteration cases
  and scoped controlled-study replay evidence. An installed GeoLean-backed
  SciCert candidate must reproduce its own formal evidence. Preserve
  existing SciCert public APIs, on-wire formats, and historical
  `SciCert.*` compatibility while integrating the standalone `GeoLean.*`
  source. Use the compatibility procedure and old receipts as controls.

## Immediate start points

| Task | Owner | First output |
| --- | --- | --- |
| `BUILD-LINUX-LOCK` and `BUILD-MACOS-LOCK` | PP09 | Record each clean source, Lean/Lake and dependency identity. |
| `W39-LANG03-SCOPE` | PP02 | Name the current bounded-iteration translation obligation and its exact inputs, then prepare an independent fixture. |
| `W48-A01-SCOPE` | PP02/PP10 | Select the first isolated installed workflow and the proof identity it must preserve. |
| `E2E-SOLVER-FEM-MAP` and the other `E2E-*-MAP` tasks | PP02 and the branch owners | Identify an actual source request and theorem per branch. |
| `PILOT-<CASE>-R01-MAP` or another available cell | Existing case DATA owner | Record the adopted scope, required formal proof and first independent input. |
| `W55-PIL02-SCOPE` | PP10 | Identify the exact acceptance fixture and host-selected typed proof evidence it should consume. |

Full closeout requires all applicable proof results and independent
reproductions on one release candidate and successful consumption by the
installed SciCert checks. [Integration and release gates](work-plan/tracks.md)
trace how each proof is used.

The register check verifies pinned source identity, known contract
dependencies and graph order. Actual proof, runtime and scientific
acceptance must come from executed, candidate-bound evidence.
