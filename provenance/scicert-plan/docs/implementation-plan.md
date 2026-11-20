# Implement the SciCert work plan

## Execution handoff for 19 November 2026

**Goal.** A scientist installs SciCert and uses it to check a new scientific claim.
The scientist can write a study or submit existing work through a supported input route.
The result identifies the claim, the proposition GeoLean checked and the limits on the stated use.
It gives the assumptions, error bounds and observations.
Another user can run the check again from the original inputs on an independent host.
One release candidate must provide this capability across the required portfolio.
GeoLean is the part of SciCert that checks formal proofs.
Production use needs a separate decision. [Completion contract](../contracts/project-completion.json)

Start with [Prepare the checkout](#prepare-the-checkout). For pilot work, use the [pilot priorities](#pilot-priorities-for-20-november-2026) to select an assignment.
Use [Select a work item](#select-a-work-item) to find its inputs, owner and tests.
The [completion requirements](completion-plan.md) give the detailed scientific specifications.
Use the [dated review](reviews/2026-11-19-work-plan-review.md) to find the evidence for the starting conditions below.

### What can be reused

| Subject | Result at the reviewed checkout | Work that remains |
| --- | --- | --- |
| Work ledger | Of 55 items, 21 have local implementations, 33 have partial implementations and W36 is open. | All 55 still need qualification. The ledger names nine checks on W02–W04 and W07–W12, and 177 on W38–W55. [Work ledger](../release/work-items.json) |
| Language | The installed checker replayed concrete record modules and the three bounded-loop cases. | Select the next unsupported construct used by a pilot source program. [Record handoff](../release/parallel-runs/PP02/2026-11-17-public-record-modules/handoff.json) · [Loop proof and installed replay](../release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json) |
| Controlled study | The historical diffusion samples disagreed with the model in 576 of 768 comparisons. The new joint procedure passed 20 of 20 confirmation campaigns. Lean proved simultaneous coverage of at least 19/20 under the registered model and sampling assumptions. | Bind the scientific dependencies to one installed candidate. Repeat the study on an independent host. [Historical comparison](../examples/e2e_geoscience/coupled_assessment/README.md) · [Joint procedure and replay](../examples/e2e_geoscience/joint_confirmation/README.md) |
| Field studies | An installed wheel ran 14 historical cases across nine pilot branches. OneStrata checked 90 archived positions. | The live OneStrata request returned HTTP 404. The published dates supplied zero independent ties to those positions. Fresh field evidence remains open. [Pilot results](../examples/pilots/README.md) |
| Release decision | The checkout command reports zero qualified items with no supplied evidence. The host registry includes W02–W04, W07–W12 and W38–W55. | Most named checks and the other earlier work items still need executable acceptance coverage. [Validator registry](../scicert/evidence/semantic_validators.py) |

The 20 November integration adds a W40 validator for A02 and A04. The installed
engineering replay covers two more checks. Independent profile review and the
other W40 checks remain open. [W40 handoff](../release/parallel-runs/PP08/2026-11-20-w40-host-lifecycle/handoff.json)

The coordinated integration records the latest same-host replay, the scoped W45
port, and the remaining qualification failures. [Integration handoff](../release/parallel-runs/PP10/pilot-integration/2026-11-20-coordinated-plan/handoff.json)

### Prepare the checkout

Use a shell on Linux or macOS. Use Git, Make and Python 3.12 or later for this procedure.
The example queries use `jq`. A JSON editor can read the same fields.
A candidate is the exact source, build, dependencies and data under review.
A digest identifies the bytes of one input or output.
A native proof uses the host's approved Lean proof kernel.

1. Open a shell in the SciCert checkout.
2. Record the checkout state.

```sh
cd "$(git rev-parse --show-toplevel)"
git rev-parse HEAD
git status --short --branch
```

3. Check the active assignments before you change a shared file. [Assignment rules](parallel-work-plan.md#edit-and-merge-discipline)
4. If you need a new worktree, start it from the reviewed common checkpoint.
   A new worktree at HEAD omits uncommitted changes.
   The review used `1981eea2`. Local `main` at `9c6f8dc8` contains additional scientific work.
   PP10 selects an integration commit that contains those changes.
   If the source commit is unavailable, record the missing source under E04. [Candidate review](reviews/2026-11-19-work-plan-review.md)
5. If the checkout has no project environment, install the project.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -c constraints.lock -e '.[test,crypto]'
```

6. Activate the environment in this shell.

```sh
. .venv/bin/activate
```

7. Check the plan.

```sh
make plan
```

The reviewed plan passed 511 tests. This command writes four plan review files.
A planning failure identifies a broken requirement, reference or assignment.
If this check fails, correct the reported inconsistency before you rely on that assignment.
The project needs separate scientific tests and release evidence.

8. For a native proof, get the four host settings from the runtime owner.
   The host selects the Lean executable, environment root, inventory manifest and approved digest.
   A skipped native test leaves the proof open. [Host settings and commands](development.md#lean-and-host-configuration)

### Select a work item

The completion contract sets the scope. The work ledger gives the acceptance requirements. If an assignment omits a requirement, keep that requirement open.
PP10 corrects the assignment against the contract and ledger.
The package manifest assigns tasks and files. A W number identifies a work item. A PP number identifies its work package.
A handoff gives the next developer the inputs and instructions to reproduce a result. One developer can do the work of several roles.
Use the independent reference and release authority specified for each check.

1. If you already have a task, use its current assignment.
2. If you have no assignment, select ready pilot work from the priority order below. Use the [delivery procedures](#next-deliverables-and-their-exit-tests) for its exit test.
3. Read the work item. The example selects W55.

```sh
work_id=W55
jq -e --arg id "$work_id" '.[] | select(.id == $id) |
  {id, title, parallel_package, status, qualification_status, depends_on,
   inputs, evidence, remaining, acceptance, planned_outputs, verification_command,
   command_scope, completion_follow_on}' release/work-items.json
```

4. Read the individual check. The example selects W55-A02.

```sh
check_id=W55-A02
jq -e --arg id "$check_id" '.[].acceptance_checks[]? | select(.id == $id)' release/work-items.json
```

5. For any item without named checks, use the row's `acceptance`, `planned_outputs` and `completion_follow_on`.
   Each still needs executable evidence.
6. Read the package and task records. The examples select the W55 integration assignment.

```sh
package=PP10
task=PP10-INTEGRATION
jq -e --arg id "$package" '.packages[] | select(.id == $id) |
  {document, initial_check_command, input_interfaces, publishes_interface, handoff_directory}' release/parallel-work-packages.json
jq -e --arg id "$task" '(.pilot_task_dispatch.tasks + .language_task_dispatch.tasks)[] |
  select(.id == $id) | {id, task, implementation_start_requires, consumes_when_available,
  write_paths, first_handoff, output_namespace}' release/parallel-work-packages.json
```

An empty result with a nonzero exit means the ID did not match. Check its spelling in the ledger or manifest.

7. To find other task IDs, list the tasks for the package.

```sh
jq -r --arg id "$package" '(.pilot_task_dispatch.tasks + .language_task_dispatch.tasks)[] |
  select(.owner_package == $id) | .id' release/parallel-work-packages.json
```

8. Use `write_paths` to identify the owner before editing.
   PP10 assigns an unreserved file. Another owner can supply a patch and a test input.
9. Run the applicable `initial_check_command` in the project environment.
10. Use the row's `verification_command` to run its existing checks.
    `command_scope` states what the command checks. Some commands write reports. Use a separate worktree for those commands.
11. Read the check's prerequisites before you claim acceptance.
    `implementation_start_requires` controls the start of work. `depends_on` in the ledger controls acceptance.
12. If a planned test file is missing, create the test from its specified scenario and expected result.
    For a check without scenarios, derive the expected result from its acceptance requirement and an independent reference.
13. Record the result before you change the implementation.
    A missing file, a skipped test and a failed check have different causes. Record the applicable cause.

### Pilot priorities for 20 November 2026

**First priority.** Obtain an independently prepared field input, an independent reference and a working producer for one adopted claim. The contract lists all nine support charters as awaiting adoption. The combined release test already replays 36 cells and reports zero independent real-input positives. [Pilot contract](../contracts/pilot-support.json) · [Release replay](../release/parallel-runs/PP10/pilot-integration/w55-combined-ff3452897bec/handoff.json)

| When | Owner and work to select | Evidence to hand off |
| --- | --- | --- |
| Start now in all nine branches | Each DATA owner obtains the raw input, rights, independent observations and domain decision. PP10 coordinates W52-PIL01. PP01 defines shared quantities and units under W38-PIL01. | Freeze the claim, regimes, independent partitions, useful error, risk and sample-size criteria before confirmation. Record missing assets and their owners. |
| Start shared work at the same time | Each PRODUCER owner runs the actual model on a changed input under W51-PIL01. PP08 checks the support charter (W40-PIL02), data custody and invalidation (W49-PIL01/02). PP02 connects the case's proofs to its source (W48-PIL01/02). PP09 measures runtime at the required scale (W50-PIL01). | Hand off raw output, a witness, an independent comparison and measured resource use. Connect each ready result to the existing W55-PIL02 release check. |
| Deliver the first ready field case | Each DELIVERY owner prepares the installed workflow. PP10 selects the first case with an adopted claim, usable data, a working producer and an independent reference. Follow [procedure 4](#4-qualify-a-new-field-input). | A fresh user obtains a useful positive on an independent input. The checker rejects a scientifically wrong result and invalidates the old evidence after a dependency change. Record the independent replay. |
| Extend to the full portfolio | Run W52-PIL03–06 for the four additional branches. Use W52-PIL02 for all nine branches, 36 regime cells and seven links. Include a source program for each branch and the required links under W52-LANG01. | W53-PIL02 checks fresh-user delivery. W54-PIL01 requires independent review. PP10 runs W55-PIL02 on the same candidate, then evaluates W55-PIL01 with the other required project evidence. |

OneStrata has 90 archived positions. Its recorded service request returned HTTP 404, and the five published dates supplied zero independent ties to those positions. Keep its data and producer tasks open. If another branch meets the field criteria first, deliver that branch. Integrate each link when both ends have usable evidence. Give shared work priority when it removes a blocker for the first case or serves several branches. Continue the controlled study's candidate binding in parallel. [Pilot results](../examples/pilots/README.md) · [Task assignments](../release/parallel-work-packages.json)

#### How much of the plan supports the pilots?

The ledger has **55 work items** and **186 named acceptance checks**, including 177 on W38–W55. The table counts each distinct ID once in each row. The rows overlap. They measure scope. The ledger gives no effort estimates from which to calculate a percentage of developer time. [Work ledger](../release/work-items.json) · [Pilot requirements](../contracts/pilot-support.json)

| Question | IDs counted | Share |
| --- | --- | ---: |
| Which work items own an explicit pilot requirement? | 17 of 55 work items. W38 and W40–W55 carry the 27 pilot checks. All ten work packages contribute. | **30.9%** |
| Which named checks does the pilot contract specify directly? | 27 of 186 checks in the contract's `required_checks` list. | **14.5%** |
| Which named checks support installed pilot certification and its required language? | 42 of 186. W55-PIL02 and its prerequisites account for 26 pilot checks. The required W55-LANG01 gate adds 16 language checks. | **22.6%** |
| Which named checks does the final pilot gate reach through explicit dependencies? | 81 of 186, including W55-PIL01 itself. The set contains 27 pilot, 16 language, 20 scientific and 18 RSI checks. | **43.5%** |
| Which work items does the contract require for formal pilot-support and project acceptance? | 55 of 55. W55 depends on W01–W54. The W55-PIL01 requirement also preserves the original project, end-to-end and usage gates. | **100%** |

Use the 42-check set to plan delivery of the installed capability across the portfolio. Deliver an individual case as soon as its own evidence passes. The 81-check count follows only the named `depends_on` links. For a formal acceptance decision, apply the full written requirement and the project contract. [Completion contract](../contracts/project-completion.json)

Run this command from the repository root to reproduce the counts and list the installed capability checks.

```sh
python - <<'PY'
import json
from pathlib import Path

def read(path):
    return json.loads(Path(path).read_bytes())

def dependencies(roots, records):
    found = set()
    pending = list(roots)
    while pending:
        key = pending.pop()
        if key not in found:
            found.add(key)
            pending.extend(records[key].get("depends_on", []))
    return found

items = {w["id"]: w for w in read("release/work-items.json")}
checks = {c["id"]: c for w in items.values() for c in w.get("acceptance_checks", [])}
pilot = read("contracts/pilot-support.json")
direct = set(pilot["required_checks"])
owners = {w["id"] for w in items.values() if any(c["id"] in direct for c in w.get("acceptance_checks", []))}
capability = pilot["capability_acceptance"]
installed = [*capability["required_checks"], capability["required_language_check"]]
final = read("contracts/project-completion.json")["pilot_support"]["completion_check"]
for label, selected, total in (
    ("Direct work items", owners, items),
    ("Direct checks", direct, checks),
    ("Installed capability and language", dependencies(installed, checks), checks),
    ("Final pilot check dependencies", dependencies([final], checks), checks),
    ("Final work item dependencies", dependencies([final.split("-")[0]], items), items),
):
    print(f"{label}: {len(selected)}/{len(total)} ({100*len(selected)/len(total):.1f}%)")
print("Installed pilot check IDs:", " ".join(sorted(dependencies(installed, checks))))
PY
```

### Next deliverables and their exit tests

The first two procedures reproduce the release check and the three bounded loop proofs. Procedure 3 gives the controlled study and its next candidate-binding task.
For the first field delivery, start procedure 4 as soon as the case inputs are available.
If a required input is missing, record it under [Missing inputs](#record-a-missing-input).
Continue with the next available task.

#### 1. Replay the release ledger and pilot evidence together

**Owners.** PP10 owns the manifest and the checkout release command. PP09 checks the resource limits.

The checkout command now runs W55-A02 and W55-PIL02 on the same candidate.
The engineering fixture establishes W55-A02 and replays 36 pilot cells across nine cases.
Real field evidence and qualification remain open. [Verified replay packet and commands](../release/parallel-runs/PP10/pilot-integration/w55-combined-ff3452897bec/handoff.json)

1. From the repository root, prepare a new directory for the engineering fixture.

```sh
case_dir=$(mktemp -d)
PYTHONPATH=tests python - "$case_dir" <<'PY'
from pathlib import Path
import sys
from test_project_acceptance_cli import combined_w55_case
combined_w55_case(Path(sys.argv[1]))
PY
```

2. Run the release command with the fixture's host time and trust settings.

```sh
python tools/check_project_acceptance.py \
  --root "$case_dir" --contract contracts/project-completion.json --ledger release/work-items.json \
  --input "$case_dir/input.json" --candidate "$case_dir/candidate.json" \
  --trust-snapshot "$case_dir/trust.json" --evaluation-time 100 --max-age 20 \
  --output "$case_dir/acceptance.json" --assurance-output "$case_dir/assurance.json"
```

3. Check the two predicate results in the acceptance report.

```sh
jq '.acceptance.w55_predicate_replay.predicates' "$case_dir/acceptance.json"
jq '.final_decision, .run.w55_predicate_replay_digest' "$case_dir/assurance.json"
```

**Expected result.** The command exits 1. Both reports say `INCOMPLETE` and identify the same replay.
W55-A02 reports `ESTABLISHED`. W55-PIL02 reports `NOT_ESTABLISHED` with 36 scoped replays and zero independent real-input positives.

For a new evidence set, list `release/w55-predicate-manifest.json` and its digest in the W55 artifact inventory.
Use format `scicert-w55-predicate-manifest/1`. Copy the host-selected candidate into `candidate`.
The `predicates` object has one entry for each check. Each entry has four fields.

| Field | Contents |
| --- | --- |
| `validator` | The versioned host profile for A02 or the versioned pilot predicate for PIL02. |
| `validator_source_sha256` | The digest of the source module for the selected replay function. |
| `depends_on` | The check's dependency list from the current ledger, in its original order. |
| `files` | A map from original replay names to verified artifact paths relative to the evidence root. Include the saved replay result. |

The signed release decision binds the W55 artifact inventory, including the exact manifest bytes.
The combined inventory permits 256 files and 36 MiB. Each predicate also checks its own limits.
A missing or incorrect file blocks the affected check. An incorrect host candidate blocks both checks.
The host still needs field results and a valid release decision for qualification. [Manifest reader](../scicert/evidence/w55_manifest.py) · [Release command tests](../tests/test_project_acceptance_cli.py)

#### 2. Prove bounded iteration in the installed language

**Owners.** PP01 supplies the type rules. PP02 owns execution, compilation and independent reference tasks.

1. Run the reference execution and compiler tests.

```sh
python -m pytest -q tests/test_language_v1_runtime.py tests/test_language_v1_compiler.py
```

2. Use the three original programs in the [iteration audit](../release/parallel-runs/PP02/2026-11-17-public-record-modules/next-plan-iteration-audit.json).
3. Compare both execution paths against each saved receipt. [Package procedure and native tests](work-packages/02.md#bounded-iteration-handoff)
4. Prove that compiled assignments and loops give the same result, diagnostic and ordered trace as the source.
5. Certify each case through the installed API and command line.
6. Replay each certificate from its original source on the approved host. These three closed programs take no external inputs. The compiler rebuilds the local module lock.

**Exit.** The first loop returns exactly 9/100 metre after three iterations. The second returns 3 after three iterations.
The third reports `RESOURCE_LIMIT` with the completed trace and no value. Changed inputs invalidate the old proof.
The installed checker still accepts the existing record profiles. [Installed loop proofs and replay receipts](../release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json)

#### 3. Reproduce the four scientific targets

**Owners.** PP03–PP07 supply the methods and references. PP02, PP09 and PP10 integrate the proof, runtime and installed study.
E2E identifies the end-to-end study checks.

1. Run the checkout preview in a new directory.

```sh
preview_dir=$(mktemp -d)
python examples/e2e_geoscience/run.py --protocol examples/e2e_geoscience/protocol.json --output "$preview_dir"
```

The reviewed preview exited 1. Four stages completed, ten failed and two had missing inputs.
The first failed stage reported `INPUT_SOURCE_IDENTITY`. An earlier installed candidate completed all 16 stages.
Each result applies to its recorded inputs. [Installed replay command and stage requirements](completion-plan.md#required-execution-and-acceptance)

2. Run the [coupled assessment and its independent checks](../examples/e2e_geoscience/coupled_assessment/README.md).
   For each of fit, calibration and confirmation, expect 192 disagreements and 64 matches against the zero diffusion mean.
3. Reproduce the diffusion output and both reservoir outputs from the registered draws. Keep the gradual and pulsed history results separate.
4. Reproduce the gradual-history probability from the fit and calibration observations. Use the confirmation observations for prediction.
   Compare the results with the [four-target reproduction record](../release/e2e-geoscience/2026-11-19-four-target-reproduction/reproduction.json).
5. Replay the [joint confirmation procedure](../examples/e2e_geoscience/joint_confirmation/README.md).
   One trial uses the same history for all four targets. The history probability uses the fit and calibration archives.
   The registration fixed 256 trials per campaign before collection. All 20 campaigns passed the four reference checks.
   Lean proved simultaneous coverage of at least 19/20 under the registered sampling law and scientific enclosures.
   Use the retained random bytes for replay. [Registration](../release/e2e-geoscience/2026-11-19-joint-confirmation/registration.json) · [Kernel receipt](../release/e2e-geoscience/2026-11-19-joint-confirmation/proof.json) · [Confirmation result](../release/e2e-geoscience/2026-11-19-joint-confirmation/report.json)
6. Bind the numerical, physical, observational and statistical evidence to one release candidate.
   Record the candidate and wheel digests. Use its installed checker to reconstruct the archive likelihoods, the two history branches and the four reference enclosures.
   Connect those enclosures to the premises of the registered coverage theorem. Replay the retained tape and compare the complete report.
   Change one dependency and check that the old evidence fails the binding check.
   The installed 89b58f76 replay reproduced all 20 campaigns and rejected changed chronology.
   Its eight-branch matrix lists the native and host-only evidence for the broader study.
   [Candidate binding](../release/parallel-runs/PP10/pilot-integration/2026-11-20-noaa-usgs-89b58f76/joint-candidate.json) · [Native branch matrix](../release/parallel-runs/PP10/pilot-integration/2026-11-20-installed-e2e-and-runtime/native-branch-matrix.json)
7. Run the installed study again on an independent host.

**Exit.** All 16 E2E checks have the required evidence, including the controlled positive and the real negative.
The report records every attempt and the separate scientific conclusions. [Study contract](../contracts/e2e-demonstration.json)

#### 4. Qualify a new field input

**Owners.** Each pilot has a DATA task, a PRODUCER task and a DELIVERY task. PP07 and PP08 support field evidence and custody.
A regime is a set of operating conditions for a scientific claim.
A witness supplies information that the verifier checks against the claim.

1. Select a case with available data and an independent reference. Use this query for OneStrata.

```sh
case_id=ONESTRATA
jq -e --arg id "$case_id" '.cases[] | select(.id == $id) |
  {id, required_data, required_regimes, evaluation_contract, capability_delivery}' contracts/pilot-support.json
```

2. **DATA.** Record the source, license, units, independent sampling unit and partitions at the specified charter and protocol paths.
3. Get the domain owner's decision on thresholds, uncertainty and intended use before opening confirmation data.
4. **PRODUCER.** Run the identified model on a changed input. Keep the request, raw output, version and witness.
5. **DELIVERY.** Run the installed client on an independently prepared input.
6. Test a valid-format input with a scientifically wrong result.
7. Change one dependency. Run the check again.

**Exit.** The independent reference supports the useful positive. The client reports the expected negative and invalidates stale evidence.
PP10 records the first adopted case immediately. Portfolio acceptance covers nine branches, 36 regimes and seven links.
The result for each link shows the downstream effect of a changed upstream input. [Case paths and links](../contracts/pilot-support.json)

### Record a missing input

| Missing input | Source of the decision or asset | Work that can continue |
| --- | --- | --- |
| E01. Technical evidence or review | Technical evidence curator with PP10 | Prepare independent calculations and candidate replay for the affected review role. |
| E02. Domain decision, field data or rights | Earth or domain owner with PP07 and PP10 | Check the reference method or continue another adopted case. |
| E03. Actual producer or execution interface | Mixle or Imbra maintainer with PP08 and PP10 | Test the interface against the recorded inputs at their recorded scope. |
| E04. Approved runtime or source access | Release or runtime maintainer with PP09 and PP10 | Run host-independent tests and prepare the replay inputs. |

1. Record the work item, check, missing asset, owner, attempted retrieval and observed result in the task handoff.
2. Record the input or result that lets work continue.
3. Keep the affected check open until that condition holds.
4. If evidence disproves a claim, keep the negative result.
   For example, the OneStrata historical service request returned HTTP 404. The PRODUCER task needs a successful changed-input run.
   DATA can still check independently dated sections.
5. If scope must change, refer the decision to the project owner. [External inputs and scope policy](../contracts/project-completion.json)

### From these deliveries to final acceptance

Use the work ledger for dependency order. The integration stages G00–G04 belong to the package manifest.
The completion gates G01–G07 belong to the completion contract. Cite the source with each gate ID.
SCI identifies the scientific demonstration checks. RSI identifies the recursive self-improvement training work.

| Assignment | Required action | Evidence for acceptance |
| --- | --- | --- |
| PP01–PP08. Scientific methods and language | Complete the capabilities C01–C10 and profiles P01–P07. Select the next uncovered language construct needed by a required study. | For each check, keep the original inputs, implementation, positive, negative, independent reference and applicable native proof. [Profile exit tests](reviews/2026-11-19-work-plan-review.md#scientific-claims-to-check-at-each-handoff) · [Language requirements](completion-plan.md#required-full-scientific-programming-language) |
| PP08–PP10. Runtime and producers | Complete C11–C14 with the scientific owners. Recover measured dependencies for the PP04 and PP09 proof environments. | A clean checkout at a different path passes the specification and inventory checks. Clean Linux and macOS hosts install and replay the supported distributions. [Checkout repair](reviews/2026-11-19-work-plan-review.md#5-recover-a-reproducible-release-checkout) |
| PP10. Science portfolio | Supply the 100 Earth programs, 161 components and 63 subtests. Complete GC031/GC042, the five SCI demonstrations and the nine pilot branches. | Check the required links, astronomy, biology, chemistry, pure mathematics and all contracted intake routes. Keep each independent result and control. [Portfolio requirements](completion-plan.md#required-full-scientific-programming-language) · [December handoffs](completion-plan.md#earth-challenge-december-delivery) |
| PP08 and PP10. Training decisions | Test RSI-TRAIN, RSI-PROMOTE and RSI-RELEASE separately. | Each decision consumes its own evidence, including custody, all attempts and compute-matched held-out comparisons. [Training requirements](completion-plan.md#use-gates-and-pilot-protocol) |
| PP09 and PP10. Distribution and review | Build the wheel and source distribution from the selected commit. Run the build and installed replay again on the supported hosts. | Record dependency identities, test counts, native proofs, resource use, signing, withdrawal and revalidation. Close W36 and W54 through either permitted review route. [Review roles and methods](completion-plan.md#research-and-outside-inputs-cannot-disappear-from-the-plan) |

Integrate each ready handoff before starting another large task.
When the initial assignments are taken, complete or blocked, use the [dispatch order](parallel-work-plan.md#maximum-concurrency-task-dispatch).
Give priority to the first complete field case and to tasks that unblock the most consumers.
For tasks of equal priority with available inputs, use the lowest work item number first.
Use the same selection and handoff procedures for each remaining item.
Track each unresolved research question under B01–B12 and each discovered obligation under N01–N12 as applicable.
A failed required result leaves its completion gate open.

#### Select the next scientific test

Use the package's `initial_check_command` to reproduce its existing tests.
The middle column identifies a test case for each method.
Use the ledger for the full acceptance requirements.

| Profile and owner | Test case for the method | Independent check |
| --- | --- | --- |
| P01. PP01 and PP02 | Change the unit or the population in a source claim that has the same numerical result. | Follow the claim from its source position through compilation to the report. Check that the claim identity changes. |
| P02. PP03 | Submit a numerical solution with a known error to the original operator. | Compute the residual independently. Compare the actual error with the reported bound. |
| P03. PP03 | Use the original mesh, boundary data and material coefficients for a field with a known reference solution. | Calculate the bound without giving the verifier the reference solution. Check refinement and an invalid boundary witness. |
| P04. PP04 | Change an upstream model output during a coupled time interval. | Propagate its error through the receiving model. Include a horizon for which the stability witness fails. |
| P05. PP05 | Apply the declared sampling and stopping procedure to the four-target study. | Check simultaneous coverage under shared risks. Test each other required statistical family against its own reference. |
| P06. PP06 | Use a non-finite input law, a continuous posterior and a continuous optimization domain. | Independently bound integration error, the posterior normalizer and the global optimum for their respective cases. |
| P07. PP07 | Give the checker two possible histories that fit the same independent observations. | Check that both remain possible. Change the field regime and test the required transport assumption. |

The [profile review](reviews/2026-11-19-work-plan-review.md#scientific-claims-to-check-at-each-handoff) identifies the current implementations and recorded results.

#### Prepare a work item handoff

1. Save the task outputs in its `output_namespace`.
2. Put the package handoff under its `handoff_directory` for the selected candidate.
3. Include every field in `handoff_required_fields`. [Package manifest](../release/parallel-work-packages.json)
4. Identify the source commit and any uncommitted changes necessary to reproduce the result.
5. Record the interface versions, source and request digests, environment, commands, actual results and test counts.
6. Include proof assumptions, resource limits, open obligations and a runnable input for the receiving package.
7. Ask the receiving package to run the check from that input.
8. After a failed replay, record the first difference before changing the producer or consumer.
9. PP10 records the measured development result in the work ledger and its progress copy.
10. Check that the two copies agree.

```sh
jq -e --slurpfile ledger release/work-items.json '.work_items == $ledger[0]' release/progress.json
```

#### Prepare the qualification ledger

PP10 produces a separate qualification ledger for the candidate. The planning ledger contains the original obligations.

1. Map each acceptance condition to a host validator, required outputs, independent expected result and negative test.
2. For W01–W37, check the original acceptance text and its assigned follow-on evidence.
3. Continue the W40 admission validator from the installed A02 and A04 replay.
4. Extend the current validators through all named checks.
5. For a required directory, check a deterministic manifest of its nonempty contents.
6. Derive the qualification ledger from the reviewed baseline and host-verified evidence for one candidate.
7. Bind the original contract, ledger, requirements and evidence to each derived decision.
   Keep every work item ID, dependency and required output.
   Clear a row's `remaining` list only when the host verifies all its obligations.
   Set `qualification_status` to `QUALIFIED` only for that row.
   Save the derived rows as `qualification-ledger.json` in the candidate handoff.
8. Test that fresh evidence for all of one row's obligations can qualify that row.
9. Test a changed baseline, omitted requirement, stale result and manually changed status separately.
10. Run the eight checks that belong to W55 from their prerequisites before writing the terminal reports.

**Exit.** Each of the 55 items has a reproducible decision. Each approved item has evidence for every required output and condition.
The host can reproduce each qualification decision from the planning ledger and the candidate evidence. [Decision requirements](completion-plan.md#completion-is-a-separate-evidence-backed-decision)

On an acceptance run with evidence, use `acceptance_prerequisites` to inspect named checks and work-item verdicts. Each check records the host validator's result and the prerequisites that still need to pass. Each work item records its own result, unmet checks and unqualified predecessor items. A positive W55-RSI01 validator result requires the host-selected RSI stage replay and a matching retained report.

The host derives W55-A01 after it has established the other required checks and bound their results to the same candidate, runtime and current trust. Omit W55-A01 from the supplied check outcomes and predicate manifest. Its result and derivation identity appear in the unsigned closure. A signed project decision comes after that closure.

For W03-A01, call `scicert.evidence.object_graph_semantic.replay_object_graph(candidate)` with the host-selected candidate on the installed checker during qualification. Write its canonical JSON bytes to `release/typed-object-graph-replay.json` under the artifact root. Include that file and the exact graph and store sources as W03 artifacts. The release verifier reconstructs the graph outcomes and storage round trip from the fixed original inputs. The cross-platform release audit and W39 follow-through remain required.

For W02-A01, call `scicert.evidence.canonical_decoder_semantic.replay_decoder(candidate)` on the selected installed checker. Write its canonical JSON bytes to `release/canonical-decoder-replay.json` under the artifact root, with the original codec, CLI and API sources. The host replays the canonical vectors and compares the CLI and API results. Record the installed runs on both supported platforms for W02 qualification.

For W04-A01, call `scicert.evidence.first_order_typing_semantic.replay_first_order_typing(candidate, exemplar)` with the original bytes of `examples/spd_bernoulli/current/bundle.json`. Retain the canonical `release/first-order-typing-replay.json`, the bundle, and the source and specification files named in the report. The verifier exercises the core typing rules for all registered predicates and term operators, including adverse context, dimension and information-flow cases. Formal correspondence and the wider scientific-typing and authority requirements remain open.

For W07-A01, call `scicert.evidence.assumption_closure_semantic.replay_assumption_closure(candidate, lock)` with the original bytes of `tests/fixtures/mathlib-lake-manifest.json`. Retain the canonical `release/assumption-closure-replay.json`, the lock, and the source files named in the report. This check covers the public exact-rational assumption receipts and the host's handling of compiler axiom diagnostics. The release audit also requires fresh native verification on the selected candidate.

For W08-A01, call `scicert.evidence.exact_arrays_semantic.replay_exact_arrays(candidate)` on the selected installed checker. Retain the canonical `release/exact-array-replay.json` and the sources named in the report. The check replays fixed binary32 and binary64 values, directed enclosures, sparse storage and exact operator binding. Cross-platform release audit and W41 follow-through remain required.

For W09-A01 and W10-A01, call `scicert.evidence.spd_enclosure_semantic.replay_spd_enclosure(work_id, candidate, lock)` with the selected installed checker and the original bytes of `tests/fixtures/mathlib-lake-manifest.json`. Retain canonical results in `release/spd-residual-replay.json` for W09 and `release/pointwise-enclosure-replay.json` for W10. Include the lock and the sources named in the corresponding report. The checks cover the exact-rational backend. Qualification also requires native replay, capacity evidence and the W41 and W42 follow-through.

For W11-A01 and W12-A01, call `scicert.evidence.exact_tail_semantic.replay_exact_tail(work_id, candidate, exemplar)` with the original bytes of `examples/spd_bernoulli/current/bundle.json`. Retain the original bundle, exact source files named in the replay, and the canonical `release/bounded-mean-replay.json` for W11 or `release/exponential-witness-replay.json` for W12. The checks cover parameter and tail-witness binding on the exact-rational backend. Independent semantic correspondence, fresh native replay and cross-platform release qualification remain required.

##### Record a planned directory

Keep the trailing slash in the work-evidence `artifacts` key. For a planned output named `benchmarks/`, write the canonical inventory to `benchmarks/.scicert-output-manifest.json` under the frozen artifact root and assign its SHA-256 digest to `artifacts["benchmarks/"]`. Build nested manifests before their parents if both directories are planned outputs.

```python
from pathlib import Path

from scicert.core.codec import raw_digest
from scicert.evidence.planned_artifacts import MANIFEST_NAME, build_output_directory_manifest

root = Path("/path/to/candidate-evidence")
name = "benchmarks/"
manifest = build_output_directory_manifest(root, name)
(root / name / MANIFEST_NAME).write_bytes(manifest)
print(raw_digest(manifest))
```

Project acceptance checks the inventory against the exact regular files present at replay, including paths, byte counts and content digests. It excludes the inventory itself and the two terminal report paths. Each directory may contain up to 16,384 entries and 1 GiB of member content. List any member that a semantic validator reads as a separate artifact under its original relative path. The release closure checks that file against the directory inventory and checks directory member digests against current withdrawals.

#### Run the release decision

1. Run this missing-evidence control from the checkout. Use new report paths on each attempt.

```sh
report_dir=$(mktemp -d)
python tools/check_project_acceptance.py \
  --output "$report_dir/acceptance.json" --assurance-output "$report_dir/assurance.json"
```

The control must return 1. The summary must show `INCOMPLETE` and zero qualified items.
The acceptance report's `decision` must match the assurance report's `final_decision`.

```sh
jq -e --slurpfile assurance "$report_dir/assurance.json" '
  .decision == "INCOMPLETE" and .decision == $assurance[0].final_decision
  and .run == $assurance[0].run' "$report_dir/acceptance.json"
```

2. Use the installed `scicert-project-acceptance` entry point with explicit candidate, artifact root, contract, ledger and report paths.
   Both entry points use `scicert/project_acceptance_cli.py`.
   The checkout wrapper defaults to the checkout root. The installed command defaults to the working directory.
3. Bind its RSI inputs to the host-selected campaign, checkpoint, observations and trust settings.
4. Test the installed wheel and source distribution outside the checkout.
   Invoke `scicert-project-acceptance` with the same explicit arguments as the checkout command.
   Compare exit codes, decisions and evidence identities for equivalent inputs. [Installed command requirements](reviews/2026-11-19-work-plan-review.md#1-make-the-final-decision-executable-on-a-real-candidate)
5. For the release run, supply the reviewed qualification ledger with `--ledger`.
6. Supply the source-bound evidence and signed decision with `--input`.
   For the current contract, derive the unsigned closure with `release_decision` set to `null`.
   Copy `semantic_result_digest` and `evidence_closure_digest` from the acceptance closure into a `scicert-project-release-decision/0.2` envelope.
   Sign the canonical envelope without its `signature` field using the configured project release key.
   Reuse the same host candidate, trust snapshot, evaluation time and evidence when submitting the signed decision.
7. Use the host's `--candidate`, `--authorities`, `--trust-snapshot`, `--runtime-evidence`, `--evaluation-time` and `--max-age` values.
8. Set the artifact root to the directory containing the candidate evidence at its recorded relative paths.
9. Run the checkout command below with the host's values.
   The path variables identify existing inputs. The host supplies the time and maximum age in seconds.
   The [CLI test fixture](../tests/test_project_acceptance_cli.py) shows the input formats.

```sh
release_reports=$(mktemp -d)
python tools/check_project_acceptance.py \
  --root "${artifact_root:?set the candidate evidence directory}" \
  --contract "${contract_path:?set the approved completion contract}" \
  --ledger "${ledger_path:?set the derived qualification ledger}" \
  --input "${evidence_path:?set the evidence and signed decision file}" \
  --candidate "${candidate_path:?set the host candidate file}" \
  --authorities "${authorities_path:?set the host release keys file}" \
  --trust-snapshot "${trust_path:?set the current host trust file}" \
  --runtime-evidence "${runtime_path:?set the runtime evidence file}" \
  --evaluation-time "${evaluation_time:?set the host evaluation time}" \
  --max-age "${max_age:?set the host trust age limit}" \
  --output "$release_reports/acceptance.json" --assurance-output "$release_reports/assurance.json"
```

10. Compare both reports and their candidate identities against an independent replay. [Command arguments](../tools/check_project_acceptance.py)

| Exit | Meaning | Action |
| --- | --- | --- |
| 2 | Invalid input or failed execution | Correct the reported cause. Run the command again with new report paths. |
| 1 | Incomplete | Return each blocker to the owner of the affected work item. |
| 0 | Complete | Close the project only for the authenticated candidate with matching `COMPLETE` decisions and all required evidence. |

The implementation procedures use ASD-STE100 Issue 9. Project identifiers and command names have their repository spelling. [ASD-STE100 writing rules](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf)
