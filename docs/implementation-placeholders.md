# Temporary acceptance during implementation

Complete GeoLean development independently of SciCert's implementation
schedule. Use an explicitly marked development placeholder when a scoped
proof is implemented and audited and the exact application originals are
pending. Regime and cross-pilot `-BIND-REQUEST` and `-HANDOFF` tasks can
use this rule as well as standalone source and fixture tasks. A placeholder
requires an observed proof and adverse replay for the same scoped method.
No reviewer sign-off or issuer signature is required for the placeholder.

In the local task register, run `python3 tools/work_plan.py show TASK-ID`
to see the task's acceptance rule and prerequisites. For each fixture, record
the original role it stands in for, the fixture's repository path and SHA-256,
and the exact deferred command and expected result when the original inputs
are available. Until then, name the existing intake and consumer recipe that
will run the replacement. Record a task completion only after its own exit
evidence is satisfied.

For a request binding, record the formal interface, scope, positive and
adverse fixtures, observed replay, named audit and upstream handoffs by
digest. Preserve the exact request and publication IDs that will provide
the current candidate's originals. For a handoff, pin the binding and name
the intake and downstream consumers. Use
`IMPLEMENTED_WITH_VALIDATION_PLACEHOLDER` and set empirical validation to
`PENDING_ORIGINAL_REPLAY`. This records GeoLean development completion
under the audited scope. A checked fixture establishes the stated theorem
and premises for that fixture.

Use `python3 tools/work_plan_placeholder.py TASK-ID` to create each
development record from the committed scope, fixtures, replays and audit.
Use `--verify` to compare the record with the pinned evidence. The referenced
files are available with `git show REVISION:PATH`. Commit the binding before
generating its handoff so the handoff can pin those exact bytes. Use
`python3 tools/work_plan.py status` to see implementation progress and the
number of regime and link handoffs awaiting empirical replacement.

For the three W39 language handoffs, retain the original request, proof,
observed replay and named axiom audit as
`IMPLEMENTED_WITH_VALIDATION_PLACEHOLDER`. After the cutover, the matching
`GEOLEAN-IN-W39-LANG0n` and `W39-LANG0n-T01/T02/T03-RUN` tasks verify the exact
current candidate, measure the positive and adverse runs, and compare the
observed results against the registered empirical reference. Evidence from
those executions governs validation. The three handoffs require no reviewer
sign-off or issuer signature.

Use `python3 -m tools.prepare_scicert_w39_return capture` to retain a measured
proof from the selected request and owned Lean environment. Then pass the
capture directory and its `capture.json` digest, the pinned host trust
snapshot and evaluation time, and a fresh output directory to
`python3 -m tools.assemble_scicert_w39_return assemble-empirical`. The
command reports the approval digest and writes the original replay,
compiler, input, import and audit closure under the output `store`.
The host selects that digest for the matching SciCert intake.

At application validation, the registered intake substitutes the exact
request and original publication, including current target, model, selected
proof environment and upstream receipts. The consumer runs fresh proof and
empirical checks on those bytes and records the observed results against the
registered criteria. Preserve open scientific premises and adverse outcomes.
The SciCert detailed task register owns those application validation tasks.
