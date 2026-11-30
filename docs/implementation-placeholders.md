# Temporary acceptance during implementation

Until SciCert records `IMPLEMENTATION-READY`, use explicitly marked
development fixtures to prepare interfaces, implement consumers, and complete
standalone proof tasks whose own exit evidence is satisfied. Record the
fixture and interface identities, its exact scoped result, the producer task,
and the missing original or approval with its responsible owner. Continue
other available implementation while candidate-specific evidence is pending.

In the local task register, run `python3 tools/work_plan.py show TASK-ID`
to see the task's acceptance rule and prerequisites. For each fixture, record
the original role it stands in for, the fixture's repository path and SHA-256,
and the exact deferred command and expected result. Link the existing task that
will replace it. Record a task completion only after its own exit evidence is
satisfied.

Keep candidate `-BIND-REQUEST` and `-HANDOFF` tasks open until their exact
original inputs, replay environment, audits, and required attestations are
available. A checked fixture establishes its recorded theorem and premises
for that fixture.

The three W39 language handoffs use an explicit exception. Record the retained
original request, proof, observed replay and named axiom audit as
`IMPLEMENTED_WITH_VALIDATION_PLACEHOLDER`. The record satisfies the handoff
dependency for implementation. After the cutover, the matching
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

At SciCert's implementation cutover, use the registered request and publication
to replace each stand-in before candidate validation. Record the genuine
originals, observed replay, and accepted evidence under the existing task
IDs. The SciCert work plan in `docs/implementation-tasks.md` specifies the
implementation and replacement tasks for consumers.
