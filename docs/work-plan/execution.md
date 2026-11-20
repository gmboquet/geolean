# Execution and handoffs

## Start in parallel

| First handoff | Owners | Artifact that unlocks the next consumer |
| --- | --- | --- |
| Clean standalone build and replay | PP09 with PP10 | Pinned build and approved offline deployment on Linux and macOS, compiler/import and audit inventories, and independent replay instructions. |
| Installed source-to-proof reference | PP02 with PP01 and PP09 | One installed SciCert artifact using the selected GeoLean proof path for the three bounded-iteration cases, including controls and compatibility. |
| Controlled study branch closure | PP02 and PP10 with PP01 and PP03–PP09 | One exact candidate with a proof root and consumer test for each currently ready branch, progressing to the full composed graph. |
| First ready field input | Existing pilot DATA, PRODUCER and DELIVERY owners | Adopted scope, independent input and actual witness, followed by installed proof graph and measured replay. Work continues for other pilots while those inputs are obtained. |
| Semantic acceptance | PP10 with PP02, PP08 and PP09 | Native results and authority read from validated evidence for the exact candidate. Keep exercising the incomplete candidate and required failure cases. |

Use the existing file reservations and handoff locations in the
[dispatch manifest](../../provenance/scicert-plan/release/parallel-work-packages.json).
Implementation can start with pinned reference inputs. Canonical artifact and
acceptance dependencies govern when a claim can be accepted.

## Dependency order

The register distinguishes preparation from candidate-dependent execution
and acceptance. `SCOPE`, source-authoring, and independent fixture/reference
tasks can start with pinned examples as their inputs become available.
`HANDOFF` and `CLOSE` consume the canonical check or work-item results and
the additional integration evidence listed by the register. A run record
with a failed result identifies the blocker for its consumer.

| Consumer | Prerequisite evidence |
| --- | --- |
| `CANDIDATE-INSTALLED` | An exact wheel from `COMPAT-BUILD` and independent host approval from `COMPAT-HOST`. Historical fixtures must use the verifier for their manifest format. |
| Controlled study `E2E-*-RUN` and `E2E-COMPOSE` | Frozen inputs and producer evidence, the exact installed candidate and each branch's upstream roots. Check the [branch order](tracks.md#controlled-end-to-end-demonstration). |
| Pilot native and measured replay | The adopted case charter, the regime's audited `READY` graph, the installed candidate, and separate cold/warm records. A fresh-input run also reads the actual regime handoff selected by its `FRESH-INPUT` task. |
| Cross-pilot edge binding | The link's `INPUTS` record names the selected upstream and downstream regime `NATIVE` task IDs and root digests. Verify each selected result before constructing the composed edge. |
| Earth installed compile and independent review | Authored source and verified-lowering readiness, exact component/subtest bindings, the independent oracle, adverse result and domain decision. |
| Release gate `RELEASE-G07` | All canonical work-item results, six preceding release gates, original work follow-through, research and discovered obligation dispositions, and the current candidate's semantic acceptance. |

`INT-G00`–`INT-G04` use the dispatch manifest's **integration** stage
definitions. `RELEASE-G01`–`RELEASE-G07` use the project contract's
**completion** gate definitions. The two sources use some of the same G
numbers for different decisions. The register prefixes identify which
definition applies.

Record any dependency that becomes concrete during execution in the
task handoff. Include the selected task ID, exact candidate and artifact
digest. Examples include the selected pilot cell, a newly identified
prerequisite theorem, and every numbered continuation needed before
`READY`. The static register and its checks cover the known edges.
The handoff supplies these candidate-specific selections.

## Clean build and approved replay

1. Record the GeoLean revision, clean working tree, whether the dependencies
   came from source or a measured cache, and the platform/toolchain. In a
   fresh checkout, run the documented build with Elan, the exact
   [toolchain](../../lean-toolchain) and [dependency lock](../../lake-manifest.json).
   Investigate failures in the Lake dependency and ProofWidgets steps before
   relying on a fresh build. Record Linux and macOS runs independently.

   ```sh
   git rev-parse HEAD
   git status --short
   lake --version
   lake exe cache get
   lake build
   python3 tools/check_lean.py
   python3 -m pytest -q
   ```

2. Inventory every supported proof module and import closure. Triage failures
   in the research import list against the work/check IDs that need them.
   Record required compile errors, missing dependencies, unresolved proof
   terms and performance limits. Repair a required module with its theorem
   statement, original scope and named axiom audit intact. Keep the catalogue
   of unpromoted modules and their reasons visible. Verify any supported
   module missing from the default import list explicitly.
3. Use the [proof environment tooling](../proof-environment.md) to export a
   complete dependency bundle, pin the approved digest in independent host
   configuration, verify and restore the bundle on an independent clean host
   of the same OS and architecture, then
   replay with network denied under the approved worker policy. Include
   compiler, import paths, compiled objects, source, versions, command,
   allowed axioms and unresolved trusted components in the result.
4. Exercise the canonical W50 controls for mismatching source/compiler,
   changed import and environment, corrupt or stale cache, interrupted
   publication, timeout, resource exhaustion and cancellation. Check that
   a warm method cache still runs the input proof and that all failures
   preserve their stage and scope. Use the consumer's host isolation and
   runtime limits. Repeat with representative proof/GPU/producer workloads
   where the SciCert case uses those resources.
5. Publish one approved, replayable exact-candidate run and its independent
   reproduction, measuring the cold and warm paths with actual trials.
   Validate the audit includes the selected method and input root and the
   axioms permitted by that profile. Keep the binary/source and host trust
   scope explicit.

## Installed SciCert compatibility procedure

1. Record both source revisions, toolchain pins and the compatibility mapping
   for SciCert's expected Lean names, namespaces, profiles and dependency
   layouts. Decide the integration at PP02/PP09/PP10 with the existing public
   interface and frozen receipts as constraints. Verify declaration meanings
   and axiom inventories for shipped roots against the old route. Preserve
   the archived source and original toolchain path for historical replays.
2. Start with the [bounded-iteration reference handoff](../../provenance/scicert-plan/release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json).
   Build the SciCert wheel and sdist with the selected GeoLean sources or
   locked build artifacts and install into an isolated environment. Make the
   release manifest identify the GeoLean revision, proof/library inventory,
   compiler/environment digest and actual installed proof target. Exercise
   the public author/parse/typecheck/compile/run/inspect/certify/explain/replay
   operations applicable to the reference cases. The source and proof hashes
   recorded in the receipts must refer to the artifacts that were consumed.
3. Replay the three bounded-iteration cases and their independent expected
   results. Run the SciCert consumer suite
   `tests/test_language_v1_bounded_iteration_installed.py` at the pinned
   source, then reproduce with the changed integration. Retain source,
   imports, typed IR, execution trace, proof request and observed result.
4. Change original bytes, a dependency/target, a premise, compiled output,
   trace, proof object, and host pin in isolated runs. Run unsupported and
   resource-limited cases. Consume a valid conditional proof with missing
   empirical evidence and preserve the conditional outcome. Include old
   receipts and the earlier W02/W03/W04/W07–W12 controls in the installed
   regression suite before adopting the integration more broadly.

## Select and close a work item

1. Find its [package steps](packages.md) and [canonical check](acceptance-index.md).
   Read the exact requirement, work-item and check dependencies, acceptance
   tests, planned files, affected consumer and earlier evidence. For a row
   without named scenarios, use its work-level acceptance statement and
   follow-on requirements. Select a positive case, the required negative
   cases, and an independent reference or inspection.
2. Confirm the original source inputs, exact intended-use scope, adopted
   bounds/run budget, and approved environment required by the consumer.
   Record missing inputs with the SciCert owner that supplies the decision.
   Prepare the theorem/reference and all independent work that can proceed
   while an adopted external asset is missing.
3. Prove the exact stated proposition and retain every premise. Verify the
   required rejection, resource and open/partial outcomes. Compose any
   upstream roots through model/law/world/procedure identities so a
   mismatching root or substituted sample/mesh is rejected even when its
   own proof is valid.
4. Publish the handoff under the existing SciCert owner. Required contents
   are package and canonical check IDs, GeoLean and SciCert commit/build
   identities, source inventory and request digests, interface versions,
   trusted environment and invocation, actual results and counts, named
   axiom audits, resource limits/measurements, remaining premises and
   unresolved obligations, the independent reference, and the installed
   consumer fixture. Preserve separate formal, empirical and qualification
   outcomes.
5. Repeat on the independent host required for the check and retain actual
   native and consumer outputs. Review the currentness of source, proof,
   profile, producer, data and trust dependencies before reusing evidence.
   Missing, skipped, stale or unsupported proof work stays open in the
   consumer's acceptance result.

## Inputs that need an external owner

The contract's `E01-EVIDENCE` through `E04-EVIDENCE` tasks identify the
canonical asset owners and work-item closeouts that consume their results.
The table also identifies the case-level inputs needed for field runs.

| Dependency | Supplier | Work that can advance while it is open |
| --- | --- | --- |
| Domain-adopted target, regimes, useful tolerance and independent raw evidence | Pilot DATA/domain owner with PP07 and PP10 | Implement contract types, synthetic probe, reference calculation and mutation tests. |
| Actual solver/service and independently produced witness | Pilot PRODUCER owner with PP10 | Implement checker and audit against a fixed reference and another ready producer case. |
| Approved second host, process isolation and representative capacity | PP09 and host owner | Complete local exact-source positive and adverse cases, portability manifest and independent review packet. |
| Method approval, current trust and actual provenance/exposure | PP08 and accountable domain/registry owner | Prove the conditional method and protocol invariants and exercise the interface with fixed audited inputs. |
| Technical evidence and independent review | PP10 and the assigned reviewer | Build the theorem-to-artifact trace and re-run required checks on the selected candidate. |

The [track gates](tracks.md) describe where the resulting evidence is used.
