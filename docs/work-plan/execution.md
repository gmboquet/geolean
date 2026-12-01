# GeoLean execution and handoffs

## Implement one formal task

1. Open the `GL-*-SCOPE` record. Read the named source file, canonical check
   and intended SciCert input. Identify the exact Lean statement or internal
   runtime behavior, remaining premises and the one module or helper to
   change. If the request is underspecified, record its SciCert owner and work
   from a pinned formal fixture.
2. Perform `CHANGE-01` in the GeoLean source and keep the target and
   premises bound to the declared request. Prepare distinct positive and
   adverse proof fixtures in parallel. Preserve their original byte identities
   and expected outcomes.
3. Resolve the `READY` continuations and retrieve each required upstream
   GeoLean audit. Build the applicable Lean module and replay both fixtures
   in the approved formal environment. For a Lean source change, build the
   selected module with `lake`, then run `lake env lean` on the resolved
   fixture. Record commands, exact source and actual proof output.
4. Inspect the named axiom reports and exact statement. Record every
   residual assumption, proof failure and scope limit. For `GL-*-BIND-REQUEST`,
   retrieve the SciCert request, original-input publication and upstream
   GeoLean handoffs named by `show`. Compare their input identities and the
   versioned model, target and premises with the audit.
   If the audit used a fixture, pin its actual positive and adverse replays
   and the prerequisite handoffs. Use the [development placeholder](../implementation-placeholders.md)
   and record the exact original-input replacement under the registered
   intake and consumer. Track further GeoLean proof work as
   `GL-*-BIND-REQUEST-02` and link its result to the binding.
5. Check the listed upstream handoffs for artifacts without a separate
   request binding. Publish `GL-*-HANDOFF` with the audit, applicable request identity,
   compiler/environment and proof identities. The SciCert task named in the
   manifest retrieves it through `GEOLEAN-IN-*`.

## Standalone environment

On Linux and macOS, the assigned GeoLean owner prepares the pinned Lean and
Mathlib sources and builds the supported library. From the GeoLean root,
record `git rev-parse HEAD` and `lean --githash`. Follow
[the documented Lake setup](../../README.md#build-and-check) and
[proof environment instructions](../proof-environment.md). Use
`python3 tools/check_lean.py` for standalone proof fixtures and named
audits and `python3 -m pytest` for GeoLean's proof-runtime tests.

Export the compiler/import bundle outside the project and obtain an
independently recorded pin. Restore it on a host with matching OS and
architecture. Record one scoped proof, a failing altered input,
source/compiled import identities and approved runtime. The Linux and
macOS outputs feed `GL-LIBRARY-RELEASE`. Treat each long build, export,
restore or replay as separate continuations with exact output paths.

## Responsibility boundary

| Artifact | Producing owner | Consumer |
| --- | --- | --- |
| Proof statement, verifier-owned generated proof source, object and audit | GeoLean | SciCert exact-request installed verifier |
| Standalone Lean build, import/cache policy, compiler bundle and standalone restore and proof fixture evidence | GeoLean | SciCert host policy, installer and independent deployment audit |
| Scientific original inputs, model/target adoption, actual producer execution and reference | SciCert with external owners | GeoLean scoped proof request and SciCert scientific validation |
| Original inputs and producer results for language and controlled-study branches | SciCert `*-PUBLISH-INPUTS` owners | The matching GeoLean candidate binding checks the role inventory and replays the original bytes |
| Original regime input and witness, or selected transfer endpoint inputs | SciCert pilot producer or link owner | The matching GeoLean regime or transfer binding replays the candidate artifacts |
| Public API/CLI receipts, model-conditional application, qualification and final decision | SciCert | Independent reviewers and release authority |

The standalone GeoLean development path uses existing audited evidence
when original candidate inputs are pending. The evidence flow from SciCert
to GeoLean applies when a consumer requests proof of a specific application.

For example, `GL-W38-A05-HANDOFF` supplies the chart, measure and operator
transport proofs and `GL-W42-A03-HANDOFF` supplies refinement and QoI
proofs. The SciCert counterparts bind those results to the runtime claim,
physical inputs and independent reference. For `GL-ENV-LINUX-HANDOFF` and
`GL-ENV-MACOS-HANDOFF`, publish the inventory, standalone replay evidence
and restore instructions. SciCert's installed qualification tasks own
deployment of that bundle under the selected host policy. They can reuse
the standalone restore record when it covers the same qualifying host,
inventory, pin and clean-room conditions.

For the offline-build requirement, `GL-ENV-LINUX-HANDOFF` and
`GL-ENV-MACOS-HANDOFF` report the actual compiler and import builds from
`lean-toolchain` and `lake-manifest.json`, the licensed artifact inventories
and the offline restore outcomes. `GL-KERNEL-POLICY-HANDOFF` reports the
named axiom and compiler custody checks. SciCert's `W05-BASE-RUN` consumes
all three results to check environment identity and approval in the public
receipt.

For a local proof fixture, record exact meaning and result separately
from the field input's scientific reference. Handoff a proof with open
empirical premises as a scoped conditional result. SciCert checks the
actual producer, observation and procedure using its own safeguards.
