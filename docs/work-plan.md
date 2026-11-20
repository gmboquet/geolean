# GeoLean work plan for SciCert

## Completion target

An installed SciCert candidate can replay every required formal obligation
against the original scientific input on an independently configured host.
Each replay returns the exact proposition, remaining premises, approved
compiler and library identities, axiom audit, and actual outcome. SciCert
uses that evidence alongside its simulation, statistical, and empirical
checks. Profile admission, intended-use qualification, and release,
production, and training decisions belong to SciCert.

This plan uses the formal responsibilities in SciCert commit
`70bedd863f9854d7c922280b2efc7a35a4ca5fca`. The SciCert work ledger and package
manifest remain the sources for check IDs, owners, prerequisites, and acceptance.
The standalone library uses `GeoLean.*`. The installed SciCert interface must
preserve its public API, wire formats, and existing `SciCert.*` compatibility.
Keep the compatibility work at the integration boundary and prove it against
existing fixtures before changing imports in a shipped SciCert build.

## Starting point

- GeoLean extraction `24e36b4` compiled 40 core and example modules with the
  pinned local Lean dependency objects. It passed 37 Python tests, two positive
  and 17 negative proof fixtures, and 74 named axiom audits. A clean Lake
  dependency install, an independently configured host replay, and adoption
  by an installed SciCert build still need evidence.
- [The full research import list](../lean/GeoLean/Research.lean) includes
  inherited elaboration failures. The [source archive](../archive/README.md)
  preserves the original proof inputs and records. Promote a research module
  into the supported build when a SciCert obligation needs it and its proof
  and imports pass the pinned build and audit.
- SciCert's retained bounded-iteration run supplies three concrete language
  cases. Its retained controlled study reports a four-node bounded-IID native
  replay and a separate 20-campaign joint-confirmation result. Use these as
  reference cases for the new integration, with fresh evidence for the exact
  new candidate. The coordinated SciCert handoff records independent-host
  reproduction and full pilot qualification as open.

## Work and exit tests

Start all available work under the existing SciCert owners. The numbered
steps are an integration order. Keep the 46 preparatory tasks and the six
language tasks under their existing owners. Teams can prepare proof slices,
independent references, runtime tests, and candidate inputs in parallel.

### 1. Reproduce the standalone build and approved replay

PP09 owns W50 and interface I09, with PP10 consuming the release artifacts
under W53. Reuse the [Lake project](../lakefile.toml), [proof environment
tools](proof-environment.md), and [owned replay runtime](../geolean/core/owned_kernel.py).

- On fresh Linux and macOS environments, build the supported modules using
  the pinned Lean and Mathlib dependencies. Finish the documented Lake setup,
  including the ProofWidgets dependency step. Run `python3 tools/check_lean.py`
  and the Python tests, then export, approve, restore, and replay a bundle
  offline. Record source-built versus imported objects and the remaining
  trusted components.
- Exercise an accepted proof and a rejected proof on each host. Change a
  source, import object, environment digest, and cache entry in separate
  trials. Check rejection before an altered artifact can supply a proof.
  Include timeout, resource exhaustion, cancellation, and interrupted cache
  publication. Record their distinct outcomes and preserve a fresh per-input
  kernel check after a warm library lookup.
- Publish the source revision and digests, dependency locks, approved
  environment inventory, commands, named audits, and cold and warm time and
  memory measurements. Use representative workloads and the budgets in W50
  for acceptance. The small core build serves as the first smoke test.

### 2. Connect one installed source program to an actual proof

PP02 owns I02, W39 and W48. PP01 supplies the shared types and denotations
through I01 and W38. PP09 supplies the approved replay interface.

- Reuse the existing SciCert request and receipt contracts. Bind original
  input bytes and dependencies, claim and exact target/model/law/procedure,
  assumptions, and obligations. Reconstruct a verifier-owned Lean source
  from structured input and bind the output to the request, proposition,
  remaining premises, proof source and object, library and compiler
  environment, and audits.
- Begin with the installed bounded-iteration fixtures for W39-LANG02,
  W39-LANG03, and W48-LANG01. Reproduce the three cases against independent
  expected values and traces. Use an isolated installed SciCert API and CLI
  with the selected GeoLean build. Check existing namespaces and receipt
  decoding. Historical artifacts retain their original byte identities.
- Mutate source bytes, target, assumptions, model/law/procedure identity,
  compiler input, and output trace one at a time. Also test missing native
  evidence, an unauthorized runtime, and a non-Lean result claiming
  `kernel_checked=true`. Assert the exact formal failure or partial result.
  Supply a conditional theorem without its required empirical evidence and
  verify that SciCert retains the theorem and leaves the application open.
- Extend parser soundness and bounded completeness, typed source semantics,
  and compiler preservation or sound translation validation in the existing
  syntax, semantics, and compiler BUILD/REFERENCE tasks. Select the next
  case-blocking construct from an actual pilot program. Include execution
  failures and resource limits in the source-to-trace checks. The full target
  includes the language contract's Earth and cross-science programs.

### 3. Deliver the mathematical obligations needed by SciCert

Each owner selects the next obligation from a required SciCert capability
with exact inputs and an independent reference. Reuse the earlier ledger
obligations called out in each row's prerequisites.

| SciCert owner and interface | GeoLean deliverable | Exit test |
| --- | --- | --- |
| PP01, I01, W38 | Scientific types, units, time/frames, geometry, data and model denotations, and exact target correspondence. | Independent meaning check and source-bound replay for the target. Reject unit/frame changes and incompatible model or data substitution. |
| PP02, I02, W39/W48 | Bounded decoders, source and compiler correspondence, proof composition, and installed receipt delivery. | Run the installed checks in step 2 and replay both individual obligations and their composed root for the same request. |
| PP03, I03, W41/W42 | Rigorous arithmetic, residual and conditioning bounds, spatial discretization and FEM/QoI error, conservation, and refinement. | Replay original solver/mesh/witness bytes against a manufactured or independent numerical reference. Reject a wrong bound, mesh, or mismatched witness. |
| PP04, I04, W43 | Validated dynamics, stability and conservation, coupling, and accumulated error. | Check the trajectory and composed bound against independent balances or convergence. Reject inconsistent interfaces and a missing error channel. |
| PP05, I05, W44 | Laws, dependence, sampling and stopping premises, risk and joint coverage, and numerical-to-statistical composition. | Recover coverage from the exact law and procedure. Compare a small finite case or analytical reference. Reject false independence, changes to stopping, and understated risk. |
| PP06, I06, W45 | Forward and inverse UQ, transport, integrals, and bounds across alternative models. | Reconstruct a source-bound useful enclosure against an independently evaluable reference. Reject a changed prior, likelihood, alternative history, or omitted uncertainty term. |
| PP07, I07, W46/W47 | Formal observation and calibration models, model discrepancy, conditional transport, and identification limits. | Show that model-conditional conclusions keep their stated empirical premises. Use a counterexample when identified sets or conflicting observations prevent a stronger conclusion. |
| PP08, I08, W40/W49 | Auditable formal method obligations and applicable sampling or evidence-protocol invariants. | Replay a scoped obligation and verify invalidation when a dependency or applicable admission changes. SciCert supplies current trust and actual custody evidence. |
| PP09, I09, W50 | Approved compiler, imports, proof replay, cache, runtime resources, and audit records. | Run step 1 and repeat it at the scale needed by the integrated candidate. |
| PP10, I10, W51–W55 | Producer witness checks, installed proof support for demonstrations and pilots, and reproducible formal evidence for independent review. | Run step 4 through the installed SciCert consumer. |

Every handoff includes the canonical check ID, exact source commit and input
and request digests, interface versions, approved environment, replay command,
actual result, named axioms, resource limits, independent comparison, adverse
control, and a consumer fixture. Record unresolved obligations and who can
supply missing inputs. Use the SciCert package manifest's existing handoff
format and preserve each check's ledger prerequisites.

### 4. Close the demonstration, pilot, and release evidence

- For the controlled E2E demonstration, PP02, PP09, and PP10 integrate all
  eight required native branches on one installed candidate. Cover solver/FEM,
  coupled dynamics, chronology, fossil likelihood, forward UQ, inverse UQ,
  identification, and statistical coverage. Bind the composition edges to
  the original inputs and each upstream proof. Replay from a perturbed
  producer input, test host-bypass controls, and have an independent host
  reproduce the composed result. Retain the model-conditional scope and
  the outstanding empirical premises.
- For the first field delivery, follow SciCert's choice of the first branch
  with an adopted claim, working producer, and independent input/reference.
  Deliver its required native proof graph under W48-PIL01/02 and measured
  replay under W50-PIL01. Repeat across the applicable formal obligations
  in the nine branches, 36 regime cells, and seven cross-pilot links. Bind proofs to the same installed
  candidate as the independent fresh-input and review evidence used by
  W53-PIL02 and W54-PIL01.
- PP10 supplies the W53 installed release, W54 independent review, and W55
  acceptance inputs. Record every applicable formal obligation with its
  originating SciCert check and consumer result. Reproduce from the release
  artifacts on a clean independent host. Use W55-PIL02 and the full W55
  decision to evaluate the integrated evidence for the exact candidate.
  A skipped replay, missing dependency, or unresolved required proposition
  leaves that formal obligation open. GeoLean support is complete when every
  required formal obligation has a successful, independently replayed result
  and the installed SciCert consumer uses it with its exact scope.

## Source of requirements

The following paths are in the pinned SciCert commit. They are planning
references for the standalone work.

| Requirement | Canonical SciCert source |
| --- | --- |
| Formal boundary, request bindings, and acceptance controls | `contracts/project-completion.json#/architecture` and `docs/architecture.md` |
| Work/check IDs, acceptance dependencies, and current evidence | `release/work-items.json`, `release/parallel-work-packages.json`, and `docs/work-packages/01.md` through `10.md` |
| Existing dispatch and executable handoffs | `docs/parallel-work-plan.md` and `docs/implementation-plan.md` |
| Language syntax, semantics, verified compilation, and cases | `contracts/scientific-language.json` |
| Controlled demonstration and the nine pilot branches | `contracts/e2e-demonstration.json` and `contracts/pilot-support.json` |
| Scoped bounded iteration and coordinated integration evidence | `release/parallel-runs/PP02/2026-11-19-bounded-iteration/handoff.json` and `release/parallel-runs/PP10/pilot-integration/2026-11-20-coordinated-plan/handoff.json` |
