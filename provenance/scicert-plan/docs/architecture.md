# Architecture

SciCert organizes certification as a chain of explicitly typed claims and
evidence. It follows the ASCI separation between code verification, solution
verification, validation, uncertainty quantification and assessment for a
particular use. These layers compose through declared contracts; success at one
layer does not silently establish the next.

The core serves all scientific disciplines. Earth Challenge is the first full
application portfolio; it does not define a closed set of scientific concepts.
Astronomy, biology, chemistry, physics, engineering, and mathematical science use
the same source language, typed claims, evidence graph, and scoped qualification
rules through versioned libraries and admitted profiles. A study need not have
an Earth identifier, geological clock, mesh, or numerical simulation.

The target language makes the ASCI-style assurance plan explicit: intended use,
phenomena assessment, validation hierarchy, code verification, solution
verification, observation-based validation, uncertainty, and adequacy. GeoLean
supplies formal evidence where applicable. The [language specification](scientific-language.md)
and [cross-science acceptance contract](../specification/scientific-language-cross-science.json)
require astronomy, biology, and chemistry demonstrations on the same core.
An extensible interface alone does not establish scientific capability.

The verification interface accepts native programs and external scientific
submissions. Papers, derivations, proof objects, notebooks, binaries, supplied
answers, models, observations, experiments, reviews, and mixed arguments pass
through admitted interpretation and evidence routes into the common claim graph.
Original artifacts and their adopted meanings remain visible. Importing a result
does not verify its producer, and reviewing an interpretation does not prove a
natural-language translation. The verifier does not execute embedded producer
code during parsing or proof replay.

Each assurance plan resolves the full verification-aspect inventory from the
claim and its actual dependencies. File formats cannot waive obligations.
Positive, negative, infeasible, and partial scientific conclusions have their
own precise scopes; ingestion status, evidence verdict, and qualification remain
separate. See the [solution coverage contract](../specification/scientific-solution-coverage.json)
for required routes, mechanism controls, and independent acceptance evidence.

SciCert does not extend Lean's logical authority. Lean's ecosystem already
provides proof, axiom, and statement-validation tools. SciCert adds the common
scientific contracts and evidence workflow around those tools. A checked theorem
establishes its precise formal proposition relative to its foundation; observations
and model-to-world applicability require separate evidence. A candidate must not
control the independent challenge target that determines its success.

Capability reporting keeps representation, execution, formal support, empirical
support, and intended-use qualification as separate dimensions. A software report
does not confer an external institution's certification authority. RSI validity,
reward eligibility, measured improvement, and checkpoint promotion are likewise
separate decisions; training and deployment remain external operations.

## SciCert and GeoLean

**SciCert is the full scientific certification system. GeoLean is the Lean formal
verification subsystem within it.** These names identify different scopes;
GeoLean is not an alternative name for the whole system or a separate scientific
qualification authority.

| Responsibility | SciCert system | GeoLean subsystem |
| --- | --- | --- |
| Scientific claims and composition | Public language/API, typed model/data/claim graph, source identities, assumptions and evidence rules | Lean denotations, source-to-claim correspondence and formal composition proofs for those same contracts |
| Simulation verification | Producer/witness integration, numerical and coupling obligations, reference comparisons and reporting | Formal arithmetic, solver/discretization/coupling bounds and conservation theorems under declared hypotheses |
| Statistics and uncertainty | Study design, sampling/selection/stopping records, actual procedure execution, uncertainty inputs and evaluation | Probability, coverage, dependence, numerical-to-statistical transport and inference theorems under explicit assumptions |
| Empirical validation | Observation operators, calibration/provenance, independent measurements, discrepancy and scientific adequacy | Formal reasoning about stated observation models and empirical premises; a theorem does not establish that the physical premises hold |
| Trust and qualification | Profile admission, campaign custody, host policy, intended-use assessment, release/review and training eligibility | Lean reconstruction and kernel replay, proof-library/environment binding, axiom audits and formal evidence with its exact trust scope |

External models, solvers and statistical/UQ producers propose candidates and
witnesses. SciCert calls GeoLean for the applicable formal obligations and
combines the returned evidence with separately supported execution, statistical
and empirical evidence. Domain authorities still adopt scientific requirements,
observations and usefulness criteria. Neither a solver success flag nor a Lean
proof alone grants physical validation, intended-use qualification or training
eligibility.

```mermaid
flowchart LR
  P[External models, solvers and witnesses] --> S
  O[Independent observations and study records] --> E
  subgraph SC[SciCert: full scientific certification system]
    S[Typed claims, provenance and verification contracts] --> G[GeoLean: Lean formal verification]
    S --> E[Simulation, empirical and statistical evidence checks]
    G --> C[Evidence composition and scoped qualification report]
    E --> C
  end
```

The shared request binds original inputs, the exact target/model/law/procedure,
assumptions and proof obligations. GeoLean's formal handoff binds the resulting
proposition and remaining premises to that request, the proof/library/compiler
identity, audits and actual checking outcome. SciCert preserves this scope in its
report. Changing the target, source or assumptions invalidates the binding;
missing/rejected formal evidence remains missing/rejected, and empirical premises
cannot acquire mathematical authority through a receipt. Exact-rational checks
that report `kernel_checked=false` remain useful SciCert results with that scope.

This defines subsystem responsibility in the existing repository. It does not
rename the `scicert` package/CLI, `SciCert.*` Lean modules, certificate formats or
historical evidence. GeoLean spans the existing formal definitions/proofs under
`scicert/proofs/` and the proof-related adapters/runtime/audit paths; language and
evidence policy remain part of SciCert. Lean and Mathlib are upstream dependencies.

The [completion contract](../contracts/project-completion.json) records this split
in `architecture`; W38–W55 record their SciCert and GeoLean responsibilities in
the canonical ledger. The [parallel dispatch](parallel-work-plan.md#scicert-and-geolean-work-in-parallel)
retains all ten package owners and 46 preparatory tasks, with six additional
language tasks (52 total). Both sides develop
against versioned interfaces concurrently; actual formal evidence is required
when accepting the corresponding integrated claim, not before starting data,
producer, empirical, statistical or reporting work. Existing scientific and
runtime qualification gates remain open.

## Required programming language and execution boundary

The [scientific language specification](scientific-language.md) defines the target version 1.0 grammar and semantics.
Its conformance matrix assigns the requirements to the existing owners and acceptance gates.

The [language contract](../contracts/scientific-language.json) is a mandatory
completion requirement. The current declarative source/certificate machinery is
an implementation base; it does not yet establish the full language. The required
path is scientist-authored source → parsed AST → scientifically typed, effect-checked
IR → executable plan and common claim roots → actual execution and certificate
evidence. Source programs express functions/modules, physical equations and
coupling, observation/data transformations, statistics, validation and claims.

SciCert owns parsing, diagnostics, module admission, controlled execution,
provenance and scientific evidence composition. GeoLean provides scientific
denotations, type/effect safety, execution correspondence and compiler-preservation
proofs. Each admitted pass needs a mechanized correctness proof or source-bound
translation evidence checked by a proven validator. This includes parsing and
elaboration, optimizations and lowering; proving only the emitted claim does not
prove that it means what the author wrote. Preserve probability laws and procedure
effects, including failed attempts, selection, stopping and holdout access.
Floating-point transformations require explicit error/refinement proofs.

The capability-limited workflow runner executes admitted language operations and
typed foreign interfaces. The certificate verifier continues to reject arbitrary
producer code/plugins: replay checks evidence without executing an untrusted
script. External solver internals, host/runtime/OS assumptions and physical or
sampling premises retain explicit trust/evidence boundaries. Programs that time
out, fail or use unsupported constructs cannot silently yield scientific success.
Compilation correctness preserves the declared meaning; empirical adequacy and
use-specific qualification still require their own evidence.

The [16 language checks](completion-plan.md#required-full-scientific-programming-language)
are assigned to existing owners. Six new syntax/semantics/compiler build/reference
tasks join the retained 46 preparatory tasks. Versioned AST, IR, trace, foreign-call
and proof interfaces let all 52 tasks start preparation independently; integration
consumes actual evidence as it becomes available.

## Scientific meaning and certificate composition

Scientific objects identify dimensions, units, spaces, domains, models,
quantities of interest, probability laws and procedures. A numerical candidate
and its tolerance do not define the scientific target. The model-defined output
profile requires existence and output uniqueness.

A numerical certificate establishes a bound for the declared model/output under
its hypotheses. A statistical certificate establishes a probability statement
under its declared law and procedure. Their composition transports a uniform
numerical error bound into the statistical statement, retaining both numerical
failure risk and statistical risk when applicable. Dependence and independence
are explicit; risk cannot be erased by changing representation.

The common proof DAG carries propositions and assumption effects. A cut can
discharge only its matching proved premise. Composing certificates retains the
required assumption closure, law, model and target identities. Coverage of a
procedure is distinct from the claim that one realized interval contains an
unknown target. Physical discrepancy and acquisition assumptions need their own
evidence and policy decisions.

The exact typing judgments, denotations, inference rules, encodings and resource
contracts are defined in `specification/normative-spec.txt`. This overview does
not replace that specification.

## Implemented layers

| Layer | Implementation and current boundary |
| --- | --- |
| Package interface | `scicert/`: version 0.2 API/CLI, canonical object graph, frontend, exact-rational checker, owned Lean reconstruction, evidence/process/policy infrastructure |
| Foundational semantics | `research/semantic-bridge/`: strict parsing, canonicalization, graph identity, scientific types, predicates, roots and method semantics |
| General certificate interfaces | `general-certificates/`, `energy-spaces/`, `flux-certificates/`, `fem-interval/`: numerical/statistical abstractions and an implemented normalized 1D diffusion profile |
| Shared proof composition | `shared-framework/`: common proof DAG, continuum outputs and legacy root integration; `statistical-program/`: native finite-law transport |
| Symbolic statistics | `symbolic-statistics/`: all-real-parameter Bernoulli mean coverage, without enumerating sample paths |
| Model-defined targets | `model-targets/` and `model-mean/`: existence/unique-output semantics and a closed source-bound numerical/statistical profile without submitted ideal output literals |
| Per-input kernel confirmation | `tools/replay_model_mean.py`, `tools/export_model_mean_proof.py`: owned bounded proof templates binding original source and requested claim |
| Reusable proof libraries | `tools/build_owned_library.py`, `tools/replay_model_mean_cached.py`: complete owned-library qualification and host-pinned compiled objects, with per-input kernel checking |

Paths in the middle rows are relative to `research/semantic-bridge/`.
The newer experimental profiles are not yet admitted through every production
registry, process or receipt interface. Shared mathematical semantics do not
imply complete production integration. The package's host semantic bridge and
the independent source profiles retain their separate trust scopes.

## Trusted infrastructure

GeoLean uses Lean/Mathlib as the kernel and mathematical library. Their exact pins and
dependency notices are retained under `lean/`, `provenance/` and `LICENSES/`.
Proof-environment manifests describe measured compiler/library inventories.
Host approval of their digest must be independent of the submitted certificate.
Compiled imports, the host runtime and incomplete binary/source correspondence
remain explicit trust dependencies.

The exact-rational backend trusts Python rule implementations and reports
`kernel_checked=false`. Strict replay and source-bound kernel export have
different, explicitly reported contracts. Neither a digest nor an echo of a
source packet establishes mathematical truth.

Mixle integration belongs at producer/adaptor boundaries, behind SciCert's
contracts. Existing adapters are in `scicert/adapters/`; dependency inventories
and remaining reuse work are in the specification and work ledgers. SciCert has
no dependency on Dakota, UQTk, EasyVVUQ or PSUADE.

## Ecosystem boundaries and dependency plan

Mixle develops and hosts models, solvers, statistical methods, and UQ methods.
Imbra runs GeoGPT and other frontier models. Imbra also runs agent campaigns and
evaluations. SciCert is the full scientific certification system and admits
certificate profiles; its GeoLean subsystem handles Lean formal verification. Earth
supplies 100 certification and conformance contracts. Imbra and Mixle will
develop five cases in depth. This plan does not claim 100 scientific solutions.

```text
Mixle: models, solvers, statistical methods, and UQ producers
    -> Imbra: agent execution, task campaigns, and evaluation
    -> SciCert: full scientific certification, profile admission, and qualification
         -> GeoLean: Lean formal verification within SciCert
```

Producer results remain untrusted until SciCert checks them under admitted
profiles. Keep three states separate:

1. A producer implementation exists.
2. SciCert admits a verification profile.
3. SciCert qualifies a result under an admitted profile.

A producer implementation does not imply an admitted profile. An admitted
profile does not qualify every result.

### Parallel work tracks

- The core verifier track develops semantics, evidence rules, APIs, release
  infrastructure, and independent review.
- The producer and harness track develops W14, W15, W23, W24, W26, and W37.
  SciCert owns certified protocol state. Imbra owns general agent campaigns.
- The scientific profile track develops W25 and W29 through W32. Mathematical
  admission and physical qualification remain separate.
- The Earth and GeoGPT track develops W28, W37, and the external Imbra and Mixle
  case work. SciCert does not own candidate development.

### Dependency corrections

An edge `A -> B` means that work item A depends on work item B.

| Changed edge | Purpose |
| --- | --- |
| W25 -> W09 | Start pure B01 mathematical admission without observation semantics. Keep physical qualification under W18 and W19. |
| W26 -> W01 | Map Mixle simulation APIs and define code qualification without waiting for FEM admission. |
| W32 -> W18, W19 | Develop generic discrepancy and causal profiles without the full Earth map. |
| W34 -> W20, W22, W33 | Gate the core verifier release without ecosystem or Earth conformance claims. |
| W37 -> W23, W24, W26, W28, W34 | Gate ecosystem integration after producer adapters, Earth mapping, and the core release audit. |

These key edges stay fixed:

| Fixed edge | Purpose |
| --- | --- |
| W28 -> W18, W19 | Base Earth conformance on observation semantics and qualification policy. |
| W30 -> W13, W16 | Base adaptive statistics on event semantics and the selection-family ledger. |
| W31 -> W13 | Base posterior and optimization claims on statistical semantics. |

W34 is the core verifier release gate. W37 is the ecosystem integration and
profile governance gate. W36 keeps candidate-bound soundness review separate.
The full project additionally requires W38–W55: general scientific semantics,
numerical/statistical/UQ methods, ASCI validation, production integration and
host-authenticated project acceptance. W53 is the complete scientific
distribution, W54 validates the integrated candidate using signed independent
review or content-addressed literature plus executable proofs, and W55 depends
on every required work item. Production authorization remains a separate decision.
See [the completion plan](completion-plan.md) and the canonical
`contracts/project-completion.json`; a core release or finite experiment does
not close those obligations.

### Tool graduation and Earth pilots

Agent-created tools must use two lanes. The exploration lane permits experiments
without certified claims. The certified lane requires fixed source and build
identities, admitted profiles, qualified evidence, and review. A successful task
run does not graduate a tool. SciCert must accept the tool qualification
obligations before the tool enters the certified lane.

The W37 engineering proposal selects these five cases:

| Role | Case IDs | Domain review | Replay |
| --- | --- | --- | --- |
| Near-term pilots | GC031, GC042 | PENDING | NOT_RUN |
| Stretch cases | GC006, GC025, GC076 | PENDING | NOT_RUN |

GC031 uses one archived rapid-product issue block. Its scope requires
release-time identity, a covariance schema, and one withheld final-product
comparison. GC042 uses one synthetic or archived field block. Its scope requires
acquisition and producer identities, held-out observables, and explicit
nonidentifiable alternatives. No real producer packets or Earth data are
provided.

The GC042 synthetic rehearsal now runs across the three project roles. Mixle
produces two nonidentifiable alternatives and an uncalibrated measurement
proposal. SciCert seals a one-draw campaign with a producer fallback. Imbra
reads the held-out observable after the seal. The replay binds source, build,
acquisition, run, profile, protocol, and campaign identities. It does not close
the real GC042 pilot replay gate.

The contracts record candidate profile needs and current blockers for all five
cases. They do not adopt thresholds or qualify a full scientific task. Replay
the two near-term cases across the project boundaries. Assign a profile or
blocker owner for each stretch case. Do not call an experimental tool or a task
attempt a certified solution.

## Remaining system work

General multidimensional FEM and associated functional analysis, continuous and
dependent/adaptive UQ, acquisition protocols, quantitative physical validation,
general source admission, production integration, hard isolation, provenance
and independent soundness review remain unfinished. Consult `release/progress.json`,
`release/work-items.json`, `release/research-register.json`,
`specification/discovered-work.json` and the ambiguity register for scoped
acceptance criteria. Retained platform reports include emulated x86_64 Linux;
they do not establish native Linux qualification.
