# Earth Challenge proof relationships

This plan builds reusable formal dependencies for the Earth Challenge paper
corpus. The authoritative paper files and payloads remain outside Git at
`/Volumes/KINGSTON/earth_challenge_experiments`. GeoLean retains only a
source-indexed dependency route, source-receipt hashes, shared proof interfaces,
and this work plan. A route is an **obligation to prove**, not a proof.

## Current source boundary

The [snapshot](../provenance/earth-challenge/snapshot.json) is generated from
the corpus progress register. It contains 93,975 source records: 3,198
previously reviewed Earth Challenge records and 90,777 newer metadata
candidates. Of the latter, 13,461 have a PDF with title and structure checked.
Only 10 sources currently have a source-bound partial theory receipt. Their
original PDFs have SHA-256 values rechecked when the graph is regenerated.
One additive OpenSWPC receipt binds its printed page-3 Eq. (1) to a new
three-dimensional fixed-box momentum theorem; the primary receipt remains
unchanged in the external corpus. Its viscoelastic Eqs. (2)–(6), temporal
regularity, solver and numerical validation are not yet proved as a system.
Another page-3 addendum encodes Eq. (5) exactly and proves its decomposition
into elastic stress rate plus explicit attenuation and memory terms. This is
an algebraic constitutive subclaim: a continuous Eq. (6) solution and the
coupling to the displacement field remain open.
An Eq. (6) addendum encodes each diagonal and shear memory drive and proves
that the one-step Crank–Nicolson update satisfies the corresponding midpoint
equation under a fixed drive. It also proves preservation of zero memory in
the zero-attenuation limit. Changing drives, full grid coupling and numerical
accuracy remain open.
An additive Thetis receipt binds printed page 4361, Eqs. (1)–(4), to a
fixed-depth horizontal-component theorem composing conservative mass and
vertical momentum balances, exact hydrostatic reduction, the moving-surface
anomaly derivative, and the source's momentum reduction with atmospheric
pressure neglected. Local regularity, product rules and domination remain
explicit hypotheses; weak-form links, hydrostatic error, tracer coupling, DG
operators, time integration and numerical validation remain open.
There are **zero** verified complete proofs from fundamental physics to a paper's
theory. The per-paper [route register](../provenance/earth-challenge/paper_routes.jsonl.gz)
distinguishes 10 source-checked partial routes, 90,767 topic-label candidate
routes, 2,528 Earth Challenge owner-field candidate routes, and 670 sources
still needing a physics route. These counts are
coverage of the planning index, not proof coverage.
The external corpus also has a SHA-bound, page-preserving text lead index for
13,461 PDFs. Its method-heading, equation, premise and dependency-word page
numbers are copied into the route register as **unverified retrieval leads**.
The current lead coverage is 7,546 sources with method-page candidates, 5,232
with equation-page candidates, 11,428 with premise-page candidates and 2,001
with a dependency-word candidate from the GeoLean lexicon.
They do not establish eligibility, the actual physical route, a source-bound
assumption or a proof. Original PDF pages still require visual inspection.
When a topic label yields multiple routes, they are **alternatives** pending
source review; they are not simultaneous physical requirements. The 10
source-checked mixed routes identify jointly used components, still without
asserting that their dependencies are discharged.
Source-checked method nodes are attached separately: for example, the Thetis
paper adds hydrostatic and finite-element obligations, while the grain-shape
paper adds a sediment-transport closure and does not inherit a finite-volume
solver merely from its subfield.
Each paper row carries candidate fundamental laws, continuum balances and
paper-assumption types obtained from the route closure, plus the complete
candidate shared-dependency ID list for joining to each catalog obligation.
For an alternative
route set, these lists are a union of possibilities, not a conjunction of
proved requirements. The original PDF and source-theory receipt hashes are
retained for the 10 source-checked cases.

The [catalog](../provenance/earth-challenge/proof_relationship_catalog.json)
has 49 non-route dependency types (39 shared physics/mathematics/method types
and 10 source-bound assumption types) and 17 geoscience route types. Its edges point
from a claim to a required prerequisite. GeoLean's
[`DependencyRelations.lean`](../lean/GeoLean/Proof/DependencyRelations.lean)
formalizes transitive reachability and proves that one missing reachable
prerequisite prevents a claim from being ready. The catalog does not assert
that a linked Lean module proves the entire node: `SCOPED_LEAN_SUBCLAIM` and
`SHARED_BRIDGE_PARTIAL` identify reusable results with explicit premises.
Every shared type has an `open_obligation` describing the next missing link.
`SOURCE_BINDING_REQUIRED` marks a paper assumption that needs a page-anchored
value or law; `SOURCE_ROUTE_REVIEW_REQUIRED` marks a route awaiting original
source review. Neither state is counted as a missing Lean theorem.
The generated
[`EarthChallengeDependencyCatalog.lean`](../lean/GeoLean/Proof/EarthChallengeDependencyCatalog.lean)
contains every shared and route node and its direct edges. Lean checks a
strictly decreasing dependency rank and proves the graph has no cycles.
The snapshot counts potential reuse of each shared node. For example,
`BALANCE_CLASSICAL_MASS` appears in 52,956 candidate route closures, while
five source-checked partial routes currently reach it. The first count
is a scheduling estimate based mostly on topic labels; the second is a
source-informed dependency count, not a completed proof count.
The [duplicate DOI-family roster](../provenance/earth-challenge/duplicate_doi_families.json)
contains 64 families spanning 129 records; 15 families have differing
candidate routes. These records share a paper-family review queue, but no
version equivalence or shared proof is assumed from the DOI alone.
Actual payload hashes establish 24 identical original-PDF byte groups across
22 families; six of those families still have conflicting candidate routes.
This permits reuse of the exact PDF review while leaving manuscript,
supplement and scientific version equivalence unresolved.
The [cross-DOI title queue](../provenance/earth-challenge/cross_doi_title_candidates.json)
adds 166 normalized-title collision groups spanning 337 records. Seven groups
contain 15 records linked by seven rehashed, identical original-PDF payloads;
these share an exact document version despite differing DOI-family keys.
The other 159 title-only groups remain unresolved, including serial papers
whose metadata omit distinguishing subtitles. The per-source register retains
the original DOI-family key, the candidate title fingerprint, any verified
exact-PDF version hash and the evidence level separately. A title match alone
never merges families or admits a proof.

## Proof graph

```text
paper claim and exact source version
  ├─ paper equation, units, reported regime and numerical target
  ├─ domain geometry and material composition
  ├─ constitutive and empirical laws
  ├─ initial and boundary data
  ├─ coupling, observation operator and regime limits
  └─ model approximation and numerical method
       └─ continuum mass / momentum / energy / species / charge balances
            └─ applicable local conservation law or field equation
                 └─ optional deeper limit from quantum, Maxwell,
                    thermodynamics, relativity or Standard Model laws
```

The graph records **both** a fundamental-to-continuum link and a
continuum-to-paper link. A physical law does not fix a constitutive law, a
material distribution, geometry, boundary forcing, an empirical coefficient,
or an observation. Each of those is an explicit paper-specific premise with
its own source anchor and admissible range. For example, the LARMIP-2 ice
response kernel is not determined by conservation alone; the paper supplies
it from ice-sheet simulations.
`STARTING_PHYSICS_LAW_ASSUMED` means a conservation field equation is an
explicit hypothesis in a paper theorem; it adds no Lean axiom and does not
claim a derivation from the complete Standard Model. Deeper physical limits
are separate graph edges when the scientific claim requires them.

## Shared dependencies to build and reuse

| Dependency family | Starting law and bridge | Existing GeoLean scope | Work to close the reusable link |
| --- | --- | --- | --- |
| Local field law to cell balance | One-dimensional local storage + flux derivative = source → oriented interval balance and cancellation of an internal interface flux | `LocalFieldToCellBalance` proves the interval integral from the fundamental theorem of calculus, adjacent-cell flux cancellation, and the source-free closed-cell corollary; all hypotheses are explicit | Connect to unit-aware fields, moving domains, interfaces and the chosen flux discretization. A paper still has to establish its physical local law and domain conditions. |
| Local field law to rectangular box balance | Local storage + divergence of a flux = source → sum of outward face-flux integrals in any positive finite dimension | `LocalFieldToBoxBalance` proves this bridge using Mathlib's divergence theorem, with explicit bounds, regularity, integrability and local-law hypotheses; it applies to a 3-D box by taking `n = 2` | Extend to curved and moving domains, discontinuous material interfaces, distributional/weak laws and actual solver fluxes. Source-specific roots and constitutive closures remain open. |
| Moving upper-limit differentiation | Parameter-dependent integrand and differentiable upper surface → integral derivative equals the fixed-limit parameter integral plus the boundary value times surface derivative | `MovingUpperLimit` proves the dominated one-horizontal-slice result; `ThetisHydrostaticPressure` composes it with source Eqs. (2)–(3) | Bind source regularity witnesses; extend to two moving boundaries, curved domains, interfaces and weak fields. |
| Time-dependent field to inventory derivative | Time derivative of density under a fixed-box integral plus local box law → `dM/dt + outward flux = integrated source` | `TimeDependentBoxBalance` proves differentiation under the integral from local domination and integrability hypotheses, then composes it with `BoxLaw.exact_balance` | Prove Reynolds transport for moving domains and weak-field variants; bind the paper's density regularity, time scale and material law. |
| Fixed-box mass inventory | Local `∂tρ + div(ρu) = s` → total-mass derivative plus outward mass flux equals integrated source | `MassContinuityBox` proves this in any positive finite dimension under explicit spatial and temporal regularity; it includes the 3-D case | Bind each paper's density, velocity, source, composition and regime; extend to moving and discontinuous domains. |
| Reaction-network species invariant | Paper-supplied stoichiometric coefficients and conserved elemental or mass weights → reaction sources cancel in the weighted local species balance | `SpeciesReactionInvariant` proves both finite-network cancellation and the local storage/divergence identity, with external sources retained | Bind each paper's species, reaction network, units, transport law, domain, boundary fluxes and any unmodeled phase transfer. |

| Exact balance to numerical residual | Exact control-volume balance plus separate storage, flux and source approximation errors → a bound on the computed conservation residual | `ContinuousToNumericalResidual` proves the sum-of-errors bound and composes it with a validated `BoxLaw`; all three tolerances remain hypotheses | Connect each tolerance to consistency, quadrature, solver, roundoff and observation estimates for the paper's algorithm and domain. |
| Time-dependent field to numerical residual | Local field law plus dominated time derivative, exact box balance and numerical error estimates → bounded computed inventory residual | `TimeDependentBoxResidual` composes the proved field-to-inventory chain with the numerical error theorem | Supply paper-specific initial/boundary data and independently justified rate, flux and source tolerances; extend beyond fixed boxes. |
| Classical continuum limit | Quantum, relativity and Standard Model laws → coarse-grained matter and momentum balances where that deeper bridge is claimed | Two-state Schrödinger norm, 1+1 Lorentz interval and separate balance lemmas only | Define the adopted species, no-transmutation regime, frame and scale separation. Most paper routes start from an explicitly stated local conservation law instead of claiming a full Standard Model limit. Full Standard Model formalization is absent. |
| Electromagnetism | Maxwell equations → charge continuity, quasistatic and potential-field limits | `MaxwellContinuumCharge` derives continuous 3-D local charge continuity and a fixed-box balance from differentiated Ampère–Maxwell, Gauss and mixed-derivative regularity; discrete charge-continuity and scoped magnetostatic/SimPEG results remain separate | Bind actual fields and derivative interchange; prove field-to-weak/discrete correspondence, boundary/interface laws, displacement-current error and conductivity/permeability assumptions. |
| Thermodynamics | First and second laws → heat and entropy balance | `SpatialEntropyBalance` proves an exact fixed-box entropy ledger and inequality from a local balance with nonnegative production; two-compartment and coupled-energy subclaims remain separate | Bind actual entropy/energy fields, equation of state, heat capacity, Fourier/radiative closure, interfaces and phase change. |
| Solid mechanics and seismology | Momentum/energy → elasticity and wave equations | `LinearElasticWave` proves the 1-D constant-modulus wave equation. `IsotropicElasticDisplacement` proves the 3-D constant-coefficient small-strain stress-divergence identity and its local momentum reduction under explicit mixed-derivative symmetry; isotropic wave speed and acoustic reflection remain separate subclaims | Connect to differentiable displacement and stress fields; bind heterogeneous coefficients, interfaces, attenuation, anisotropy, source model and numerical error. |
| Fluids, ocean and atmosphere | Mass/momentum/energy → hydrostatic, shallow-water, primitive-equation and turbulence regimes | Scattered hydrostatic, shallow-water and finite-volume results | State nondimensional regimes and bound omitted terms; add free surface, rotation, salinity, thermodynamics, turbulence and data assimilation interfaces. |
| Ice, land and geodynamics | Conservation and stress balance → Stokes, SSA/SIA and moving boundaries | LARMIP-2 ÚA mass and scaled-momentum partial proofs | Complete multivariate Leibniz calculus, Glen/Weertman assumptions, grounding-line and calving conditions, geometry, initial state and all 16 model-specific reductions. |
| Porous flow and surface processes | Mass/momentum/species → Darcy, erosion and sediment transport | Darcy travel, finite-volume mass and grain-shape transport subclaims | Bind permeability, multiphase interfaces, sediment closures, entrainment thresholds and moving domain/error regimes. |
| Geochemistry, soils and ecology | Element/species/energy balance → reaction, weathering, biological and ecological models | Reaction/CO₂, carbon and weathering subclaims | Separate stoichiometric conservation from kinetic/equilibrium/biotic closure; bind composition, sites, ecological process laws and observations. |
| Chronology and paleontology | Nuclear/chemical processes and observation → dating and historical reconstruction | Source and statistical observation modules, no full physics-to-chronology chain | Define decay and preservation assumptions, clock calibration, measurement support, shared uncertainty and identification limits. |
| Numerical and statistical methods | Continuous claim → discretization, solver, stochastic or observational output | Scoped finite-volume/FEM, solver, time evolution and risk results | Prove consistency, stability, convergence, roundoff, uncertainty and dependence for each adopted algorithm and regime. |

The existing modules in each row are pointers to **conditional** results. The
catalog validates that every pointer exists; it does not upgrade those
results to foundational proofs.
The reaction-network module's Lean output and standard-axiom audit are retained
in the external corpus at `proof_evidence/shared/species_reaction_invariant.json`.
This is a shared conditional proof receipt, not a paper proof or certificate.
The 3-D isotropic elastic identity has the same type of receipt at
`proof_evidence/shared/isotropic_elastic_displacement.json`. OpenSWPC's exact
Eq. (5) elastic-plus-attenuation decomposition has a separate source-bound
addendum and Lean output in its external reference package.
The 3-D Maxwell charge-continuity and fixed-box proof has a shared receipt at
`proof_evidence/shared/maxwell_continuum_charge.json`; it does not bind any
paper's electromagnetic material law or boundary conditions.
The spatial entropy ledger and inequality have a shared receipt at
`proof_evidence/shared/spatial_entropy_balance.json`; they retain the
material production and flux closure as source-specific obligations.

## Paper-by-paper work order

1. **Resolve the paper family.** Bind DOI/version, original PDF checksum,
   supplement, code revision, shared site/data/event identifiers and Earth
   Challenge ownership. Resolve duplicate records before training/test splits.
2. **Extract the actual claim.** OCR and visually check every theory equation,
   variable, unit, assumption, algorithm, initial/boundary condition and
   reported regime against a page/equation anchor. Record equations omitted
   or explicitly rejected by the paper.
3. **Instantiate the graph.** Select only physics roots actually used. Attach
   source-checked domain, composition, constitutive law, initial/boundary
   state, coupling, scale regime, observation operator and numerical method.
   Topic labels may propose a route but cannot discharge any premise.
4. **Prove shared bridges once.** Work bottom-up: starting law → continuum
   balance → stated approximation → discretization and error. A theorem must
   expose every physical and mathematical premise in its Lean statement.
   Reuse that theorem across paper families rather than re-proving it under
   different names.
5. **Close one paper claim at a time.** Prove the paper's exact mathematics
   from its source-stated assumptions and the shared bridges. Check Lean
   kernel compilation and axiom inventory; forbid `sorry` and unreviewed
   axioms. Keep empirical parameters as documented assumptions with source
   evidence, not as theorems inferred from conservation.
6. **Connect computation and validation.** Prove or check the implemented
   operator, numerical residual and error bound, then compare published
   targets with independent results. Full SciCert admission remains separate
   and must use the required observations and authorization.

## Queue and promotion gates

| Milestone | Work package | Exit evidence |
| --- | --- | --- |
| G0 — indexed | Every source has an ID, family, current routing basis and resumable next action. | Deterministic 93,975-row register, SHA-bound source snapshots and Lean acyclic catalog. **Achieved for the planning index.** |
| G1 — source routed | Review the 670 unrouted records, the 15 conflicting DOI families, and the candidate routes for 13,461 verified PDFs; screen experimental eligibility. | Original page anchors and a single or explicitly coupled physics route per eligible paper; family/version reconciliation. |
| G2 — shared foundations | Prove each reused law-to-balance, approximation and numerical bridge under named conditions. Prioritize high-reuse mass, energy, momentum, constitutive and observation nodes. | Kernel-checked Lean modules, no `sorry`, standard axiom inventory, source and regime bounds. |
| G3 — paper assumptions | Extract each eligible paper's domain, composition, closure, initial/boundary data, coupling, scales and observational assumptions. | Source PDF hash plus page/equation anchors and typed, unit-checked premise bindings for at least 10,000 eligible papers. |
| G4 — complete paper theory | Compose shared bridges with every source-stated premise for each paper family. | A complete Lean theorem for the exact mathematical claim; no unresolved reachable prerequisite. Target: more than 10,000 distinct paper families. |
| G5 — scientific execution | Reproduce or independently implement algorithms and bind numerical and observational checks. | Full SciCert gate outcomes, discrepancy logs, compute and human-assistance records. |

G0 is an index. G1–G5 remain work, and no paper currently satisfies G4 or G5.

Start with the 10 source-checked partial cases to unify the shared laws, then
the 3,198 reviewed records and the 13,461 verified PDFs. Screen these for
eligible scientific workflows before selecting the 10,000-paper target; a
verified PDF or topic label alone does not establish eligibility. Preserve
all 93,975 records in the resumable register, including background,
insufficient-access and duplicate sources.

A source moves from `TOPIC_LABEL_CANDIDATE_ONLY` to `SOURCE_ROUTED` only after
the original method and assumptions are checked. It moves to
`COMPLETE_THEORY_PROOF` only when every reachable dependency for its exact
claim is discharged by a kernel-checked theorem or a source-bound paper
assumption, with unit, domain, regime and version correspondence established.
It moves to `FULL_CERTIFICATE` only through SciCert's independent numerical,
observational and acceptance gates. Missing data and discrepant source
versions remain visible blockers.

Regenerate and audit this graph with:

```sh
python3 tools/build_earth_challenge_proof_dependencies.py
python3 tools/build_earth_challenge_proof_dependencies.py --check
lake build GeoLean.Proof.DependencyRelations GeoLean.Proof.EarthChallengeDependencyCatalog GeoLean
```
