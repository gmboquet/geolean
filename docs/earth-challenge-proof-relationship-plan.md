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
The Úa Compendium v2019b page-17 addendum proves Eqs. (1.13)–(1.16) for
vertically varying horizontal flux using the shared two-moving-boundary
Leibniz theorem; it does not assume depth-uniform velocity or establish the
regularity of a LARMIP-2 run. PICO's page-13 addendum composes the exact
A6–A7 salinity drop with an A8 bound: the approximation error is nonnegative
and at most an explicit `errorBound` times the exact drop. No source-run value
of that bound has been validated, and the printed A1 sign discrepancy remains
visible. SimPEG's page-13 addenda prove conditional uniqueness for the same
inhomogeneous discrete reduced Eq. (13), then instantiate both mass operators
as positive real diagonal maps. Adjointness, nonzero purely imaginary frequency,
positive weights and both reduced equations remain explicit premises. Concrete
mesh operators, material calibration, existence and solver convergence remain
open.
The snapshot counts original-page workflow reviews. They include bounded workflows
for the planetary ionospheric storm
index, Lloyd et al.'s storm discharge–concentration hysteresis indices, the
Clark and Lane FUSE water-balance and peak-benchmark studies, Krause's
hydrograph-score sensitivity experiments, Melsen's historical score comparison,
Stephenson's categorical tornado-forecast verification,
Scheuerer–Hamill variogram verification and Pic et al.'s multivariate proper scores,
Forbes–Butler outgassing recoil, Robeson–Willmott paired-error attribution,
Gupta et al.'s runoff-efficiency
decomposition, Air2Water, variable-parameter
Muskingum–Cunge routing, high-curvature river migration, soil porosity and
phosphorus-saturation indices, MOM6
COBALT subcycling, soil-mass carbon-stock correction, deep-soil carbon and water
inventories, geomagnetic-storm intensity, radial-diffusion empirical lifetimes,
guava/Congo-red adsorption kinetics, four forecast-efficiency studies, Yangtze
water and sediment discharge, two marine-heatwave studies, dual-site methane
adsorption, phosphate adsorption-isotherm fitting and detrital age-distribution
comparison, separately from the ten
primary source-checked routes. All
14 Yangtze paper pages and its 23 numbered equations were reviewed; eligibility
is limited to bounded algebraic and statistical storage and sediment-budget
workflows. Counterfactual natural/anthropogenic attribution remains blocked on
supplementary tables, original inputs, unrounded fits, discrepancy resolution
and independent replay. For the rounded reservoir Eq. (1), 18 theorems prove
positivity, monotonicity, endpoint bounds, the derivative, signed storage change
and both positive-domain level–storage inverse identities, retaining the
135–175 m fit regime. Eighteen further theorems prove the second derivative,
derivative monotonicity and strict convexity on positive levels and on that
source regime. Bathymetry, unrounded fits, observations and attribution are not
inferred from those algebraic and calculus consequences. Fifteen further
theorems prove the rounded Datong network composition, direct water–sediment
substitutions, positive-domain empirical-map properties and the Dongting
ungauged/deposition/outflow budget algebra for Eqs. (2)–(21). Sixteen additional
theorems prove strict and non-strict monotonicity of the positive-domain sediment
maps. The printed coefficients and area-ratio closure are explicit premises;
regression confidence, stationarity, Eqs. (22)–(23), source-discrepancy
resolution, nonnegative deposition and numerical or causal replay remain open.
Air2Water Eqs. (1)–(7), both positive depth branches and the exact nonzero
turnover residual `exp(-T_r/p8)` are proved. Ten further theorems give the exact
frozen-coefficient solution, interval uniqueness and stable-regime convergence
when the complete forcing and normalized depth are held constant and
`delta > 0`, `p5 < p4`. Five further theorems bound the direct Eq. (7) branch
in `(0,1]`, prove strictness above turnover, and bracket the illustrative
`Tr = 4`, `p8 = 1/2` residual strictly between `1/10000` and `1/1000`; no
inverse-branch upper bound or exact turnover continuity is inferred. This is
not a global solution of the full nonlinear Eq. (6)–Eq. (7) system with
state-dependent depth. The frozen-coefficient error, Appendix closure bounds,
full-system Euler residual and convergence, phase-unit discrepancy, calibration
and observation replay remain open. A 19-node dependency audit leaves partial
balances and bridges plus seven source inputs undischarged, so Air2Water is not
complete-theory eligible. The recovered
original soil supplementary DOCX confirms SOM as a dry-solid mass fraction and
conservative additive constituent volumes, with detailed S1–S16 derivations in
Section 3.0 despite the main text's imprecise Section 2.0 pointer.
`SoilConservativeMixing` proves main Eqs. (1)–(2), supplementary S14 and the
shared harmonic-density identity from explicit mass conservation, additive bulk
and solid volumes, positive endmember densities and nonzero denominators. Soil
Eqs. (4)–(7) are proved from explicit imported packing and GF-modified mixing
premises. `SoilEquationEightDiscrepancy` proves that direct substitution
requires a sum in the final mineral packing bracket, while printed Eq. (8)
contains a product; at `SOM = 0`, unit densities and coordination numbers, and
both geometric factors `sqrt 3 > 1`, the printed and direct forms are `1 / 6`
and `1 / 7`, respectively. The printed equation and its dependent coordination-
number inversion therefore remain blocked rather than silently corrected.
For soil-mass correction, Eqs. (1)–(3), exact Scenario 1 arithmetic and explicit
rounding bounds are proved; Eq. (4) has surface, endpoint, monotonicity and
asymptote theorems with its inverse-length decay rate kept distinct from the van
Bemmelen factor. Printed Eqs. (6)–(7), conflicting profile descriptions and
Scenario 2 replay remain on source-discrepancy and missing-code holds.

The deep-soil restoration review inspected all 11 publisher-version pages and
resolved one DOI/title/PDF family at register line 76,619. Its eligible scope
is limited to conditional bulk-density correction, carbon and water inventory
unit algebra, finite-sum signed water differences, and total-carbon/nonzero-
denominator ratio arithmetic. Eq. (4) remains forestry-minus-farmland `A−F`;
any positive `F−A` depletion convention must be separately named. All 12
Table 2 whole-profile values differ from their four displayed sublayer sums,
the prose water losses are approximately ten times the displayed differences
and conflict with Eq. (4)'s sign, and one PO and one AO profile terminate at
17.6 m and 15.4 m without a stated aggregation or extrapolation rule. The AO
SIC/SOC ratio and discussion averages are not recovered from displayed means.
`DeepSoilRestorationInventory` formally preserves Eqs. (1)–(4), their
nonzero-denominator and physical-sign branches, finite-sum difference and ratio
algebra, and all displayed Table 2, water-sign/scale and AO-ratio discrepancy
checks. Raw profiles, SPSS settings, regression details and the referenced
supplement are missing, so numerical and statistical replay and the
water–carbon interpretation remain blocked. No mass conservation, composition,
or domain-geometry dependency is discharged by this review.

The high-curvature river-meandering review inspected all four pages of the
preserved publisher ahead-of-issue layout and resolved one DOI/title/PDF family
at register line 67,515; the distinct preprint has no register match and the
final paginated version was not byte-verified. Eligibility is restricted to the
empirical local-curvature closure, exponential upstream kernel and decay scale,
and normalized semi-infinite convolution with explicit nonzero-radius,
positive-decay, integrability and denominator premises. The source weights
`Omega = -1` and `Gamma = 2.5` are retained. Fifteen theorems and five
definitions prove the signed nominal-migration algebra, positive decaying-kernel
branch, exact semi-infinite kernel area `1 / alpha`, normalized-convolution
reduction, constant-input result `R1 = 1.5 * c`, and zero-input reduction with
explicit Bochner-integrability and denominator premises. Finite-centerline
truncation and quadrature, curvature estimation, calibration objectives, raw
paired samples, statistics, the supplement and notebooks remain blockers. The
kinematic closure does not discharge fluid momentum, sediment conservation or
morphodynamics.

The phosphorus-saturation review inspected all four original pages and resolved
one published DOI/title/PDF family at register line 34,169. Its eligible scope
is limited to the Eq. (1) molar oxalate-extractable DPS ratio with nonzero
denominator, the `alpha = 1` reduction `DPS_OX = 100 PSR_OX`, and Eq. (2)'s
threshold-minus-soil sign branches and strict decrease for positive `[Fe+Al]`.
The printed `31 mg kg^-1` factor is retained without inferring Eq. (2)'s
unstated `[Fe+Al]` unit or conversion basis. `SoilPhosphorusSaturation` proves
those ratio, nonnegative-branch, sign and strict-monotonicity routes with three
definitions and seven theorems. Extractant-specific `alpha`
conventions, Table 1 and Figure 1 replay, sorption isotherms, raw observations,
uncertainty, transport and universal environmental-risk claims remain blockers.
These operational index identities do not discharge a complete paper theory,
sampling workflow or coupled reactive-transport model.

The planetary ionospheric storm-index review inspected all four original pages
and resolved one published DOI/title/PDF family at register line 43,610. The
eligible component scope covers positive decimal-log TEC ratios, both signed
latitudinal-span branches, Eq. (2)'s exact weighted-average expression,
conditional threshold and peak-duration power algebra, and normalized-phase
affine trends. External solar-zenith normalization, numerical DTEC-to-W
thresholds, raw IONEX maps and event series, implementation conventions,
`0.1 Phi` bin counts, fitting weights, residuals and uncertainty remain explicit
blockers. Published figures, event counts, superstorms, `Power = 1534 p.u.` and
Table 1 coefficients are not independently reproduced; the operational index
algebra is not a complete ionospheric physical theory.

The Lloyd et al. storm-hysteresis review inspected all eight pages of the
byte-identical publisher version and resolved one DOI/title/PDF family at
register line 54,742. `StormHysteresisIndex` preserves Eqs. (1)–(5), including
Eq. (2)'s nested reciprocal, and proves min–max endpoints and range, additive
and nonzero common-scale invariance, normalized-difference expansion, signs,
limb-swap antisymmetry, and the `[-1,1]` bound under explicit range and positive
branch premises. The bound does not apply to the Lawler ratio indices. Exact
pair selection, missing-pair behavior, raw 15-minute series, 100 uncertainty
resamples, statistical test inputs and settings, Table 1 and Figures 2/4 remain
blockers; the empirical index does not prove transport mechanisms or zero loop
area from a zero average.

The geomagnetic-storm Eqs. (1)–(3) are proved as a finite-time integral balance
under explicit derivative and integrability premises, and Eqs. (4)–(7) are
proved as pressure-correction algebra with nonnegative endpoint pressures.
Eq. (8) branch values, negativity, threshold continuity and strict
positive-pressure monotonicity are proved under explicit positive-pressure and
positive-event-specific `gamma` premises; its dynamic-pressure derivative and
strict antitonicity are also proved. The three signed residual reconstruction
identities are proved without choosing a relative-error convention. The same
empirical closure is strictly antitone in electric field above threshold, zero
exactly at and below threshold, and non-strictly antitone over the full real
domain. Table 1's 30 printed OM and Burton residual cells are checked against
exact displayed-value arithmetic and explicit decimal-rounding intervals: 26
satisfy the intervals and four are proved discrepant, without altering the
source cells. Unprinted Burton/OM and decay closures, exact event data and
quadrature, same-event calibration, and printed metric discrepancies block
complete replay and predictive claims.

The radial-diffusion review inspected all five original pages. Eleven theorems
and two definitions formalize Eq. (3)'s empirical diffusion coefficient and the
outside-plasmapause lifetime `τ = 3/Kp` days: positivity, source-range
monotonicity, endpoint values and lifetime bounds are proved for `1 ≤ Kp ≤ 6`.
The dipole-to-`L*` reduction, initial profile, numerical method and CRRES
observations remain source-linked blockers; no Fokker–Planck solution or
observational validation is claimed.

The guava/Congo-red review inspected all thirteen original pages. Fifteen
theorems and four definitions prove the batch and isotherm algebra and exact
constant-coefficient pseudo-first- and pseudo-second-order kinetic solutions,
with initial values, derivatives, positive branches and nonzero denominators
made explicit. Fourteen further theorems prove Freundlich parameter recovery,
Arrhenius exponentiation, exact equilibrium residuals, monotone approach on
both pseudo-first-order initial-value branches, pseudo-second-order positivity
and below-equilibrium bounds, and both infinite-time equilibrium limits. Raw
fitting data and Excel controls, D–R notation and kinetic units, and the Table
10 thermodynamic discrepancies remain unresolved. The exact solutions and their
consequences are conditional model results, not mechanism identification,
finite-time experimental equilibration, numerical-fit reproduction or a
complete-paper proof.

The phosphate-isotherm review inspected all nine publisher-version pages and
resolved one DOI/title/PDF family at register line 22,874. It inventories six
numbered equations and all six Table 2 linear forms for batch depletion,
Langmuir, Freundlich and Dubinin–Radushkevich closures, together with the
source-defined Eq. (6) fit ratio. Eleven theorems and five definitions prove
the Eq. (1) batch balance, all four Langmuir linearizations and type-I parameter
recovery, the positive-domain Freundlich and D–R logarithmic transforms and
parameter recovery, and the positive D–R logarithm argument. `Ce/Cref` and
`R_kJ = R_J/1000` are explicit formalization conventions, not attributed to the
article. Eight further theorems and five definitions prove nonnegative finite
regression and residual sums, `0 ≤ r² ≤ 1` for nonzero total denominator, and
`r² = 1` for perfect prediction with positive observed variation. Predictions,
observations and their mean are separate Lean inputs; this explicit
disambiguation does not turn the printed ratio into squared Pearson correlation.
Thirteen exact-rational theorems check all eight displayed Table 5 differences
and the four six-row Table 1 maxima, without asserting a general `D^a` formula
or exact unrounded data. Exact per-run masses, replicates, pH, optimizer and
standard-error controls, D–R reference-concentration and J/kJ conventions, and
Eq. (6)'s overloaded model-value notation remain visible. Tables 3–5 and
Figures 1–2 are published targets, not reproduced fitting results.

The Muskingum–Cunge review inspected all 15 article pages and the mandatory
one-page corrigendum, which replaces the Eq. (52) `C1` numerator time indices.
Both PDFs and every article/corrigendum page image are hash-validated during
graph generation, and the corrigendum identity is exported in the source record.
It records 83 operative numbered-equation entries plus the superseded original
Eq. (52). Bounded routes cover the centered product identity, telescoping mass
balance, corrected-coefficient residual and steady-storage correction. Corrected
variable-time coefficients do not generally sum to one, so mass conservation
must use the telescoping storage balance rather than a unit-coefficient claim.
Seven Lean theorems now prove the centered product-difference identity and its
inflow/outflow instantiations, one-step storage–flux balances from either the
divided Eq. (30) or multiplied Eq. (32), and exact finite-horizon telescoping.
Fifteen further theorems prove the explicit Eq. (34) update, the corrected
Eq. (52) balance and its exact equivalence after Eq. (38) substitution, the
coefficient sum and residual—including its vanishing exactly at constant
Courant number—and the steady-storage corrections in Eqs. (39)–(44). Two
composition theorems then derive the corrected one-step and finite-horizon
storage–flux balances. Finite-horizon telescoping requires a shared nonzero
`dt`: Eq. (38) otherwise changes the shared-boundary storage between adjacent
intervals. The divided route requires every time step to be nonzero; both
routes exclude characteristic two. They assume the source's discrete
continuity relation and do not infer conservation from a unit coefficient sum.
The unspecified initial state and Newton controls, external pressure-term
details, unavailable MIKE11 replay assets and Manning-`n` unit discrepancy
remain open; no continuous-PDE accuracy, stability, numerical replay or
complete-paper proof is claimed.

The dual-site adsorption review inspected all 17 publisher-version pages and all
25 numbered equations. Independent differentiation shows that printed Eq. (22)
follows from Eqs. (5)–(7), whereas the preferred Eq. (21) has the wrong sign and
an invalid product-of-sums numerator. Eqs. (17) and (19) are not a general
two-parameter chain rule, and positive fitted energies in Eq. (7) imply coverage
increasing with temperature at fixed pressure, contrary to the narrative.
Eq. (23) additionally requires a positive constant isosteric-heat definition,
and the Gibbs factor requires positive pressure or a proved limit. Raw data,
optimizer code/configuration, Tables 3–4, Figures 2–8, RMSE, extrapolation and
broad thermodynamic conclusions remain unverified; this review is not a complete
paper proof. Twenty theorems now prove coverage nonnegativity and strict upper
bound, zero-pressure value, strict pressure monotonicity, the positive pressure
derivative and the infinite-pressure limit, plus empirical-density positivity,
strict monotonicity and the explicit zero-pressure Gibbs-domain exclusion. The
infinite-pressure limit is not empirical extrapolation, and no excess-adsorption
monotonicity is inferred. Thirteen further theorems prove the fixed-loading
multivariable chain rule, the Arrhenius derivative and the printed Eq. (22)
identity under an explicitly supplied differentiable fixed-loading path and
nonzero pressure partial. Exact rational counterexamples give Eq. (21) = 3 and
Eq. (22) = -1 at one parameter point, and also refute merely sign-correcting
Eq. (21). No implicit-path existence theorem or numerical replay is claimed.
Four further theorems prove the exact Arrhenius exponent and affinity limits at
infinite temperature and at zero temperature from the right, with positive
parameter hypotheses and no empirical extrapolation. Ten temperature-direction
theorems and two audited definitions prove positive actual derivatives and
strictly increasing normalized coverage on positive temperatures at fixed
positive pressure, including both site-weight endpoints. This sharpens the
conflict with the decreasing-adsorption narrative; it does not prove decreasing
physical adsorption, an absolute-loading amount, or excess-adsorption
monotonicity. Thirteen thermodynamic theorems prove Eqs. (11)–(16) under explicit heat-sign,
molar-volume and gas closures, the conditional integrated Eq. (23) for one
positive constant isosteric heat, and Eq. (25) away from a stationary excess
pressure slice. Separate molar- and mass-density types prevent convention
confusion. At a local excess maximum with nonzero temperature partial, Lean
proves that no differentiable fixed-excess pressure path exists and that the
totalized formal quotient cannot represent the singularity; no sign change
across the maximum or unconditional Eq. (23) is claimed.

The graphene-oxide drug-and-dye adsorption review inspected all ten article
pages, all three supplement pages and all 22 numbered equations. Its 31 Lean
declarations (eight definitions and 23 theorems) prove the removal and batch
mass balances, unit-exponent reductions of the displayed isotherms to Langmuir,
the exact pseudo-second-order solution and parameter recovery, Elovich logarithm
and coefficient identities, the printed Eq. (18), conditional natural-log van’t
Hoff algebra, and exact displayed-decimal Table 3, R² and ANOVA diagnostics.
The checked Table 3 residuals include -0.2573 for ENF and -2.3539 for RhB. The
proof does not silently repair discrepancies in Eq. (15), Eq. (18), Eq. (22),
kinetic `q_e`, logarithm conversion, R², Table 3 or ANOVA. Raw observations,
numerical fitting, optimizer configuration, chemometric replay and the proposed
adsorption mechanism remain open; these conditional scalar identities and
arithmetic diagnostics are not a complete-paper theory.

The Hu–Si multiple-wavelet-coherence review inspected all nine version-of-record
pages and all five numbered equations. Thirty declarations (16 shared and 14
source-specific) transcribe Eqs. (1)–(5), prove nonnegativity and the `[0,1]`
coherence bound under explicit positive-definite predictor, positive response
power and joint spectral positivity hypotheses, prove the exact one-predictor
reduction and bivariate Cauchy–Schwarz bounds, and preserve the printed scalar
`arctan(Im/Re)` phase. Exact examples `-1 + I` and `1 - I` prove that this phase
convention is not injective; no `atan2` or quadrant repair is substituted. The
unrecovered supplement MATLAB code/manual and data, missing settings and random
seeds, application-specific spectral premises, Monte Carlo significance and
observational replay remain open. This is conditional spectral algebra, not a
complete-paper, numerical-replay or physical-process theory.

Four further sources have source-backed ineligibility receipts: the Parkfield
catalog page, IUCN announcement and a special-issue editorial lack standalone
scientific workflows, while the Tristan source lacks a source-bounded
mathematical theory despite its observational workflow.
There are **two** distinct paper families with verified complete Lean proofs of
their mathematical theories. Both proofs concern statistical observables.
The [physics review](earth_core_physics_foundations.md) traces all 93,975
registered source routes and records zero verified whole-paper conclusions
from basic physics alone. Robeson and Willmott's `paper_theory` discharges
Eqs. (1)–(17) for the finite paired-record metrics,
intercept-bearing least-squares fit, MSE partition, bias and slope relations,
zero-denominator convention, and exact three-component MAE allocation. The
published Table 1 discrepancy and the supplement's zero-denominator failures
remain visible as numerical validation findings. Knoben, Freer and Woods's
`paper_theory` discharges Eqs. (1)–(6), the skill-score mapping, Eq. (A1) and
the analytic benchmark comparisons. Its proof also checks the discrepancy in
the published weighted example. Both families are at G4. Their independent
scientific validation remains open. The [route register](../provenance/earth-challenge/paper_routes.jsonl.gz)
records separately the source workflow review, candidate or source-checked
dependencies, conditional proof evidence and open issues. Staged registrations
with evidence still missing list the unresolved paths in the register or catalog
until the evidence passes the same hash and theorem checks as other receipts.
The snapshot lists each count. The initial source-backed exclusions are the Parkfield GEOS
catalog page and the IUCN second-edition announcement. The original HTML
snapshots, versions and reasons remain available through their exclusion
receipts. The Tristan hotspot review inspected all ten article and four
supplementary pages and resolved one publisher-version DOI family. It records
an observational geochemistry workflow but no source-complete bounded
mathematical theory: the article and supplement omit the mixing, ingrowth,
melting and plume-dynamics equations and algorithms needed for formalization.
That precise limitation is registered as `INELIGIBLE_NO_SOURCE_BOUNDED_MATHEMATICAL_THEORY`,
not as a claim that no observational scientific workflow exists. Its trivial
speed-unit conversion is not admitted as a paper-theory route.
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
lists shared physics, mathematics and method dependencies, source-bound
assumption types and geoscience route types. Its edges point from a claim to
a required prerequisite. GeoLean's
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
[`DependencyClosure.lean`](../lean/GeoLean/Proof/DependencyClosure.lean)
checks a finite cover against each outgoing edge and an audited-evidence
predicate. An accepted cover implies readiness of the root and every
reachable prerequisite. The catalog exports that implication for its own
edges. Source-specific obligation sets and evidence still have to be bound
before any family can count as complete.
The register builder can now verify a completion review pinned by SHA-256.
The review binds a named version, original pages, the claim inventory and
each typed binder to the source. The verifier compares the recorded
discharges with the exact route closure, builds the GeoLean aggregate,
and reads each theorem's statement, binders, proof references and axiom
inventory from the live Lean environment. The record stores the verified
theorem and review hashes and groups completed sources by their reconciled
family. Scientific correspondence still requires original-page review.
Store the reviewed JSON with the external source and register its path and
digest in `COMPLETE_THEORY_REVIEWS`. The review also pins the source hashes
of the import closure of the project proof modules. A model definition can
change even if the name in a theorem statement stays the same.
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
| Moving upper-limit differentiation | Parameter-dependent integrand and differentiable upper surface → integral derivative equals the fixed-limit parameter integral plus the boundary value times surface derivative | `MovingUpperLimit` proves dominated one- and two-moving-boundary results; Thetis composes the upper-surface rule and Úa composes the two-boundary rule with source kinematics | Bind source regularity witnesses; extend to curved domains, interfaces and weak fields. |
| Time-dependent field to inventory derivative | Time derivative of density under a fixed-box integral plus local box law → `dM/dt + outward flux = integrated source` | `TimeDependentBoxBalance` proves differentiation under the integral from local domination and integrability hypotheses, then composes it with `BoxLaw.exact_balance` | Prove Reynolds transport for moving domains and weak-field variants; bind the paper's density regularity, time scale and material law. |
| Fixed-box mass inventory | Local `∂tρ + div(ρu) = s` → total-mass derivative plus outward mass flux equals integrated source | `MassContinuityBox` proves this in any positive finite dimension under explicit spatial and temporal regularity; it includes the 3-D case | Bind each paper's density, velocity, source, composition and regime; extend to moving and discontinuous domains. |
| Reaction-network species invariant | Paper-supplied stoichiometric coefficients and conserved elemental or mass weights → reaction sources cancel in the weighted local species balance | `SpeciesReactionInvariant` proves both finite-network cancellation and the local storage/divergence identity, with external sources retained | Bind each paper's species, reaction network, units, transport law, domain, boundary fluxes and any unmodeled phase transfer. |
| Exact balance to numerical residual | Exact control-volume balance plus separate storage, flux and source approximation errors → a bound on the computed conservation residual | `ContinuousToNumericalResidual` proves the sum-of-errors bound and composes it with a validated `BoxLaw`; all three tolerances remain hypotheses | Connect each tolerance to consistency, quadrature, solver, roundoff and observation estimates for the paper's algorithm and domain. |
| Time-dependent field to numerical residual | Local field law plus dominated time derivative, exact box balance and numerical error estimates → bounded computed inventory residual | `TimeDependentBoxResidual` composes the proved field-to-inventory chain with the numerical error theorem | Supply paper-specific initial/boundary data and independently justified rate, flux and source tolerances; extend beyond fixed boxes. |
| Finite-time inventory and numerical residual | Inventory-rate law over an oriented time interval → finite storage/integrated-flux/integrated-source balance and a computed residual bound | `TimeIntegratedInventoryBalance` proves the finite-time identity and its `TimeBoxLaw` form; `TimeIntegratedInventoryResidual` and `TimeIntegratedBoxResidual` bound the computed residual by storage, flux and source tolerances. `TrapezoidalPolynomialError` proves affine exactness, the signed quadratic error `c2 * (b-a)^3 / 6`, and its absolute bound over arbitrary oriented intervals. `CompositeTrapezoidalPolynomialError` sums these identities over uniform oriented meshes, proving signed error `N * c2 * h^3 / 6`, terminal error `c2 * (b-a) * h^2 / 6`, and both exact absolute-error forms. `CompositeTrapezoidalConvergence` proves quadratic error `c2 * (b-a)^3 / 6 * N^(-2)`, inverse-square signed and absolute error convergence, quadratic approximation convergence, and eventual affine convergence. `SimpsonPolynomialError` proves cubic exactness, the signed quartic error `c4 * (b-a)^5 / 120`, and its exact absolute value. `CompositeSimpsonPolynomialError` proves composite cubic exactness, signed error `N * c4 * h^5 / 120`, terminal error `c4 * (b-a) * h^4 / 120`, and both exact absolute-error forms. `CompositeSimpsonConvergence` additionally proves quartic error `c4 * (b-a)^5 / 120 * N^(-4)`, inverse-fourth-power signed and absolute error convergence, quartic approximation convergence, and eventual cubic convergence | Derive the three tolerances from the actual time integrator, quadrature and solver; extend to moving domains and weak solutions. These quadrature results are polynomial-specific, not general twice- or four-times-differentiable error or convergence theorems. |
| Explicit-Euler local and accumulated error | Exact ODE plus trajectory-wise time/state Lipschitz bounds → local defect, finite-step global error and final-time convergence under explicit mesh hypotheses | The scalar and complete-real-normed-vector residual and accumulation modules prove defect identities, `L*h^2/2` local bounds and `(L*h^2/2) * ∑ (1+h*K)^i`; both convergence modules prove closed-form, exponential-in-time and fixed-horizon `O(h)` bounds for positive steps; both limit modules prove final-time error convergence for uniform meshes `h_N = T/N`, `N ≥ 1`, under mesh-uniform hypotheses. `VectorNonuniformExplicitEulerAccumulation` proves the propagated nonuniform-mesh defect sum and the fixed-horizon bound `(L/2)*H*T*exp(K*T)` for maximum step `H`; `VectorNonuniformExplicitEulerLimit` proves final-time error convergence for a mesh sequence when every finite-mesh hypothesis holds uniformly and the maximum steps tend to zero | Bind each paper's exact trajectory, integrability, constants and actual mesh sequence. These results do not assert unconditional stability or paper validation. |
| Implicit-Euler residual, accumulated error and uniform-mesh limit | Exact ODE, trajectory-wise time/state Lipschitz bounds, small-step conditions and supplied implicit iterates → one-step residual/error bounds, finite error accumulation and final-time convergence | `VectorImplicitEulerResidual` proves the exact backward-Euler residual/error decomposition, oriented-integral local defect, `L*h^2/2` local bound, `h*K` map-contraction bound, a posteriori distance to an explicitly assumed implicit fixed point, and one-step bounds retaining arbitrary residuals. `VectorImplicitEulerAccumulation` proves the equal-step global bound for exact initial data and a uniform residual bound `R`. `VectorNonuniformImplicitEulerAccumulation` proves the per-step residual contribution sum with propagated factors `1/(1-h_j*K)`; `VectorNonuniformImplicitEulerLowerBound` provides the varying-denominator corollary. `VectorImplicitEulerLimit` proves the exponential fixed-horizon envelope and final-time convergence for uniform meshes with exactly zero implicit residuals | Fixed-point existence, actual nonlinear-solver residuals and their limits, Newton convergence, adaptive step selection, nonuniform-mesh limits and paper-specific solver correspondence remain open. Source regularity, integrability, Lipschitz constants, exact initial data and positive small-step denominators are explicit hypotheses. |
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

## Source-checked ocean and ice model results

- Thetis Eqs. (9) and (11)–(13) use the shared depth average to prove exact
  removal of the provisional deviation's column mean and recombination of
  the two momentum modes. The approximate-profile result bounds the residual
  mean using a supplied uniform profile error and exact update arithmetic.
- The cited Úa v2019b compendium uses the same shared depth average for the
  column flux in Eqs. (1.16)–(1.18). The derivation preserves horizontal
  density variation and accounts separately for the depth-uniform regime
  of Eq. (1.18). The LARMIP-2 configuration's kinematic forcing conversion
  and numerical error remain open.
- Thetis Eqs. (34)–(35) give an order-preserving wet-column map with a fixed
  seabed, the projected free-surface elevation at the top, the exact
  step-average mesh velocity, and an integral change of variables. The surface
  projection and DG error remain open.
- Eq. (3) gives a negative vertical derivative of the baroclinic head. The
  positive sign printed before Eq. (32) is recorded as a failed correspondence
  for that same field. In the cited Thetis release the positive sign belongs
  to an auxiliary field. Its subsequent multiplication by the negative
  inverse reference density recovers Eq. (3) for an exact continuous
  auxiliary solution. The discrete weak operator and its error remain open.
- The shared hydrostatic column theorem bounds pressure error by column
  height times a uniform bound on the vertical force-density residual, with
  the same density and surface pressure in both columns. The source-specific
  bound on that residual and the horizontal pressure-gradient error remain
  open.
- MOM6-COBALT-NWA12 v1.0 states a strict barotropic subcycling rule in
  Section 2.1 and gives the 600 s baroclinic interval in Table 1. The shared
  integer-subcycling theorem proves that the floor of the interval-to-cap
  ratio plus one gives the fewest allowed subdivisions and fills the
  interval exactly. The archived solver correspondence, the maximum stable
  step and numerical errors remain open.

The corresponding PDF pages, Lean logs and SHA-bound receipts are stored
with the Kingston corpus for later SciCert review.

## Source-checked binary forecast verification

Stephenson (2000) has original-page review and sixteen source-checked theorems
for Finley's contingency tables, the BHF reconstruction, odds-ratio skill
under uniform hedging, and the nominal log-odds threshold. Shared modules cover
table and score identities, ROC contours and the hedging error bound, and
Wilson score inversion and first-order log-odds variance. Two positive tables
with 25 trials share the same odds-ratio skill, Peirce skill and bias but have
different base rates. Equation (28) also vanishes on `H + F = 1`, and the
rounded hedged table yields ORSS `36641/39379`, which rounds to `0.930`.
The sampled event pairs, historical dependence and population-level inference
remain open. The register retains the signed-score and identifiability issues.

## Source-checked probabilistic forecast scoring

Shared Lean modules verify when measurable transformations and nonnegative
weighted sums preserve propriety, when an aggregate can tie, and how feature-mean
error bounds translate to squared-score error. The Scheuerer–Hamill (2015)
variogram score proofs check the population moment conditions, finite ensemble
formula and the invariance under a common forecast shift that prevents strict
propriety. The Pic et al. (2025) proofs cover the aggregation and transformation
principles, the Hilbert-coordinate kernel identity and explicit corrections to
the kernel factor, the logarithmic score's entropy term and the patch mean.

For independent members drawn from a fixed law, the expected empirical
variogram score adds the weighted sum of feature variances divided by the
ensemble size. The general mean-variance identity keeps all member
covariances. The ECC-Q rank proof assumes a supplied template permutation and
strict quantiles at the plotting levels. For the shot-noise model in Eq. (6),
Lean derives mean `sqrt(5/6)` and confirms the printed covariance and unit
variance on the experiment's interior sites. The article prints mean
`sqrt(5/3)`. The Gaussian comparator's centering and the Colorado wind replay
remain open. Crossref resolves the article's cited supplement
`10.1175/mwr-d-14-00269.s1`, whose registered archive URL returned HTTP 404.

The Gaussian subtheory gives the powered absolute difference moments for
equal coordinate means, including the half-power in Section 3. It proves
the Eq. (5) covariance from the AR(1) initial and innovation moments and
validates the reciprocal and damped-cosine covariance matrices in Section
3c. A shared construction gives Gaussian laws with the printed
Section 3a means and variances and both Section 3c covariances. The
population score gap and the independent-ensemble penalty have explicit
Gamma-function formulas. An independent calculation checks those formulas
and tests the printed lag cases. Reproducing the boxplots still requires
the original sampling and weighting conventions.

A convergent Gamma-moment series now evaluates positive absolute powers
and their variance for arbitrary Gaussian means. The Section 3a proof
binds the printed trend and Eq. (5) covariance and derives the mean and
variance contributions to expected finite-ensemble scores. At order two,
bias and underdispersion can cancel when the forecast's squared mean
contrast plus difference variance matches the truth on the weighted pairs.
For symmetric positive-order scores, Lean equates the sum over distinct
pairs with the ordered sum using half weights. Independent quadrature
gives 0.709710 for the calibrated order-0.5, 20-member, five-component
configuration under either normalization, consistent with Fig. 2.
The published boxplots leave the equivalent conventions unresolved.
The Gamma and factorial recurrences give a certified truncation interval
for the shifted moments. At the printed Section 3a biased means and
covariance, the first 81 terms miss the exact moment by at most
`65 / 2^79` for every pair and positive order through four. A single term
suffices for each centered case. Lean transfers the moment error to the
variogram score and the expected finite-ensemble score. Floating-point
rounding, the original sampling and the exact figure replay remain open.

For Pic et al., Lean gives the Gaussian distribution of a patch average using
all ordered-pair covariances. A two-by-two fixture exercised the patch mean and
variance arguments in the DOI-pinned v1.0 R release. Eq. (15) and the release
both normalize the site means by patch size. Appendix F3 omits this divisor.

The comparator score proofs cover the Dawid–Sebastiani expectation and its
equality conditions for positive definite covariances. The centered sample
covariance has rank at most the member count minus one. For independent
forecast draws, the empirical energy score adds the forecast pair
expectation divided by twice the member count. Normalizing over distinct
member pairs removes that term. The order-two energy score reduces to
squared distance from the forecast mean. For orders strictly between zero
and two, the positive Laplace mixture of Gaussian kernel distances gives
strict propriety whenever the Euclidean power moment is finite. The
positively weighted patch marginals determine ties in Pic et al.'s Eq. (14).
The cited Gneiting–Raftery Theorem 5 prints a minus sign on the derivative
in its hypothesis. The negative derivative of the power in its example is
strictly negative at one. The direct Laplace proof discharges the power-law
case. The original benchmark inputs and full workflow replay remain open.

Zamo and Naveau (2018) are bound to the issue PDF for Mathematical
Geosciences 50, pp. 209–234. The source review now covers all 26 original
pages; the eight later-reviewed pages and their replay obligations are preserved
in a separate coverage addendum. Shared Lean proofs equate the threshold and
energy forms of CRPS for real probability laws with finite first
moments. Expected regret is the integrated squared CDF gap. Appendix A
reduces the absolute threshold score to weighted absolute errors and a
common median minimizes it. Appendix B uses a single rank-weighted sum
to equate the sorted PWM and fair scores. The printed double index in
Eq. (3) would multiply that sum by the member count. Lean proves the
pointwise correction in Eq. (2) and unbiasedness under independent
sampling with at least two members. For a deterministic finite
forecast differing from the truth distribution, the empirical CRPS has
strictly positive population regret. Unbiasedness is for each fixed observation
under the stated common-marginal and pairwise-independence law; the exposed
zero/one-member formulas are not claimed as valid estimators, and the substantive
fair/PWM theorems require more than one member. The population PWM form
uses both left and right CDF probabilities and reduces to the printed
formula for atomless laws. Midpoint quantiles minimize expected CRPS
among equal-weight ensembles of the same size when the quantile law
supplies the verification. Their CDF error is at most half a grid step.
The printed terminal regular level reaches an empirical CDF of one
while the true CDF can still be below one. Lean also proves the complementary
pre-terminal bound: when the population CDF is strictly below the adjusted
terminal level, the regular empirical CDF is at most that population CDF,
including for laws with atoms and tied quantiles. The proof for Fig. 6 covers the
local inverse and exact CRPS contribution of a segment between fixed
knots. A separate Lean interval certifies the seven-place standard-normal
reference value `0.2365178` in Protocol 1. Table 1's remaining reference laws,
the original fitted knots and the full forecast replay remain open.

The tied-quantile proof now constructs the full probability law from
the lowest request in each group of equal returned values. It uses
the zero and one exterior CDF convention in Fig. 6 and allows
endpoint masses. With fixed reconstruction knots, the score of an
equal-weight midpoint resample differs from the reconstructed score by
at most the support length divided by the number of members. The regular
grid also converges, with twice that bound. The limiting expected score stays above the true optimal score whenever
the reconstructed and verifying laws differ. Protocol 3's predecessor
selection requires an available order at or below the request. With 30
independent uniform available orders and 100 midpoint requests, the
first request has no predecessor with probability `(199/200)^30`, above
86 percent. Applying the protocol to the original figures requires
the authors' convention for this case.

The Gaussian-mixture row of Table 1 now has an exact Lean proof of the
linear CRPS formula in Grimit et al., University of Washington Technical
Report 493, Section 2.1, Eqs. (5)–(6). Component standard deviations are
positive and weights sum to one. For each independent component pair
the difference has variance equal to the sum of the component variances.
The shared Gaussian first-moment proof yields the standard normal PDF
and CDF form. A 29-term exact-real series fixture bounds the signed
score error between `-0.00000025` and `0.0000005`. The archived synthetic
checks compare the closed form, CDF quadrature, and the series on four
mixtures. The cited technical report supplies the equation pages. The
cited journal PDF, source-specific mixture parameters and logs, and the
remaining reference laws are still open.

The lognormal row of Table 1 now has Lean proofs of the source density,
the moment-to-parameter conversion, and the positive-observation CRPS
formula in Baran and Lerch §3.5. The exponential tilt reduces the weighted
moments to Gaussian CDF values. The source writes `x ≥ 0` for an expression
with `log x`. Lean verifies the right limit at zero separately and bounds
the error from substituting the zero-speed score by the positive
observation speed. A separate degenerate-case theorem reduces the
zero-log-variance law to a point mass and proves that its score is the
absolute error; this is a mathematical extension, not a printed source
formula. The archived checks compare the exact formula with
CDF quadrature on six synthetic cases. The proof binds the authors'
arXiv version; the publisher PDF and original forecast inputs remain open.

The zero-truncated normal row of Table 1 now has exact Lean proofs of
the normalized density and the score formula in Thorarinsdottir and
Gneiting §2.3. The weighted first moment reduces to a Gaussian density
square, whose integral is a Gaussian tail with half the original
variance. The score extends affinely below the cutoff. The equivalent
survival form avoids computing a difference of nearly equal CDF
terms. On the synthetic `μ/σ = -5` case, the difference from threshold
quadrature went from about `9.45e-10` to `4.09e-16` in binary64.
The inverse-square normalizer has a Lipschitz bound of 16 when both
probabilities are at least one half. The archived authors' report pages
and journal HTML agree on the formula. The original forecast inputs
and complete floating-point error bounds remain open.

The later-page review distinguishes the fixed-observation and varied-observation
simulation workflows and preserves the source's explicit “not shown” limits on
claimed distribution generality and error bounds. Figure 13's caption says
“members” although its axis and surrounding text concern quantiles. Figure 14's
QRF-versus-NR comparison uses a binomial 365-trial interval at level 0.01.
These figures, annual means and rankings remain numerical replay obligations,
not universal Lean theorems; the original draws, quantile orders, fitted models
and TIGGE arrays are still required.

The square-root-truncated-normal row has a source-bound proof of
corrected Hemri et al. Eq. (10), the exact NR score used in Fig. 14.
The proof squares the positive truncated Gaussian forecast, so the
score and observation are on the original wind-speed scale. It uses
Gaussian upper second moments and the first moment of the squared
Gaussian density. In the unit half-normal case with zero observed
wind speed the squared-law score is exactly `1 - 2/π`. The journal
erratum restores the factor `w` in `w φ(w)`. Omitting it raised the
synthetic score by about `1.596` in that case. The original NR and QRF
fits, the daily comparisons behind the plot, and its sampling inference
remain open.

The generalized Pareto row of Table 1 has a Lean proof of the CDF and
threshold score in Friederichs and Thorarinsdottir's author manuscript,
Eqs. (8), (11) and (12). The threshold loss is integrable exactly for
shape `ξ < 2`. The first survival integral requires `ξ < 1`. Separate
formulas cover unit shape, observations below the threshold and observations
at or above the finite endpoint for negative shape. At exponential rank
`t ≥ 0`, the remaining square-survival integral is exactly
`σ exp(-(2 - ξ)t) / (2 - ξ)`. The archived citation binds arXiv v3.
The cited Pareto publisher PDF, the GEV row, the Protocol 3
fallback and the original benchmark inputs remain open.

The beta row of Table 1 uses Taillardat et al. (2016), Appendix B(f).
GeoLean proves the first moment and the shifted-shape truncated moment,
evaluates the CDF-weighted correction by a doubled-shape beta integral,
and uses Gamma duplication to obtain the printed expression for any
positive shapes. Both source entries refer to the same shared proof.

The Taillardat workflow uses supplied training and verifying observations
and prognostic predictors for the PEARP comparison. The finite forest
proof starts after routing through each trained tree. It averages the
leaf CDFs with equal tree weights and retains all leaf occurrences.
The support bound follows for generalized-inverse quantiles
`F(q⁻) < α ≤ F(q)` of the finite forecast. Eq. (1) prints
`F(q) = α`, which fails at some probability levels of an atomic forest.
A constant-response leaf forecast jumps from zero to one, so no response
has CDF exactly one half. CART training, forecast fits and verification
arrays remain replay obligations. The new source is eligible and partial.

The fair-ensemble equation in Taillardat §2d is also formalized directly.
For at least two members, the ordered-pair theorem converts Eq. (7) to a
rank-weighted finite sum without discarding ties. For a positive reference
CRPS, the Eq. (8) skill score is positive exactly when the compared system
has the lower CRPS. These finite identities do not prove statistical
unbiasedness or replay the published ensemble arrays.

Taillardat §2c Eqs. (5)–(6) now have reusable finite-probability-vector
proofs. The discrepancy is nonnegative, vanishes exactly at the uniform
frequency vector and is at most two on the finite simplex. With the
continuous zero-frequency convention, normalized entropy lies in `[0, 1]`
for `K > 0`, vanishes exactly for point masses and equals one exactly for
the uniform vector. These results concern supplied rank frequencies, not
observed calibration or independence. The original 35-member rank counts,
tie policy, histograms, bootstrap intervals and PEARP arrays remain open.

The gamma reference uses positive shape and rate. The lower first moment
raises shape by one, and the doubled-shape, doubled-rate overlap gives
the beta normalizer in the score. Lean checks the density formula from
Taillardat et al., Appendix B(e), the shifted-CDF formula from Scheuerer
and Möller (2015), and the mean-variance parameter conversion. The 2013
thesis cited in Zamo and Naveau’s Table 1 is still unresolved. The 2015
formula has a separate version-bound receipt. For cutoff `T > 0` above
the observation, the omitted threshold area is at most
`(E[X²])² / (3 T³)`.

The untruncated logistic reference in Taillardat Appendix B(g), physical
PDF page 17 and printed page 2391, now has an exact Lean proof. For arbitrary
real location `μ` and observation `y`, and positive scale `s`, the sigmoid
CDF defines an atomless probability law on the whole real line with mean `μ`.
The two squared-CDF tails evaluate to softplus primitives and compose to
`CRPS = s * (2 * log (1 + exp z) - 1 - z)`, where `z = (y - μ) / s`.
Location, scale, observation and score carry the same unit; the standardized
coordinate is dimensionless. Appendix B(h–k), fitted forecast inputs,
finite-precision enclosures and published-experiment replay remain open.

The Scheuerer and Hamill precipitation workflow now has a version-bound
review. Eq. (2) describes the law obtained by shifting a gamma variable
by `δ` and censoring at zero. Page 4580 specifies `δ > 0` in prose.
Page 4583 imposes `δ ≤ 0` for fitting. Lean proves that the
probability of zero is positive exactly for `δ < 0`. The censored
score equals the ordinary gamma score at the shifted observation less
the square-CDF area below the censoring threshold. Lean evaluates this
area by differentiating a primitive formed from the original, shifted-shape
and doubled-shape gamma CDFs. This gives the printed Eq. (10) for
positive shape and scale and nonnegative observations. The fit objectives
in Eqs. (7) and (8) differ by the empirical self-score, so they rank
candidate forecasts identically.

Eqs. (3)–(6) evaluate a probability, two means, and an ordered-pair mean
difference under the finite neighborhood law. Eqs. (11)–(15) produce
positive latent gamma parameters from admissible predictors and the
published coefficient bounds. The score follows from Eq. (10). The
quantile-mapping bridge bounds the effect of selecting different ranks
at a tied depth. A depth absent from a finite empirical sample has no
exact inverse-CDF rank. The Section 4a composition therefore takes
the ranks and upper-tail coefficients as supplied inputs. The original
Appendix A, training arrays, optimizer, and verification replay remain
open. For Figures 5–6, Lean proves that the zeros printed on pp.
4585–4586 make the fitted law identical at different forecast means
when precipitable water is fixed. Exact replay requires the original
figure configuration or a source correction. The p. 4585 five-member example also
uses the distinct-pair divisor for its printed raw mean differences.
Eq. (6) gives 3.2 and 1.84 for the same ensembles with one grid cell.

Thrasher et al. (2012) use a complete 620-slot seasonal window to
quantile-map daily maximum temperature, minimum temperature, and
diurnal range. Lean proves that correcting the range and reconstructing
one endpoint preserves order for nonnegative observed range samples
and interior ranks. Shared finite RMSE bounds account for the paired
endpoint and range residuals. With matched inputs the methods of
Cases 1 and 3 produce the same corrected maximum and the same RMSE.
The reported reduction, Table 1's MRI run label, original calibration
arrays, and validation replay remain open.

Cannon et al. (2015) and Cannon (2018) reuse the same quantile delta
identity at matched probability levels. The additive or ratio change
belongs to the assigned rank, and a trace or cap can modify the
ratio. The finite MBCn restoration preserves the donor marginal law
and, with distinct donor values, the template ordinal ranks. The
orthogonal one-step equations and the zero-distance criterion are
verified. Direct finite-sample convergence and the original experiment
inputs remain open.

For the precipitation analysis in Cannon et al. (2015), Lean checks the
Appendix B density, CDF, inverse and nonzero-shape variance against the
shared GEV law. The 20-year return magnitude has 5% exceedance under
the fitted annual marginal. Reflecting the paper's shape swaps the two
parameters of its shifted beta prior. Archived VGAM and GEVcdn code
agrees with the formulas and stationary penalized cost on synthetic
inputs. The original annual Rx1day, fitting invocation and return-level
figures still need to be recovered and replayed.

## Source-checked detrital-distribution comparison

Lipp and Vermeesch (2023), `OA-GEO-W4376866702`, have an eight-page
version-of-record review and 37 conditional theorems for the printed
Wasserstein inverse-CDF cost, CDF-area algebra, location/spread/shape terms,
weighted empirical moments and quantiles, and the three singleton Table 1
values. The general Eq. (1)–Eq. (2) change-of-variables bridge, the cited
optimal-transport derivation of Eq. (3), degenerate-correlation conventions,
and all figure/MDS and software/data replays remain open. This is not a
complete-paper theory.

## Source-checked groundwater-quality index

Patel et al., `OA-GEO-W4387435181`, are bound to the ten-page publisher PDF
marked corrected on 18 February 2025. The shared weighted-arithmetic module
preserves Eq. (3) without a factor of 100 and Eq. (5)'s repeated common
subindex rather than substituting a conventional weighted mean. Seven
source-specific theorems retain the Table 1 discrepancies: all eleven printed
standards give `K = 153000/337753 ≈ 0.452993755792`, not the displayed
`0.710461`; turbidity standard 1 with displayed weight `0.083584` violates
`W = K/S` and duplicates the pH weight. Replacing only that standard by the
unstated value 5 gives `K = 153000/215353 ≈ 0.710461428445`; Lean proves
`0.7104605 < K < 0.7104615`, the six-decimal rounding interval, solely as a
diagnostic and not as a source repair. Seven reusable perturbation theorems
also bound rating error by observation error divided by positive
standard-to-ideal separation, preserve a uniform rating error through a
nonnegative weighted mean, and multiply that error by the parameter count for
the printed outer sum. Two further theorems bound normalized-weight changes by
`card(Index) * qualityBound * tolerance` for the subindex and by
`card(Index)^2 * qualityBound * tolerance` for the printed outer sum. Their
composition with observation error adds `qualityTolerance` to the subindex
bound and `card(Index) * qualityTolerance` to the outer-sum bound.
Paper-specific measurement and weight tolerances remain explicit.

The reviewed tables do not state concentration units. Table 2 leaves
continuous-score gaps, Table 3 has selected parameters and blank cells, the
original Excel workbook and complete laboratory data are unavailable, and
`IS:10050-2012` in the text conflicts with `BIS IS-10500:2012` in Table 1.
Numerical classifications, observational validation and complete-paper
status therefore remain open.

## Source-checked hydrological evaluation results

- Hodson (2022), §§3–4 and 5.3, now has checked Gaussian and exponential
  difference laws and exact centered normal median-deviation calibration.
  Equal exponential rates produce the Laplace law. A dependent pair can
  retain both Gaussian marginals and give its residual an atom. A rational
  enclosure verifies that the normal multiplier rounds to 1.483. The
  printed Eq. (15) returns a positive value for exact predictions of
  `(1,2,3)`, so its centering and the printed likelihood factors remain
  documented blockers. The paper reports using no datasets.
- A shared conditional Gaussian proof factors the nonsingular bivariate
  density, constructs its regular conditional law, and establishes that
  subtracting the conditional mean gives a centered Gaussian residual
  independent of the predictor. Duc and Sawada (2023), p. 1833, Eqs. (31)–(35)
  use observed flow as predictor. The paper-specific theorems derive its
  simulation covariance, variance and generalized NSE from that law. Full
  NDE reaches one half exactly when total error power fits within signal
  power. A nonzero additive offset can make the full NDE fall below one half
  even above the correlation cutoff printed in Eq. (24).
- Gupta et al. (2009), p. 83, use simulated flow as predictor for the
  observed-on-simulated regression. The population interpretation of
  Eq. (13) requires matched means in addition to unit slope for the
  conditional mean to equal the simulated flow. The Gaussian proof leaves
  actual joint-law fit and the two rainfall–runoff replays open.
- Krause et al. (2005) have original-page review and fourteen source-checked
  theorems for Eqs. (1)–(8), proportional and progressive-replacement forecasts,
  and score ordering. Exact counterexamples refute the unrestricted claim that
  first-power scores are always lower: observations `(1,3)` and predictions
  `(8,3)` give `E1 > E2` and `d1 > d2`. The weighted-square bound is restricted
  to nonnegative slope because the printed negative-slope branch can exceed one.
  The zero-variance correlation convention, simulation indexing, Wilde Gera
  series, random multipliers/seed, code and seasonal masks remain unresolved.
- Melsen (2025) has original-page review and eight source-checked theorems for
  Eqs. (1)–(7) and (A1)–(A3), seasonal benchmarks, affine calibration and score
  ranges. Lean distinguishes the deposited proof's regression orientation from
  Aitken's cited orientation, and a common-mean scaling from Krause's pointwise
  relative residuals. Final-issue typography, the exact Scopus exports, ranked
  paper sample, inclusion/coding records and bibliometric replay remain open.
- Clark et al. (2008) have original-page review and source-checked FUSE upper-
  and lower-store budgets, shared two-layer conservation, sequential and
  root-weighted evaporation bounds, and RMSE/NSE ordering. Stocks are in mm,
  fluxes in mm/day, and runoff enters the routing queue. The literal
  printed Sacramento percolation factor increases with lower-zone storage,
  contrary to the adjacent dry-zone prose, and the printed overflow multiplier
  decreases with storage. These discrepancies remain visible rather than being
  silently corrected. Equation (13) now connects daily gamma bin weights to
  the outlet plus in-transit inventory, with an initially empty queue. The
  printed shape 3 and the public NCAR shape 2.5 differ at the same mean delay.
  The archived cutoff normalizes the retained bins. The cumulative outlet
  error at a fixed cutoff is bounded by the omitted tail times total absolute
  inflow. Synthetic Fortran checks cover the public routine. Other closures,
  initial stores, the adaptive implicit solve, original executable and data
  replay remain open.
- The TOPMODEL branch uses a shifted gamma terrain law. The infinite
  power-transformed mean exists exactly when the terrain gamma scale is
  below the baseflow exponent. Clark's and Lane's parameter boxes permit
  divergence even at an interior point. Lean checks the finite moment,
  saturation-area tail and printed flux bounds. The public NCAR code's
  finite midpoint calculation has a separate enclosure for the covered
  interval. The omitted upper moment is computed under the tilted gamma
  law whenever it is finite. Synthetic Fortran checks cover both sides
  of the regime boundary and the saturation-excess branch. Original
  parameter draws and the study cutoff convention remain open.
- Lane et al. (2019) have original-page review and source-checked Eqs. (1)–(5),
  strict behavioral-score normalization, inverse-CDF weighted quantiles, annual
  peak-error bounds and a declared enclosing-span interval agreement. The
  shared routing ledger applies to all four structures under the cited Clark
  convention and Table 2's 0.01–7 day range. An exact
  counterexample shows that taking daily percentiles before annual maxima need
  not equal taking percentiles of member peaks. The producer's weighted
  interpolation/tie convention and exact interval denominator, 1,013-catchment
  FUSE runs and ensembles, observation masks, initial states and 16-year maxima
  remain unresolved; the five algebraic diagnostics are not a complete model
  or observational replay.
- Gupta, Kling, Yilmaz and Martinez (2009) now have original-page review and
  source-checked proofs for Eqs. (1)–(9), (11)–(14), the general weighted-KGE
  bound, fixed-correlation optimization and regression consequences. The Lean
  counterexample makes the weighted-score prose discrepancy explicit: at
  correlation `1 / 2` with half-weight on correlation and unit variability and
  mean ratios, the weighted KGE is `3 / 4`, not bounded above by `1 / 2`.
  Signed-bias square roots, positive-variance restrictions and population
  conditional-expectation interpretations are qualified. Exact HBV/HyMod
  inputs, forcings, initialized stores, boundaries, calibration settings and
  numerical replay remain blockers; this is not a complete paper theory.
- Knoben, Freer and Woods (2019) and Duc and Sawada (2023) share the
  paired-record mean-squared-error decomposition for the NSE. The same
  records supply the covariance, variance and mean ratios. A shared bound
  propagates a certified uniform simulation error through MSE and NSE
  with fixed observations and positive observation variance.
- For Knoben et al., the observed-mean predictor gives NSE = 0 and,
  using their explicitly assigned zero correlation component,
  KGE = 1 − √2. The Appendix A equation and finite component
  counterexamples establish nonunique correspondence in both directions.
  The uniform-offset proofs express the NSE in terms of observed variance
  and the KGE in terms of observed mean. A CAMELS v1.2 replay using GAGES-II
  basin areas and a reconstructed window from 1989 through 2009 matches all
  18 two-decimal labels in Figure 1b–g. Comparison with the original figure
  raster supports the inferred start date. The author analysis dates and
  Appendix A sampling lineage remain open. Under the cited scaling equation,
  the variability weight multiplies a zero penalty for a uniform offset.
  Lean proves that Figure 1g's 0.03 and Section 3.4's 0.81 cannot both be
  the score under that equation, even after allowing nearest-hundredth
  rounding.
- The Appendix A benchmark contours are proved for the two component
  score equations. A separate replay used one million independently
  sampled uniform component tuples at each of the six printed CVs.
  The retained comparison points all fall within four pixels of the
  shaded support in the publisher's Figure A1 raster. The complete publisher
  ZIP was recovered, both members passed their CRC checks, and all 120 frames
  of Figure S1 decoded. Lean proves both benchmark level sets, including the
  zero-variability edge of NSE, and witnesses nonunique score correspondence
  on positive paired discharge series. The author's original random draws,
  shaded-boundary algorithm and exact CAMELS run configuration remain open.
- For Duc and Sawada, the affine-error moment theorems verify the
  gain-corrected score, the random-noise invariance under rescaling and the
  upper score's correlation form. The literal KGE threshold at unit noise
  is refuted by the exact value below one half at ρ = 1/√2.
  The code archive is checksum bound. An independent arithmetic check
  evaluated the 100 archived Figure 2 nodes. The Gaussian conditional-model
  derivation and stochastic figure checks remain open.

The source reviews, paper proof addenda and bounded numerical evidence are
stored with the Kingston corpus. The register records both printed-score
discrepancies alongside the checked theorems.

## Source-checked marine heatwave results

- Hobday et al. (2016) filter consecutive daily threshold exceedances for
  at least five warm days before joining qualifying runs across gaps of
  up to two days. Lean proves that the shared partition preserves the full
  sequence and cuts exactly at disallowed adjacencies. It checks the four
  original-page examples. A separate exhaustive comparison found matching
  event windows for all 32,767 binary records through 14 days. The shared
  interpolated-quantile and averaging bounds extend to the 31-day circular
  smoother and preserve event windows when strict exceedance margins exceed
  the combined error. With a reconstructed 1983–2012 baseline, the archived
  NOAA SST series reproduce the three printed event counts. The dated author
  Python implementation, independent exact arithmetic and the Lean detector
  agree on all 196 event windows. The register retains two discrepancies at
  the displayed precision for Western Australia 2011. Lean also proves the
  daily anomaly metrics' error bounds and the condition for the printed
  outside-day and archived midpoint rate formulas to agree. The variability
  proofs separate raw temperatures and climatological anomalies, with exact
  conversion between sample and population deviation. The anomaly population
  deviation was independently replayed for all 196 events. Shared spatial
  bounds express the area and coast-length error in terms of the locations
  whose event status differs. The exact study convention and spatial inputs
  remain open.
- Hobday et al. (2018) use daily temperature departures normalized by the
  local percentile-to-climatology gap. Lean proves the category bounds,
  unit invariance and rounding-compatible integer witnesses for all ten
  category-duration rows. The printed Category IV cutoff is strict at four
  gap widths, while the dated author Python implementation includes the
  exact boundary. The archived RmarineHeatWaves 0.17.0 normalized-intensity
  expression also loses its threshold scale through operator precedence.
  Lean and the R evaluator agree on an exact counterexample. For Figure 5a,
  Lean proves the maximum-category and area-partition relationships. The
  reconstructed vector marks yield fitted changes of −32.91 percentage
  points for the no-heatwave category and +23.22 for the strong category over
  1982–2016. Exact Lean witnesses check both slopes and propagate a stipulated
  annual reconstruction error of 0.001 in the ocean fraction. The gridded
  study mask, exact analysis version and trend error model remain open.
- The archived heatwaveR 0.3.3 release specified by the 2018 JOSS paper
  reproduces all 366 independently constructed calendar-day climatology rows
  in a synthetic five-year replay. Its event and category implementations
  have source-specific discrepancies. The release can fill short boundary
  gaps, report the maximum of running anomaly sums as cumulative intensity,
  and lose a rare extreme day when its percentage rounds to zero. Lean
  checks each case and proves the condition under which the running maximum
  equals the terminal sum. The article, archived package and runtime logs
  are checksum-bound in the corpus.
- Forbes and Butler (2026) infer the 3I/ATLAS nucleus diameter from outflow
  recoil and observed production rates. The shared open-system momentum
  theorem reduces an inertial momentum inventory to a sum over relative
  outflow velocities. The shared cubic response theorem turns rate limits
  into diameter limits and proves the density and asymmetry scaling. The
  paper proof bounds the separate effects of frozen mass and approximate
  recoil closure when residual bounds are supplied. The arXiv v1 source
  figure yields Eubanks diameter threshold enclosures of 806–837 m from
  TRAPPIST-North, 803–835 m from ALMA, and 1,033–1,075 m from JWST. The
  December 17 JPL thresholds are incompatible within the reconstructed
  plot envelopes. The upstream Eubanks fit parameters are anchored to its
  final Table 1 row. A separate replay of the three cited observation rates
  with a two-body distance proxy gives Eubanks thresholds of 820.38 m for
  ALMA, 825.53 m for TRAPPIST-North and 1,048.79 m for JWST. The earlier
  Cordiner preprint rate shifts that upper threshold to 1,060.98 m. The
  exact plotting inputs, dated JPL solution bytes, observational error
  model and publisher Version of Record PDF remain open. The review,
  formal proof receipt and replays are retained on Kingston under source
  `OA-GEO-W7124287498`.
- Deal et al. (2023) use the depth–slope approximation in a narrow sediment
  flume. The shared axial momentum proof yields the wetted-perimeter
  average stress and gives exact corrections for end force and momentum
  imbalance. Lean also bounds the grade approximation and proves that
  the mean leaves bed stress undetermined when sidewall traction is
  unbound. For the nominal 1 cm by 10 cm section the wet walls make up
  20/21 of the wetted perimeter. Existing numbered equation proofs now
  build through the aggregate import. The new source module also proves
  the trapped-mass conversion, uniqueness of the stated Law of the Wall
  fit under the fixed-predictor least-squares model, and a ratio of about
  1:3.49 from the eight Figure 7 raster markers. The publisher addendum
  confirms the narrow-flume regime. The source package still needs the
  published-edition correspondence, original fitting inputs and
  bed-versus-wall traction evidence.
- Robeson and Willmott (2023) give a three-part decomposition of mean
  absolute error for equally weighted paired records. The integrated
  theorem covers Eqs. (1)–(17), including the OLS squared-error partition,
  slope invariance under removal of mean bias, the three absolute-error
  weights, and the zero-denominator convention. All six reachable
  source obligations pass the completion gate. The 99 paired NOAA
  water years reproduce the plotted values for both reconstructions.
  The first unsystematic weight in Table 1 is (239/107), whose rounded
  value is 2.234 rather than the printed 2.237. Both supplemental
  implementations also fail to apply the text's zero-denominator
  convention on a reproducible exact-fit record. These discrepancies
  remain in the external validation evidence for source
  `OA-GEO-W4321170165`.

Willmott and Matsuura (2005), `OA-GEO-W2039240409`, uses the shared finite
RMSE and population variance proofs. Lean checks the paired-score formulas,
both sharp RMSE bounds and their equality cases, and the five exact cases
from Table 1. At fixed MAE, the RMSE ordering is the ordering of population
variances of absolute residuals. Duplicating every observation preserves
both scores, and a larger record can have lower RMSE at the same MAE. The
progress register keeps the paper's general sample-size claim open. The
published Figure 1 yields ten recoverable plotted points and three ranking
reversals. Its cited Fekete et al. Table 2 and exact grid comparison inputs
remain to be bound.

Chai and Draxler (2014), `OA-GEO-W2102148524`, reuses finite paired norms,
Gaussian absolute moments and independent feature-mean variance. Lean checks
Eqs. (1)–(7), the population Gaussian score formulas and sampling bounds,
and the difference between a sample standard deviation and the standard
error of the mean. The journal and discussion versions have identical
Table 1 values. At sample size four, no permutation of the two rounded
score columns satisfies MAE ≤ RMSE. The proof register keeps the original
seeds, residuals and this table discrepancy open.

The original-page review for Hodson (2022), `OA-GEO-W4285794683`, binds the
paired-observation model selection workflow to shared finite density products,
flat-prior posterior ranking and positive log residuals. Lean proves that a
common fixed positive scale gives the published RMSE and MAE rankings for
conditionally iid Gaussian and Laplace errors, respectively. The progress
register retains proved counterexamples to the likelihood formulas printed in
Eqs. (8), (9) and (12), including a ranking reversal under a single-observation
reading of Eq. (12). The paper has open mathematical obligations at G4.

Santos, Thirel and Perrin (2018), `OA-GEO-W2806387338`, uses the shared
log-residual proof alongside common affine transformations of paired forecast
scores and a Box–Cox transformation whose reference changes with the discharge
units. Lean checks the log-NSE and modified Box–Cox scale invariance, exact
examples of log-KGE and log-KGE′ changing with units, and the rescaling failure
of the correlation expression printed in Eq. (3). The source review preserves
the variance-denominator discrepancy and the exact condition for a zero
transformed mean. The vector markers in Figs. 5 and 8 were checked from the
original PDF. The restricted SAFRAN forcing and exact GR4J runs remain open.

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

G0 is an index. G1–G5 remain corpus-wide work. The live completion gate
accepts the mathematical theories of the Robeson and Willmott MAE paper
and the Knoben, Freer and Woods benchmark paper at G4. G5 remains pending.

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

The last exported and verified aggregate build, axiom, completion and diff-check
logs are preserved outside Git under
`/Volumes/KINGSTON/earth_challenge_experiments/proof_evidence/aggregate_2026-12-10_crps_reconstruction/`.
That exported build completed 8,413 jobs. Its audit contains 5,000 aggregate axiom
reports, all confined to `propext`, `Classical.choice` and `Quot.sound`, with no
`sorryAx` report; this is a build-log report count, not a unique-declaration
total. Separate direct inventories cover 30 wavelet, 43 CRPS-estimator, 49
CRPS-quantile/reference, 50 tied-quantile, one regular-tail, 23 Gaussian-mixture,
36 lognormal/shared, one degenerate-lognormal, 41 truncated-normal/shared,
22 square-root-truncated-normal/shared, 40 generalized-Pareto/shared, 30
Beta/shared, 12 forest-quantile/shared, five fair-CRPS, 48 rank-diagnostic/shared,
36 Gamma/shared, 59 logistic/shared, 30 censored-Gamma/shared, 57 CSG-regression/
shared and 97 overlapping CSG-preprocessing/figure public declarations. Further
overlapping inventories cover 14 Gumbel/shared, 33 B(h)/shared, 20 B(j), 60
bounded-B(k), six Simpson and seven composite-Simpson declarations. Package
inventories overlap and must not be summed. The import checker covered 313
registered receipts. The regenerated register has 46 source-reviewed eligible
workflows and still only two complete distinct paper families. Export verification
covered all 313 receipt hashes, 303 current module hashes and 13,018 external
evidence hashes with no stale-register mismatch. The final manifest hashes are
recorded with the export result rather than embedded in this hashed document.
The earlier 8,321-job, 285-receipt export is preserved separately in the
`aggregate_2026-12-10_crps_reconstruction_historical_8321_jobs_285_receipts`
directory. No full SciCert certificate has been issued. This is an implementation
audit only; it does not discharge any source-specific scientific or validation
obligation.

A newer local candidate integrates QQE water-scarcity accounting, circular CRPS
and nonzero-shape GEV receipts. Registration and import checking passed 301
receipts with no missing imports; the register has 46 source-reviewed eligible
workflows and still two complete distinct paper families. Its aggregate build
completed 8,334 jobs, and its audit contains 4,795 reports using only the three
permitted axioms with no `sorryAx`; completion and diff checks are empty. Direct
inventories add 44 QQE/shared, 28 circular/shared, 32 nonzero-GEV/shared, 90
unique Cannon declarations across overlapping package views, and 277 unique
FUSE declarations across 342 package memberships. These counts are not additive.
The exact candidate logs remain in `build/earth_challenge_*candidate.log`.
The corpus subsequently became available again. Resumed register and import
checks passed with 301 registered receipts and no missing imports. Earlier
unmounted-corpus tracebacks remain preserved in
`build/earth_challenge_*postcompaction_check.log`. Subsequent root integrations
below do not increase the registered-receipt or complete-family counts.

The preserved Gumbel CRPS and Taillardat Appendix B(h), B(j) and B(k)
packages have now completed bounded source registration; B(i) remains
conditional and unregistered. Trust-zero Lean rechecks exited successfully for
all five packages. Independent module-scoped audits pass for Gumbel's 14
declarations, B(h)'s 33 public declarations and B(j)'s 20 public declarations,
including exact axiom inventories and forbidden-construct scans. B(j) passed
all 16 quadrature cases. The B(h) registration binds the corrected
conditional-law formula and three counterexample/refutation theorems to the
publisher VOR, physical page 17 / printed page 2391; it never treats the
literal publisher formula as valid. B(j) binds the nonnegative left-censored
logistic law, retained zero atom and printed score on physical page 18 /
printed page 2392. Gumbel registration covers only zero-shape Eq. (10), bound
to Friederichs--Thorarinsdottir arXiv v3; the Wiley publisher-version
comparison remains unresolved. These registrations are conditional subclaims,
not complete-paper verification, numerical replay or certification.

The B(i) independent audit covers 40 source declarations and 71 environment
declarations. Its candidate preserves the printed formula conditionally on
`AnalyticBridges a b`; the first moment, CDF-weighted first moment and positive-
observation lower first moment remain explicit premises, with no inhabitant
asserted. None of these conditional results increases the complete-family count.

The shared `GeoLean.Numerics.FiniteSumError` module proves four vector-sum,
real-sum, product and finite-dot-product perturbation bounds. Its product and
dot-product bounds retain the quadratic cross-error term, and all local error
envelopes are explicit hypotheses rather than inferred rounding guarantees.
Independent audit passed with no mathematical or Lean defects, and the module is
now admitted to the aggregate root. Its initial elaboration failure is preserved
in `build/finite_sum_error_initial_failure.log`.

`VectorImplicitEulerLimit` proves the fixed-horizon envelope
`(L*T*h + 2*N*R) * exp(2*K*T)` and final-time convergence for supplied uniform
backward-Euler iterates with exactly zero implicit residuals. Independent audit
confirmed the small-step estimate, geometric sum and exact residual
interpretation; the module is now admitted to the aggregate root.
`VectorImplicitEulerResidualLimit` proves the same limit when the actual
residuals satisfy `N * R_N → 0`. Its independent audit confirmed the envelope,
squeeze argument and sole public declaration, and it is also root-integrated.
Fixed-point existence, nonlinear-solver convergence and mechanisms producing the
residual sequence remain open.

`TrapezoidalError` proves the general oriented Peano-kernel remainder identity
and the standard `M * (b-a)^3 / 12` one-panel bound. `CompositeTrapezoidalError`
adds seven public theorems: exact panel-error decomposition, the composite
`N*M*h^3/12` and terminal `M*(b-a)*h^2/12` bounds, the uniform-mesh estimate and
all three refinement-limit forms. Independent audits passed for both modules,
including all 12 public declarations across the pair, and both are admitted to
the aggregate root. Both modules and their two new shared receipts are now
registered on the existing `BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL` node;
register generation, `--check`, completion and diff checks pass, and import
validation covers 303 receipts with no missing imports. No paper family was
marked complete. Reversed-mesh and degenerate-interval convenience corollaries
remain outside the composite module's scope.

`SimpsonError` adds six public declarations: the two explicit Peano kernels,
their oriented `/5760` half-panel integrals, the general fourth-derivative
remainder identity and the standard `M * (b-a)^5 / 2880` bound. A separate
independent audit passed fresh builds, exact signature and permitted-axiom
checks, forbidden-construct scans and a nonzero-quartic non-vacuity witness;
its initial audit-harness failure and corrected retry are preserved under
`proof_evidence/simpson_error_independent_audit_2026-12-11/`.
`CompositeSimpsonError` adds seven public theorems: exact panel-error
decomposition, `N*M*h^5/2880` and terminal `M*(b-a)*h^4/2880` bounds, the
uniform-mesh estimate and all three refinement-limit forms. Its independent
audit passed, including exact-rational tightness checks for `N = 1, 2, 4, 8`.
Both modules are root-integrated and registered on
`BRIDGE_FINITE_TIME_TO_NUMERICAL_RESIDUAL`. Register generation, `--check`,
completion and diff checks pass; import validation covers 306 receipts with no
missing imports at that stage. The aggregate build with both modules completed
8,413 jobs and its audit contains 5,000 reports using only the permitted axioms
with no `sorryAx`. Source-specific rounding, stability and solver correspondence
remain open, and no paper family was marked complete.

The B(k) package covers 60 declarations across its law, dilogarithm and CRPS
modules. A 3,211-job trust-zero build and genuinely independent audit passed,
with all 60 signatures recovered and only the permitted axioms. The positive
score identity, finite dilogarithm formula, squared-survival integrability and
origin counterexample to the literal printed expression are proved, and the
three modules are admitted to the aggregate root. A fresh original-source review
resolved the published VOR and inspected Appendix B(k) on physical page 18 /
printed page 2392. It confirmed the nonnegative law, zero atom, finite-part
results and the source-origin counterexample: the printed expression at
`a=0, b=1, y=0` is negative while the formal score is positive. Three portable
module-scoped addenda now register exactly 20 declarations each. Their artifact
validation passed, the literal printed formula is explicitly refuted, and
register generation, `--check`, completion and diff checks pass with 309
aggregate-checked receipts at that stage. `tailConstant`, the Basel/tail-limit
bridge and a corrected closed form remain open and unassumed; this bounded
registration is not a complete B(k) closed-form or paper-family result.

An unregistered Mt. Simon candidate,
`GeoLean.Geochemistry.MtSimonCarbonBudget`, states the radial four-pool carbon
balance for a 10 m layer out to 10 km and composes injection and shut-in windows.
Its explicit hypotheses include pool conservation, signed exchange, cylindrical
face flux, inlet rate, advective export, dispersion and zero far-field gradient;
tonnes per bulk cubic metre and years are documented in the module. Independent
audit covered all 10 source-authored declarations with trust-zero and permitted-
axiom checks. The module is now reachable from `GeoLean`. After the subsequent
B(h), B(k), finite-sum, implicit-Euler, trapezoidal and composite-trapezoidal
admissions, the current aggregate build completed 8,409 jobs and its audit
contains 4,987 reports using only the three permitted axioms with no `sorryAx`.
The proved result is a signed inventory/export
identity, not a nonnegative-retention or zero-export claim. The initial
elaboration failure was preserved as an explicitly reconstructed log in
`build/mtsimon_carbon_budget_initial_failure_reconstructed.log`. No local
Liu--Lu--Zhu--Xiao (2011) source-family route or original-page evidence was
found, so source acceptance and registration remain open and the complete-family
count is unchanged. A bounded source review preserved the article identity,
abstract evidence and access attempts in
`proof_evidence/mtsimon_carbon_budget_source_review_2026-12-11/`; it confirmed
that the proved identity does not establish nonnegative retention, zero export
or any paper-reported retention fraction.

`Taillardat2016SquareRootPointMassLogisticTail` is now root-integrated and
registered after an independent mathematical, source and axiom audit of all 36
public declarations. It proves `tailConstant_eq`,
`score_eq_correctedClosedForm`, the alternating-square Basel sum, softplus
integrals and the required tail limits. The result is a corrected alternative
closed form for nonnegative observations on the implemented real dilogarithm
branch; the literal printed B(k) formula remains refuted, and no general complex
`Li₂` bridge or complete-paper claim is made.

`LogLogisticAnalyticBridges` is also root-integrated and registered after an
independent audit of all 15 public declarations. It proves the B(i) first and
CDF-weighted first moments using a quantile pushforward and beta-law moments,
and reduces the positive-observation lower first moment to a beta CDF.
`LogLogisticHypergeometricBridge` proves the incomplete-beta/hypergeometric
identification and the positive-observation lower first moment. The independently
audited `LogLogisticUnconditional` composition is now admitted: its three
declarations construct the `AnalyticBridges` inhabitant and prove the literal
printed B(i) reference formula for positive and nonnegative observations without
weakening the source hypotheses. The zero-observation extension is proved, but
no negative-observation extension or complete-paper result is claimed.

`MorphometricRatios` and `GilgelAbayMorphometry` passed an independent audit of
all 59 public declarations and are registered through a paper-specific route.
The source module checks 19 printed scalars and proves that the source-defined
texture and elongation values do not produce the printed 1.17 and 0.49. The
separately named Nu=662 and 141-km alternatives are discrepancy-localizing facts,
not silent repairs. DEM/GIS replay, summation indices, unit reconciliation and
hydrologic validation remain open.

`PercentageDiscordance` and `YarrabubbaDiscordance` are also admitted after an
independent 26-declaration audit. The exact values for supplement rows
14YB07-z1.1 and 14YB07-m3.2 are `30900/2539` and `-7000/757`, with proved signs;
the other 61 rows are listed but not computed. Registration preserves all 16
source-module declarations, including its four types. Geochronological reduction,
uncertainty propagation, regression, iSALE, replay and validation remain open.

The microtremor HVSR and Susilo packages are admitted after independent audit of
69 explicit plus 30 generated declarations. Strict SESAME bounds, distinct
printed/prose formulas and table defects remain explicit. The Gehrung occupancy
package is admitted after a 59-declaration audit: all 16 printed Table 1 entries
equal exact unrounded products, while seven noninteger B–D entries differ from
literal full-product ceilings. Raw spectral processing, OctoMap semantics,
aggregation, convergence, replay and observational validation remain open.

The two El-Gafy modules are admitted through a dedicated water–food–energy route
after an independent 40-declaration audit. They reuse the weighted-index modules
without importing Patel-specific water-quality conclusions. Printed grouping,
notation and unit discrepancies are preserved; raw inputs, external closures,
normalization populations, uncertainty and replay remain open.

Source screening resolved AI158 to DOI `10.1029/2025GL120746` and AI175 to
DOI `10.1016/j.epsl.2024.119165`; the two records are distinct paper families.
Their preserved reports under `proof_evidence/source_screening_2026-12-11/`
record unavailable original article pages and no justified route or exclusion
binding. Equations were not inferred from code, supplements or text leads.
Original-page reviews subsequently bound the Profeta crustal-thickness, Yang
logistic-subsidence and AI284 TRiPS workflows with their source discrepancies and
replay holds. The seven-page Waterborne Viruses Pearls article
`OA-GEO-W1572665370` is excluded by a source-backed review: it contains no
standalone quantitative scientific workflow.

The serialized registration stages cover 305 receipts after B(j), 306 after
composite Simpson, 309 after bounded B(k), 312 after Gumbel, 313 after B(h),
315 after the corrected B(k) tail and bounded B(i) analytic bridges, 316 after
the B(i) hypergeometric bridge, 318 after Gilgel Abay, 320 after Yarrabubba, 322
after microtremor, 324 after occupancy durations, 326 after water–food–energy,
and 327 after the unconditional B(i) composition. Generation, deterministic
`--check`, import, completion and diff checks pass with 327 receipts, 58
source-reviewed eligible workflows and five source-reviewed ineligible sources.
The aggregate build completes 8,429 jobs and its audit has 5,045 reports, no
nonstandard axioms and no `sorryAx`. The verified 316-receipt checkpoint remains
preserved at `proof_evidence/aggregate_2026-12-11_hypergeometric_bridge/` and does
not cover these later admissions.

The five-module Dst reconstruction and hybrid river-temperature packages passed
their independent bounded audits and await registration-compatible addenda. The
EDDA and Grad–Shafranov packages also passed; their prepared paper-specific
routes and addenda await admission. The ionospheric-tomography Lean modules
passed all 58 signature and axiom checks, but the independent audit rejected the
original addendum for omitting four public simp theorems. That failed inventory
remains visible and is being repaired without changing the proofs. The normalized
cyclone-DGPI review remains visibly unbound pending its audit and a bounded
diagnostic-index route. Every stage still reports exactly two complete distinct
mathematical-theory paper families and no complete fundamental-to-paper proof.
Conditional registrations do not change that count.

The Kingston corpus retains the Knoben scope's aggregate log, theorem
inventory and finite dependency-checker replay in
`proof_evidence/knoben_benchmark_and_readiness_2026-12-09/audit.json`.
The outgassing replay's aggregate audit recorded 4,367 declarations using
only the allowed standard axioms. Its build log and evidence hashes are in
`proof_evidence/forbes_butler_2026_outgassing_2026-12-09/audit-with-cited-replay.json`.

Regenerate and audit this graph with:

```sh
python3 tools/build_earth_challenge_proof_dependencies.py
python3 tools/build_earth_challenge_proof_dependencies.py --check
lake build GeoLean.Proof.DependencyRelations GeoLean.Proof.EarthChallengeDependencyCatalog GeoLean
python3 tools/check_lean.py
```

The register generator checks that admitted proof modules reach the aggregate
import and runs the complete-theory verifier both when regenerating the
register and in `--check` mode. Both operations use the external source corpus.
