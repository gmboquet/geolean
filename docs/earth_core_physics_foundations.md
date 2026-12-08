# Earth-science core physics foundations

The current additions establish exact conservation consequences of declared
field-equation updates. They are library lemmas, not complete proofs of
individual Earth-science papers.

## Current modules

- `GeoLean.Continuum.PeriodicFiniteVolumeConservation` proves the finite-row
  divergence cancellation, source-bearing inventory balance, and source-free
  conservation for any number of periodic cells. Its stationary-state theorem
  shows that the update law alone leaves the initial state undetermined. A
  second counterexample fixes the two-cell initial inventory, zero external
  boundary flux, and zero sources while varying only the internal transfer;
  both outcomes conserve mass but have different cell states. A constitutive
  transport relation is therefore a separate source-model obligation. The
  checked source snapshot is retained in the Earth Challenge corpus at
  `payloads/sha256/82/82faed81182dab039adf4102324180a424e991298d2206a643f35dae7de1d240`.
- `GeoLean.Physics.MaxwellChargeContinuity` proves the cell div-curl identity
  and local charge continuity from face-integrated Ampère–Maxwell and Gauss
  equations. It does not introduce a material relation between electric
  displacement and electric field.
- `GeoLean.Physics.TwoStateSchrodinger` proves zero instantaneous norm rate
  for a two-state Hermitian Schrödinger generator. It does not prove trajectory
  existence or numerical integration accuracy.
- `GeoLean.Physics.ThermodynamicPair` proves first-law total energy balance,
  second-law entropy bookkeeping, and nondecrease when the declared entropy
  productions are nonnegative. It does not supply an equation of state.
- `GeoLean.Physics.LorentzInterval` proves interval invariance for a normalized
  1+1-dimensional Lorentz boost. It does not formalize general relativity.
- `GeoLean.Continuum.CoupledModelBalance` exposes a finite domain, material
  composition, initial fields, boundary fluxes, source terms and conservative
  coupling. Its model declaration requires an origin (`stated` or `inferred`),
  nonempty spatial extent, geometry, source anchor and interpretation. A
  declared homogeneous material must equal every cell's material, and the
  composition has its own source anchor and origin. The
  theorem proves the resulting total balance for any supplied material laws.
- `GeoLean.Continuum.RectangularFiniteVolumeMass` proves row and whole-grid
  finite-volume mass ledgers with explicit west/east and north/south face
  transfers and external sources. Its boundary theorem requires a separate
  vertical-face matching contract.
- `GeoLean.Continuum.LayeredFiniteVolumeMass` composes those two-dimensional
  ledgers into a three-dimensional layered inventory. It exposes six face
  transfer totals and sources, and requires explicit y-face and z-face mesh
  matching contracts before stating the boundary-only ledger. A portable
  copy is retained in the Earth Challenge corpus at
  `payloads/sha256/8b/8b5d808fa10eea800176735b0337f09affc7a49af2c8a127dc1971ff629c4587`.
- `GeoLean.Physics.ConstitutiveClosureChains` proves three pointwise chains:
  mass conservation plus Fick flux gives diffusion; energy conservation plus
  caloric storage and Fourier flux gives heat transport; differentiated mass
  and momentum balances plus barotropic pressure closure give a scalar
  acoustic wave equation. It exposes the diffusivity, heat capacity,
  conductivity and wave speed as material premises, not consequences of
  conservation alone.

All nine foundational modules compile individually. Their `#print axioms`
outputs list only `propext`, `Classical.choice`, and `Quot.sound`.

## Source-specific proof obligation

For a paper, a derivation must identify its exact physical law, its
constitutive or closure model, geometry, initial and boundary conditions,
regularity, approximation regime, numerical discretization, and theorem or
quantitative target. Each premise needs a source anchor and an explicit Lean
declaration. The Lean axiom inventory tests kernel dependencies; it does not
make those scientific premises disappear. Observation data and instrument
error require separate V&V and cannot be deduced from field equations.

The Earth Challenge corpus records per-source status in
`geolean_core_theory_coverage.jsonl`. As of 8 December 2026, none of its
3,198 source records has a verified complete fundamental-law-to-paper-result
Lean derivation. The 79 detailed method packages are candidates for further
formalization, not completed proofs.
Eight corpus sources have retained partial GeoLean or native-proof bindings;
the coverage index identifies them without promoting them to complete theory.
Domain origins in that index remain `UNREVIEWED` until the source extent,
geometry and material interpretation have an original anchor. R292 is marked
`STATED` by its visually checked Figure 1 and Eq. (1); AI187 is marked `STATED`
by its visually checked Sections 2.1 and 2.5; AI150 is marked `STATED` by its
visually checked uniform Cartesian grid in Section 2.1. An implicit
domain such as "Earth approximated as homogeneous" must be labeled `inferred`
and retain the passage that warrants it. The algebraic theorem cannot by
itself validate that inference.

The Standard Model gauge fields, Einstein field equations, general
Schrödinger evolution, and general thermodynamic constitutive theories are
not formalized by these additions. Source-specific applications of them
remain open.

The source-specific `GeoLean.SeaIce.HydrostaticThickness` extension now proves
Fons et al. (2023) Eq. (1) equivalent to the integrated zero-vertical-force
balance on its stated floating snow/ice/water column, given nonzero gravity
and water-minus-ice density gap. This is one equation-level derivation. The
satellite retrieval, gridding, uncertainty and full paper theory remain open.

`GeoLean.Dynamics.AI187SurfaceEvolution` proves that AI187 Eq. (7) follows
from its Eqs. (1) and (2), the layer identity `zₛ = zᵦ + H`, and Eq. (5)'s
weathering definition. The exponential production, transport and weathering
terms remain explicitly declared model premises. This is a second
source-anchored equation subclaim, not a derivation of the coupled landscape
model from universal field laws or a whole-paper proof.

`GeoLean.Dynamics.AI150Continuity` binds the new rectangular finite-volume
ledger to AI150's original PDF p. 2, Eqs. (1) and (4). The theorem maps
depth, unit discharge, rainfall and infiltration to cell-integrated volume
and proves a boundary/source inventory balance. It leaves the paper's
second-order time integration, wet/dry treatment, ghost-cell implementation,
error estimates and observed-data V&V open.

`GeoLean.Dynamics.AI117AcousticEnergy` starts from AI117's visually checked
original PDF p. 8, Eq. (7), and proves a pointwise local energy/source
identity for its variable-speed two-dimensional acoustic equation. The
result supplies a simulator V&V invariant under stated smoothness and static
speed-field premises. A second theorem proves nonnegative local energy when
the squared wave-speed field is nonnegative. The paper's spatial extent,
boundaries, rock-physics
closures, inversion, measurements, numerical accuracy and whole-paper proof
remain open.
The Earth Challenge corpus separately replays a source-free, periodic
finite-difference energy control with a nonconservative adverse operator;
its numerical receipt is `runs/AI117-acoustic-energy-vv/result.json`.

`GeoLean.Geochemistry.WeatheringCO2Balance` formalizes two substitution steps
from a 2021 Nature Geoscience weathering article. Its original PDF physical
page 8 displays equations (17)–(21). The two checked theorems derive the
printed short-term and medium-term simplified CO₂ balances (19) and (21)
from the article's idealized balances (17), (20) and sulfate fraction (18),
provided the total carbonate-plus-silicate cation equivalents are nonzero.
Both theorem axiom inventories contain only the three standard Lean axioms.
The article's reaction stoichiometry, sulfate partition, carbonate-equilibrium
timescale, measured chemistry, and field applicability remain distinct
scientific premises. The corpus retains the original page, portable source,
and proof audit in `references/OA-GEO-W3141646501/weathering_co2_formal_subclaim.json`.

`GeoLean.Geochemistry.R087CIAIndex` formalizes R087's chemical index of
alteration from its visually inspected original PDF p. 11, Methods Eq. (1).
It proves nonnegativity and the 100 upper bound when molar oxide amounts
meet the declared sign and denominator conditions, and invariance under a
common nonzero molar-unit conversion. The oxide acquisition, silicate CaO*
correction, empirical temperature regression, and HadCM3L chain are open.
The Earth Challenge corpus binds the PDF, rendered page, methods and
portable Lean source in `references/R087/formal_vv_subclaim.json`.

`GeoLean.Statistics.R032TsunamiNRMS` formalizes R032's observed-versus-
simulated amplitude NRMS from its visually inspected original PDF p. 14,
Methods Eq. (12). It proves finite-index residual and observation-spread
energy scale identities, then proves NRMS invariant under a common positive
amplitude-unit conversion when the observation spread is nonzero. The
earthquake source, wave propagation, gauge correction, held-out split and
forecast accuracy remain open. The corpus source receipt is
`references/R032/formal_vv_subclaim.json`.

`GeoLean.Dynamics.OpenSWPCMomentumControl` binds the OpenSWPC seismic
simulator paper's original physical PDF p. 3, Methods Eq. (1), to an
independent three-dimensional finite-volume momentum control. Cell inventory
is density times component velocity times volume; signed stress-traction
face terms and volume-integrated body force drive the update. The first
theorem retains all six face totals; the second removes internal y/z faces
only under declared mesh-matching contracts. Static density over a step,
face geometry, the generalized Zener constitutive memory equations, the
author's staggered-grid FDM, and observed-earth V&V remain open. The source
page and portable Lean code are bound in
`references/OA-GEO-W2738226874/openswpc_momentum_formal_subclaim.json`.
