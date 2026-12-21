# GeoLean

[Reusable mathematical modules and the scope of historical evidence](docs/mathematical-library.md)

<img src="docs/assets/logos/geolean-logo.png" alt="GeoLean logo" width="440">

GeoLean is a Lean 4 library for formal verification of scientific computations and claims. It provides definitions and theorems for numerical error, finite element methods, coupled dynamics, probability, uncertainty, and the correspondence between computational source and mathematical claims. The corresponding assumptions appear in the Lean statements.

The [GeoLean tutorial](docs/guide.md) starts with a Lean conservation proof
and follows a geoscience study through numerical verification, uncertainty,
observation-based validation, and replay.

The [Earth Challenge proof-relationship plan](docs/earth-challenge-proof-relationship-plan.md)
indexes source-to-physics obligations across the external geoscience corpus.
Its per-paper routes distinguish source-checked partial theory from topic-only
candidates, and its shared graph lists the fundamental, continuum, closure,
approximation, and numerical dependencies that GeoLean must prove or discharge.

`GeoLean.Continuum.OrientedMeshConservation` proves that signed transfers
cancel on any finite directed cell mesh. It also derives a global inventory
balance from explicit local balances, handles changing cell volumes, and bounds
the global defect by supplied cellwise residual tolerances. The source-specific
mesh, physical field law,
material closure, boundary conditions, units and tolerance evidence remain
premises for each scientific application.

## Computational geoscience

Import `GeoLean.ComputationalGeoscience` for the full collection, or start with a field module.

| Scientific question | Lean entry point |
| --- | --- |
| How do molecular energies, reaction paths, and rate laws constrain reactions? | [Molecular kinetics](lean/GeoLean/Geochemistry/MolecularKinetics.lean) |
| How do isotope inventories and exchange models constrain measured ratios? | [Isotope geochemistry](lean/GeoLean/Geochemistry/IsotopeGeochemistry.lean) |
| How do reactions and boundary fluxes change storage in porous media? | [Reactive transport](lean/GeoLean/Geochemistry/ReactiveTransport.lean) |
| Which elastic moduli follow from P- and S-wave slownesses? | [Elastic well logs](lean/GeoLean/Geophysics/ElasticWellLogs.lean) |
| How are forecasts, classifications, and segmentations scored? | [Statistical learning](lean/GeoLean/Statistics/MachineLearning.lean) |

The theorem names follow the scientific topic. For example, use
[carbonate diagenesis](lean/GeoLean/Geochemistry/ReactiveTransport/CarbonateDiagenesis.lean)
to bound the moles of dolomite formed from the available magnesium. This
balance assumes one mole of magnesium per mole of dolomite and includes
all inputs in the initial inventory and delivered amount.

```lean
import GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

open GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

example {initial delivered dolomite remaining : ℝ}
    (nonneg : 0 ≤ remaining)
    (balance : initial + delivered = dolomite + remaining) :
    dolomite ≤ initial + delivered :=
  reflux_magnesium_limits_replacement nonneg balance
```

Use [pressure relaxation](lean/GeoLean/Hydrogeology/PressureRelaxation.lean)
to compare continuous and implicit responses, [isotope inventories](lean/GeoLean/Geochemistry/IsotopeGeochemistry/IsotopeInventories.lean)
for heavy and light species balances, and [forecast evaluation](lean/GeoLean/Statistics/ForecastEvaluation.lean)
for the effect of pooling on scores. Existing import paths remain valid.
The subject aliases reuse the original proofs and count once in a proof audit.

For a new dataset, supply your own observation bounds and model assumptions.
The [pressure tests](lean/GeoLean/Hydrogeology/PressureObservations.lean)
use arbitrary time spacing and error tolerance. The [storage tests](lean/GeoLean/Geochemistry/ReactiveTransport/StorageObservations.lean)
separate inventory closure from mass-basis conversion.
[Isotope fractionation](lean/GeoLean/Geochemistry/IsotopeGeochemistry/FractionationConstraints.lean)
relates observed contrasts to reaction rates, while
[forecast identifiability](lean/GeoLean/Statistics/ForecastIdentifiability.lean)
bounds the error forced by two possible futures with identical histories.
The [SciCert Core field catalog](../scicert-core/reference/geoscience/computational/README.md)
connects the proofs to input conditions, measurements and unresolved claims
in a sibling checkout.

For the Mt. Simon study, the [radial field budget](lean/GeoLean/Hydrogeology/MtSimon/CarbonBudget.lean)
sets out the domain, initial inventory, and boundary fluxes. It imports the
[local conservation law](lean/GeoLean/Continuum/LocalFieldToCellBalance.lean).
The [mesh budget](lean/GeoLean/Hydrogeology/MtSimon/MeshBudget.lean) combines
the field result with cell balances and bounds the error in retained carbon.

## Build and check

Install Lean through Elan. This repository pins Lean 4.24.0 and the exact Mathlib and transitive dependency revisions.

```sh
lake exe cache get
lake build
python3 tools/check_lean.py
```

The cache command fetches precompiled Mathlib dependencies and the upstream ProofWidgets release. Lake can also build the dependencies from source. The check command requires Python 3.11 or later. It builds the library and examples, checks valid proofs, confirms rejection of deliberately invalid proof attempts, and audits the named declarations in [AxiomAudit.lean](tests/lean/AxiomAudit.lean).

Install `pytest` and `cryptography` to run the Python runtime tests with
`python3 -m pytest -q tests`.

## CI and source delivery

The [GitLab pipeline](.gitlab-ci.yml) runs the Lean proof and axiom checks
and the Python runtime suite on branch pushes and merge requests. It uses the
Lean version in [lean-toolchain](lean-toolchain).

A version tag such as `v0.1.0` runs both checks before publishing a source
archive to the project's GitLab Package Registry under `geolean`. The
archive is built from the exact tagged Git tree. The publishing job also
retains the archive and its SHA-256 checksum as job artifacts. The pipeline
uses a Linux container runner and the project's Package Registry.

## Lean reference

The [docbuild project](docbuild/lakefile.toml) inherits the root Lean 4.24.0
toolchain, shares the root dependency directory, and pins `doc-gen4` in its
own Lake manifest. Building `doc-gen4` requires a C compiler on macOS and
Linux. From the repository root, generate the reference for `GeoLean` and
its transitive imports.

```sh
lake exe cache get
DOCGEN_SRC=file lake -d docbuild build GeoLean:docs
python3 -m http.server --bind 127.0.0.1 --directory docbuild/.lake/build/doc 8000
```

Open [the local reference](http://127.0.0.1:8000/) to browse and search the
generated pages. `DOCGEN_SRC=file` generates local source URLs and works in a
checkout without a GitHub `origin`. The documentation target follows the
[standalone import list](lean/GeoLean.lean).

After changing the root dependency lock, refresh the documentation manifest
with `MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d docbuild update geolean`. When
upgrading Lean, also update the `doc-gen4` pin and refresh both dependencies
with `MATHLIB_NO_CACHE_ON_UPDATE=1 lake -d docbuild update geolean doc-gen4`.

## Source

- [Lean library](lean/GeoLean.lean) and [examples](lean/GeoLeanExamples.lean)
- [Proof fixtures](tests/lean) and [additional theorem examples](tests/fixtures)
- [Proof environment and replay](docs/proof-environment.md)
- [Source provenance](provenance/source.json)

`import GeoLean` loads the standalone core. The `lean/GeoLean/` tree also includes the upstream research modules. Import those individually as needed. [The research import list](lean/GeoLean/Research.lean) preserves the full upstream selection, which contains work-in-progress proofs with known elaboration errors.

Some Lean decoders retain their historical wire-format identifiers so existing input records remain interpretable. The standalone Lean modules use `GeoLean`, and the Python replay package uses `geolean`.

SciCert uses GeoLean's proof library and replay tools. GeoLean's standalone
build and proof fixtures run from this repository. To replay a particular
SciCert candidate, select the application's exact request, scientific inputs,
and producer witness with their recorded digests. GeoLean checks the named
formal claims against those bytes. SciCert consumes the resulting audited
evidence alongside its own scientific validation.

Use `python3 tools/work_plan.py status` for the GeoLean development register.
The [development handoff policy](docs/implementation-placeholders.md) keeps
standalone progress independent of downstream application validation.

The [wire library](lean/GeoLean/Wire/CanonicalCompleteness.lean) proves completeness of bounded strict JSON parsing and proves that canonical bytes determine the accepted JSON meaning. The [selected-root graph checker](lean/GeoLean/Wire/Graph/GeneratedView.lean) checks typed reference resolution, reachability, acyclicity and inventory binding. It produces hash requests over the exact canonical preimages. Digest confirmation and scientific payload validation are separate obligations for consumers of the graph.

Licensed under the [MIT License](LICENSE). Upstream license notices are in [LICENSES](LICENSES).
