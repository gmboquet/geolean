# GeoLean

GeoLean is a Lean 4 library for formal verification of scientific computations and claims. It provides definitions and theorems for numerical error, finite element methods, coupled dynamics, probability, uncertainty, and the correspondence between computational source and mathematical claims. The corresponding assumptions appear in the Lean statements.

## Build and check

Install Lean through Elan. This repository pins Lean 4.24.0 and the exact Mathlib and transitive dependency revisions.

```sh
lake exe cache get
lake build
python3 tools/check_lean.py
```

The cache command fetches precompiled Mathlib dependencies and the upstream ProofWidgets release. Lake can also build the dependencies from source. The check command requires Python 3.11 or later. It builds the library and examples, checks valid proofs, confirms rejection of deliberately invalid proof attempts, and audits the named declarations in [AxiomAudit.lean](tests/lean/AxiomAudit.lean). Run the Python runtime tests with `python3 -m pytest`.

## Source

- [Lean library](lean/GeoLean.lean) and [examples](lean/GeoLeanExamples.lean)
- [Proof fixtures](tests/lean) and [additional theorem examples](tests/fixtures)
- [Proof environment and replay](docs/proof-environment.md)
- [GeoLean work plan](docs/work-plan.md)
- [Source provenance](archive/README.md)

`import GeoLean` loads the standalone core. The `lean/GeoLean/` tree also includes the upstream research modules. Import those individually as needed. [The research import list](lean/GeoLean/Research.lean) preserves the full upstream selection, which contains work-in-progress proofs with known elaboration errors.

Some Lean decoders retain their historical wire-format identifiers so existing input records remain interpretable. The standalone Lean modules use `GeoLean`, and the Python replay package uses `geolean`.

The [wire library](lean/GeoLean/Wire/CanonicalCompleteness.lean) proves completeness of bounded strict JSON parsing and proves that canonical bytes determine the accepted JSON meaning. The [selected-root graph checker](lean/GeoLean/Wire/Graph/GeneratedView.lean) checks typed reference resolution, reachability, acyclicity and inventory binding. It produces hash requests over the exact canonical preimages. Digest confirmation and scientific payload validation are separate obligations for consumers of the graph.

Licensed under the [MIT License](LICENSE). Upstream license notices are in [LICENSES](LICENSES).
