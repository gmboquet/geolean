# Proof environment and replay

Lake provides the development build. If you already have compiled GeoLean and dependency objects on `LEAN_PATH`, `python3 tools/check_lean.py --lean "$LEAN"` runs the fixture and axiom checks with that compiler. The replay API in `geolean.core` also supports an independently pinned dependency environment for checking verifier-owned proof templates. It inventories the selected compiler and import closure, binds replays to their sources and outputs, and checks the named axiom reports. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Use a Lean project with the dependency tree populated in `.lake/packages`. Export the compiler and dependency environment with the following command. Set `LEAN` to the path of the actual Lean executable in its toolchain and `BUNDLE` to a new directory outside that project and toolchain.

```sh
python3 tools/proof_environment.py export --lean "$LEAN" --project . --destination "$BUNDLE"
```

Record the manifest SHA-256 in independent host configuration. Pass that approved digest as `APPROVED_SHA256` when verifying the bundle.

```sh
python3 tools/proof_environment.py verify --bundle "$BUNDLE" --expected "$APPROVED_SHA256"
```

The Python class `geolean.core.lean_bridge.LeanInstallation` uses the approved bundle's `data` directory, manifest and digest. Point it at the compiler in `data/toolchain/bin/lean` and dependency directory in `data/project/.lake/packages`. The function `geolean.core.owned_kernel.check_owned_source` checks a trusted template against that installation and returns source, compiler, object, and axiom identities. Trusted callers supply the Lean template and expected declaration names. Keep producer input as structured data when generating a proof.

`tools/bootstrap_dependencies.py` can populate a new dependency project from the checksum-pinned source archives in [the dependency lock](../provenance/lean-archive-sources.json). Its `--help` lists offline archive seeds and optional precompiled caches.

A replay establishes the formal proposition checked by Lean with the stated hypotheses and imported foundations. An empirical application still requires evidence for its premises.
