# Upstream proof provenance

`upstream-proof-sources.tar.gz` preserves Lean source files and selected proof-specific records from SciCert commit `70bedd863f9854d7c922280b2efc7a35a4ca5fca`. It includes the original Lean library and examples, semantic bridge experiments, generated proofs, content-addressed proof attachments, and retained verification and language handoff records. The archive preserves file names and bytes for comparison with existing receipts.

[The source manifest](../provenance/source.json) records the archive digest and maps standalone Lean paths to their upstream paths and digests. `SHA256SUMS` covers every archived file. To inspect the archive and verify the extracted contents from the repository root:

```sh
directory=$(mktemp -d)
tar -xzf archive/upstream-proof-sources.tar.gz -C "$directory"
(cd "$directory" && shasum -a 256 -c -) < archive/SHA256SUMS
```

Use the `lean/` tree for current development. The archive is kept outside Lake's source tree. Historical reports describe the original check context.
