# Retained fixed-count campaign ledger

The archive retains the exact SQLite database and accompanying JSON report
from SciCert commit `70bedd863f9854d7c922280b2efc7a35a4ca5fca` at
`release/e2e-geoscience/66aba3fbecc06c122f5a815f491b41f51c7c2769-installed-replay/pass1/output/`.
The GeoLean runner selects their recorded SHA-256 digests and opens the
database as immutable. It derives the typed projection from the frozen
declaration, stored runs, exposure and feedback records, and event payloads.

This is the historical study ledger with 768 declared slots. It has its
own protocol and acquisition records. [Replay procedure](../../../docs/proof-environment.md#retained-fixed-count-campaign-lineage)
