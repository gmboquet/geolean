# Registered forcing development inputs

The six files in `development-inputs.tar.gz` exercise the registered FEM
publication checker. Their raw SHA-256 digests are in [identities.json](identities.json).
The registration and affine model preserve the original source bytes from
the SciCert controlled study. The producer states and 32-step schedule come
from the retained history recorded at SciCert commit `a7d57c3c9`.

The GeoLean fixture assembles the registered two-cell load `[1, 2]` on the
original mixed-boundary square. The discrete solution is `1/3` at the free
vertex, with candidate `1/6`, coordinate radius `1/6`, and discrete output
`1/12`. Its continuum quantity of interest lies in `[-47/24, 49/24]`. The
registration maps that interval to the slow derivative at gain `1/2500`.
The new history uses a symmetric forcing radius `49/60000`. Each archived
forcing error scales by the ratio of the new radius to the old radius `2`.
The numerical errors and output centers come from the retained producer.
The replay verifies each recomputed stage and readout against the new
publication.

This fixture supplies local GeoLean evidence for the six-document proof
interface. SciCert candidate delivery, independent host approval, and
full inverse-UQ replay remain separate work-plan dependencies.

The [local replay record](../../../release/formal-handoffs/GL-E2E-COUPLED-DYNAMICS/local-registered-publication.json)
identifies each original document, the generated proof and compiled object,
and the eight named axiom results.
