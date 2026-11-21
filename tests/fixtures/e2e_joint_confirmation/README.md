# Retained joint confirmation inputs

The original registration and five files in `retained-record.tar.gz` come
from SciCert commit `70bedd863f9854d7c922280b2efc7a35a4ca5fca`.
`registration.json`, `attempt.json`, `collection.json` and `report.json`
are exact bytes from `release/e2e-geoscience/2026-11-19-joint-confirmation/`.
`protocol.json` and `fit-request.json` retain the exact bytes of
`examples/e2e_geoscience/protocol.json` and
`examples/e2e_geoscience/coupled_diffusion/linked_fossils_request.json`.
The replay measures each file against its selected digest before loading it.

These files identify the retained 17-byte-row procedure and its own
frozen branch values. The collection includes the single original tape.
The archive supplies development replay evidence for this procedure.
It does not supply independent acquisition evidence or the shared-FEM
candidate's original inputs.

[Replay command and scope](../../../docs/proof-environment.md#retained-joint-confirmation)
