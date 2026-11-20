# Retained forced history

`retained-history.json` contains the exact bytes of the `history` member in
`result.json` from SciCert commit `a7d57c3c9`, in
`release/parallel-runs/PP10/pilot-integration/2026-11-20-fem-forcing/artifacts.tar.gz`.
The outer report SHA-256 is
`449ab9483d0426c1aefb9be29b9c57534b8969e4c30951a063d4490c89ebdb81`.
The extracted member has 165,332 bytes and SHA-256
`bfe10d455062a3e9e194373836ed29c22e43f1ed7e335090bdcd7e07d2a5e53e`.

The record has 32 macrosteps and uses the legacy declared forcing interval
`[-1, 3]`. Its host disposition is open because the maximum output enclosure
radius exceeds `1/10`. The registered FEM adapter and its forcing record are
separate inputs to the current controlled study.
