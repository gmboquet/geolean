# GeoLean formal work by package

Use the [handoff index](acceptance-index.md) for exact check and consumer
IDs. The corresponding W rows and source references describe the system's
acceptance contract. GeoLean changes are confined to its proof definitions,
verifier-owned proof code, formal tests, library and runtime.

| Canonical package | Formal implementation and completion evidence |
| --- | --- |
| PP01 | Build exact type/target denotations and nonvacuity in [Scientific](../../lean/GeoLean/Scientific). Prove unit, measure, coordinate, time and scale meaning for the admitted context. Audit the reconstructed target and reject mismatched model, type or support. |
| PP02 | Prove source encoding, resolver and target correspondence in [Wire](../../lean/GeoLean/Wire) and [Proof](../../lean/GeoLean/Proof). Formalize the admitted [language](../../lean/GeoLean/Language), execution semantics and lowering rules or sound translation validators. Export source and theorem identities and check a changed input or trace. |
| PP03 | Prove the requested exact numerical decisions, residual and stable operator/QoI bounds and finite element/refinement/error witnesses. Use [SolverCertificates](../../lean/GeoLean/General/SolverCertificates.lean) and [FEM](../../lean/GeoLean/FEM), checking the exact model, operator, mesh and assumptions. |
| PP04 | Formalize local and accumulated [Dynamics](../../lean/GeoLean/Dynamics) and [Coupling](../../lean/GeoLean/Coupling) bounds, transfers, conservation and premise limits. Check the modeled trajectory, forcing, exchanges and time domains. |
| PP05 | Prove [Statistics](../../lean/GeoLean/Statistics) and event calculations for stated laws, procedures, risk, support and dependence. Audit stopping and all execution premises in the exact formal result. |
| PP06 | Prove [UQ](../../lean/GeoLean/UQ) forward and inverse receipts, continuous normalizers and robust bounds with scoped alternatives and conserved error/risk terms. Verify the requested law and premises. |
| PP07 | Prove [Validation](../../lean/GeoLean/Validation) and [Historical](../../lean/GeoLean/Historical) implications under explicit chronology, observation and calibration hypotheses. Use authority and transport theorems for identifiable and set-valued conclusions. |
| PP08 | Verify the applicable formal method and protocol invariants in [AuthorityEffects](../../lean/GeoLean/General/AuthorityEffects.lean) and [RecordedRun](../../lean/GeoLean/RecordedRun.lean). Expose exact assumptions to SciCert's profile/custody owners. |
| PP09 | Implement the [owned replay runtime](../../geolean/core/owned_kernel.py), [library identity and cache](../../geolean/core/owned_library.py), proof-layer resource policy and approved standalone bundles. Audit compiler, import, source, object and allowed axiom identity. |
| PP10 | Reconstruct admissible formal witness inputs using [Foundation](../../lean/GeoLean/Foundation), supply the named roots for demonstrations and review, and record the formal packages and remaining premises. |

Use `python3 tools/work_plan.py list GL-W38` or another exact family to
select one task and read its prerequisites and proof-specific output.
