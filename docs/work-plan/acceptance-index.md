# Acceptance and task index

This index covers every work item and named check in the pinned [SciCert ledger](../../provenance/scicert-plan/release/work-items.json). Use the [package instructions](packages.md) for GeoLean implementation details. The task register supplies a dependency-ordered list and the exact instructions for each task ID.

```sh
python3 tools/work_plan.py list W42
python3 tools/work_plan.py show W42-E2E01-T02-FIXTURE
python3 tools/work_plan.py list DISPATCH-LANG
```

Select a row with no named checks using its `-BASE` tasks. Check scenario IDs come from the ledger. For the 48 controlled study scenarios with no upstream ID, the register assigns `-T01`, `-T02`, and `-T03` in recorded order. The full scenario, expected result and planned suite are shown by `show`.

To read an exact work or check record directly from the pinned ledger, run the following from the GeoLean root. Change the ID as needed.

```sh
jq --arg id W42-E2E01 '.[] | (., .acceptance_checks[]?) | select(.id == $id)' \
  provenance/scicert-plan/release/work-items.json
```

## PP01

[Original assignment](../../provenance/scicert-plan/docs/work-packages/01.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W01` · Freeze protocol and source inventory | None | `W01-BASE` uses the work-level acceptance |
| `W04` · First-order type checker | `W01`, `W03` | `W04-A01` |
| `W38` · General scientific types and model-defined targets | `W04`, `W06` | `W38-A01`, `W38-A02`, `W38-A03`, `W38-A04`, `W38-A05`, `W38-SCI01`, `W38-E2E01`, `W38-PIL01`, `W38-LANG01` |

## PP02

[Original assignment](../../provenance/scicert-plan/docs/work-packages/02.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W02` · Bounded canonical decoder | `W01` | `W02-A01` |
| `W03` · Typed object resolver and graph | `W02` | `W03-A01` |
| `W06` · Data-to-proposition binding | `W03`, `W04`, `W05` | `W06-BASE` uses the work-level acceptance |
| `W07` · Assumption and trust closure | `W06` | `W07-A01` |
| `W14` · Public verifier API and outcomes | `W03`, `W04`, `W06` | `W14-BASE` uses the work-level acceptance |
| `W21` · Sparse statistical integration fixture | `W09`, `W10`, `W11`, `W12`, `W13`, `W14` | `W21-BASE` uses the work-level acceptance |
| `W35` · Surface language frontend | `W04`, `W06`, `W14` | `W35-BASE` uses the work-level acceptance |
| `W39` · One source language and mechanized source-to-claim correspondence | `W38`, `W02`, `W03`, `W07` | `W39-A01`, `W39-A02`, `W39-A03`, `W39-A04`, `W39-LANG01`, `W39-LANG02`, `W39-LANG03` |
| `W48` · Unified production checker frontend and certificate receipts | `W40`, `W41`, `W42`, `W43`, `W44`, `W45`, `W46`, `W47`, `W14`, `W35` | `W48-A01`, `W48-A02`, `W48-A03`, `W48-A04`, `W48-A05`, `W48-RSI01`, `W48-RSI02`, `W48-SCI01`, `W48-E2E01`, `W48-USE01`, `W48-PIL01`, `W48-PIL02`, `W48-LANG01` |

## PP03

[Original assignment](../../provenance/scicert-plan/docs/work-packages/03.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W08` · Exact arrays and CSR | `W02`, `W03` | `W08-A01` |
| `W09` · SPD stability and residual theorem | `W05`, `W06`, `W08` | `W09-A01` |
| `W10` · QoI and pointwise enclosure | `W09` | `W10-A01` |
| `W12` · Exact exponential witness | `W05`, `W06` | `W12-A01` |
| `W23` · Mixle numerics extraction | `W08`, `W09` | `W23-BASE` uses the work-level acceptance |
| `W25` · FEM reliability feasibility | `W09` | `W25-BASE` uses the work-level acceptance |
| `W41` · Rigorous arithmetic and general solver error certificates | `W38`, `W08`, `W09`, `W10`, `W12`, `W23` | `W41-A01`, `W41-A02`, `W41-A03`, `W41-A04`, `W41-PIL01` |
| `W42` · General multidimensional FEM and verified refinement | `W41`, `W25` | `W42-A01`, `W42-A02`, `W42-A03`, `W42-A04`, `W42-SCI01`, `W42-E2E01`, `W42-PIL01` |

## PP04

[Original assignment](../../provenance/scicert-plan/docs/work-packages/04.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W26` · Mixle simulation and code-qualification adapters | `W01` | `W26-BASE` uses the work-level acceptance |
| `W29` · Nonlinear/time/coupling research | `W25` | `W29-BASE` uses the work-level acceptance |
| `W43` · Validated nonlinear transient and coupled simulation profiles | `W42`, `W29`, `W26` | `W43-A01`, `W43-A02`, `W43-A03`, `W43-SCI01`, `W43-SCI02`, `W43-SCI03`, `W43-E2E01`, `W43-PIL01`, `W43-LANG01` |

## PP05

[Original assignment](../../provenance/scicert-plan/docs/work-packages/05.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W11` · Bounded-mean theorem | `W05`, `W07` | `W11-A01` |
| `W13` · Events, composition and reports | `W07`, `W10`, `W11`, `W12` | `W13-BASE` uses the work-level acceptance |
| `W24` · Mixle statistical and UQ adapters | `W11`, `W13`, `W18` | `W24-BASE` uses the work-level acceptance |
| `W30` · Dependent/adaptive/rare-event statistics | `W13`, `W16` | `W30-BASE` uses the work-level acceptance |
| `W44` · General statistical laws procedures and selection-safe coverage | `W38`, `W11`, `W13`, `W24`, `W30` | `W44-A01`, `W44-A02`, `W44-A03`, `W44-A04`, `W44-RSI01`, `W44-SCI01`, `W44-E2E01`, `W44-PIL01`, `W44-LANG01` |

## PP06

[Original assignment](../../provenance/scicert-plan/docs/work-packages/06.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W31` · Posterior/OUQ/global bounds | `W13` | `W31-BASE` uses the work-level acceptance |
| `W45` · Forward inverse and robust uncertainty certificates | `W41`, `W44`, `W31` | `W45-A01`, `W45-A02`, `W45-A03`, `W45-SCI01`, `W45-SCI02`, `W45-E2E01`, `W45-PIL01` |

## PP07

[Original assignment](../../provenance/scicert-plan/docs/work-packages/07.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W18` · Validation, observation and score profiles | `W01`, `W04` | `W18-BASE` uses the work-level acceptance |
| `W32` · Physical discrepancy and causal scope | `W18`, `W19` | `W32-BASE` uses the work-level acceptance |
| `W46` · Quantitative ASCI validation and intended-use qualification | `W38`, `W18`, `W19`, `W32` | `W46-A01`, `W46-A02`, `W46-A03`, `W46-A04`, `W46-RSI01`, `W46-RSI02`, `W46-RSI03`, `W46-SCI01`, `W46-SCI02`, `W46-E2E01`, `W46-PIL01`, `W46-LANG01` |
| `W47` · Scientific assumption authority identifiability and target transport | `W39`, `W44`, `W46`, `W32` | `W47-A01`, `W47-A02`, `W47-A03`, `W47-A04`, `W47-RSI01`, `W47-SCI01`, `W47-E2E01`, `W47-PIL01` |

## PP08

[Original assignment](../../provenance/scicert-plan/docs/work-packages/08.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W15` · Certified campaign state machine and durable log | `W03`, `W14` | `W15-BASE` uses the work-level acceptance |
| `W16` · Atomic selection-family ledger | `W15` | `W16-BASE` uses the work-level acceptance |
| `W17` · Commitment and origin evidence | `W15`, `W16` | `W17-BASE` uses the work-level acceptance |
| `W19` · Qualification policy engine | `W13`, `W17`, `W18` | `W19-BASE` uses the work-level acceptance |
| `W20` · Cache, revocation and incidents | `W14`, `W19` | `W20-BASE` uses the work-level acceptance |
| `W37` · Ecosystem integration and profile governance | `W23`, `W24`, `W26`, `W28`, `W34` | `W37-BASE` uses the work-level acceptance |
| `W40` · Executable profile admission and extension lifecycle | `W39`, `W19` | `W40-A01`, `W40-A02`, `W40-A03`, `W40-A04`, `W40-A05`, `W40-RSI01`, `W40-E2E01`, `W40-PIL01`, `W40-PIL02`, `W40-LANG01` |
| `W49` · Sampling provenance and federated certified campaigns | `W40`, `W15`, `W16`, `W17`, `W30` | `W49-A01`, `W49-A02`, `W49-A03`, `W49-A04`, `W49-RSI01`, `W49-RSI02`, `W49-E2E01`, `W49-USE01`, `W49-PIL01`, `W49-PIL02`, `W49-LANG01` |

## PP09

[Original assignment](../../provenance/scicert-plan/docs/work-packages/09.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W05` · Proof environment bootstrap | `W01` | `W05-BASE` uses the work-level acceptance |
| `W33` · Large-instance proof performance | `W21` | `W33-BASE` uses the work-level acceptance |
| `W50` · Hardened portable runtime and reproducible trust closure | `W05`, `W14`, `W20`, `W33` | `W50-A01`, `W50-A02`, `W50-A03`, `W50-A04`, `W50-RSI01`, `W50-SCI01`, `W50-E2E01`, `W50-PIL01`, `W50-LANG01` |

## PP10

[Original assignment](../../provenance/scicert-plan/docs/work-packages/10.md)

| Work item | Work prerequisites | Acceptance check IDs |
| --- | --- | --- |
| `W22` · Adversarial and differential suite | `W02`, `W04`, `W13`, `W16`, `W19` | `W22-BASE` uses the work-level acceptance |
| `W27` · Physlib/SciLean qualification experiment | `W05`, `W06` | `W27-BASE` uses the work-level acceptance |
| `W28` · Earth verification-profile conformance | `W18`, `W19` | `W28-BASE` uses the work-level acceptance |
| `W34` · Core verifier packaging and release audit | `W20`, `W22`, `W33` | `W34-BASE` uses the work-level acceptance |
| `W36` · Literature-and-proof soundness review | `W13`, `W19`, `W22`, `W34` | `W36-BASE` uses the work-level acceptance |
| `W51` · Code verification and method qualification for external producers | `W40`, `W42`, `W43`, `W26`, `W27` | `W51-A01`, `W51-A02`, `W51-A03`, `W51-A04`, `W51-A05`, `W51-RSI01`, `W51-SCI01`, `W51-E2E01`, `W51-USE01`, `W51-PIL01`, `W51-LANG01` |
| `W52` · Earth conformance coverage and real cross-project acceptance cases | `W37`, `W48`, `W49`, `W51`, `W28` | `W52-A01`, `W52-A02`, `W52-A03`, `W52-A04`, `W52-RSI01`, `W52-RSI02`, `W52-SCI01`, `W52-SCI02`, `W52-E2E01`, `W52-E2E02`, `W52-USE01`, `W52-USE02`, `W52-USE03`, `W52-PIL01`, `W52-PIL02`, `W52-PIL03`, `W52-PIL04`, `W52-PIL05`, `W52-PIL06`, `W52-LANG01` |
| `W53` · Complete open source distribution and conformance release | `W34`, `W48`, `W49`, `W50`, `W51`, `W22` | `W53-A01`, `W53-A02`, `W53-A03`, `W53-A04`, `W53-RSI01`, `W53-SCI01`, `W53-E2E01`, `W53-USE01`, `W53-PIL01`, `W53-PIL02`, `W53-LANG01` |
| `W54` · Integrated literature-and-proof soundness and scientific validation | `W36`, `W52`, `W53` | `W54-A01`, `W54-A02`, `W54-A03`, `W54-RSI01`, `W54-RSI02`, `W54-SCI01`, `W54-SCI02`, `W54-E2E01`, `W54-USE01`, `W54-PIL01`, `W54-LANG01` |
| `W55` · Full-project acceptance and completion decision | `W01`, `W02`, `W03`, `W04`, `W05`, `W06`, `W07`, `W08`, `W09`, `W10`, `W11`, `W12`, `W13`, `W14`, `W15`, `W16`, `W17`, `W18`, `W19`, `W20`, `W21`, `W22`, `W23`, `W24`, `W25`, `W26`, `W27`, `W28`, `W29`, `W30`, `W31`, `W32`, `W33`, `W34`, `W35`, `W36`, `W37`, `W38`, `W39`, `W40`, `W41`, `W42`, `W43`, `W44`, `W45`, `W46`, `W47`, `W48`, `W49`, `W50`, `W51`, `W52`, `W53`, `W54` | `W55-A01`, `W55-A02`, `W55-A03`, `W55-RSI01`, `W55-SCI01`, `W55-PIL01`, `W55-PIL02`, `W55-LANG01` |
