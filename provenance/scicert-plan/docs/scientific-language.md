# SciCert scientific language specification

Document: SCL-1.0-DRAFT-6. Date: 2026-11-13.

Status: required design baseline. This document does not declare an implemented language release.
The source version in this document is `1.0`.
The historical experimental source version `0.1` remains supported.
An [experimental 1.0 profile](../examples/language_v1/README.md) implements a bounded subset of these semantics.
Full 1.0 conformance and verified compilation remain unestablished.

The writing basis is ASD-STE100, Issue 9.
The prose uses short sentences, active constructions, and consistent technical terms.
Section 26 defines the technical terms for this document.
Code, mathematical notation, and identifiers keep their technical forms.
An independent review of full STE conformity remains required.

## 1. Purpose and authority

**SCL-001.** SciCert must let a scientist describe a complete scientific investigation in readable source.
The investigation must connect the applicable computation, mathematics, statistics, observations, and stated use.
The scientist must not need to write certificate JSON or Lean for normal use.

**SCL-081.** SciCert must provide a common scientific language and certification system across scientific disciplines.
Its scope includes astronomy, biology, chemistry, physics, Earth science, engineering, and mathematical science.
The scope also includes other disciplines that use explicit models, observations, experiments, or statistical inference.
Earth Challenge is the first complete application portfolio, not a restriction on the core language.

The core must not require an Earth task identifier, geological clock, spatial mesh, or conservation law for every study.
Discipline-specific concepts belong in typed, versioned libraries and admitted profiles.
The same claim and evidence rules must apply across disciplines.
Support for a discipline must identify its admitted methods, regimes, and evidence requirements.
Extensibility alone must not be reported as demonstrated support for every scientific problem.
Section 27 defines the required submission routes and verification aspects across these disciplines.

### 1.1 ASCI basis and SciCert responsibilities

**SCL-082.** Each study must use an explicit assurance plan based on the applicable ASCI verification and validation principles.
The plan must distinguish code verification, solution verification, physical validation, uncertainty, and assessment for the stated use.
These distinctions follow the [Sandia V&V approach](https://www.sandia.gov/asc/advanced-simulation-and-computing/verification-validation/).
SciCert adds formal mathematics, checked compilation, statistical guarantees, evidence custody, and RSI decisions.
Those additions are SciCert requirements; they are not claims of compliance with an external ASCI certification standard.
The following table defines SciCert's required assurance interface.

| Assurance element | Required source meaning and evidence |
| --- | --- |
| Intended use | State the question, quantity, population or system, regimes, useful accuracy, and decision criteria. |
| Conceptual model | State relevant processes, assumptions, omitted mechanisms, and the reasons for each simplification. |
| Phenomena assessment | Rank important processes and their evidence gaps for the intended use. |
| Validation hierarchy | Connect component, coupled subsystem, and complete-system evidence where those levels apply. |
| Code verification | Check that the actual implementation represents its declared algorithms and mathematical model. |
| Solution verification | Quantify the applicable errors in the actual calculation and its requested quantities. |
| Validation | Compare with appropriate independent observations through a stated measurement and discrepancy model. |
| Uncertainty | Propagate numerical, parameter, measurement, model, sampling, and selection uncertainty without double counting. |
| Adequacy assessment | Apply independently adopted criteria to the complete applicable evidence for the stated use. |

The phenomena assessment and validation hierarchy must expose important processes without adequate evidence.
A component success must not replace a required coupled-system assessment.
Calibration must remain distinct from independent validation.
Code agreement alone does not establish either physical validity or a rigorous solution error bound.
The report must distinguish proved bounds, estimates, diagnostic comparisons, and independently reviewed empirical support.

A plan can mark a layer not applicable only through a justified, policy-approved applicability decision.
For example, a pure mathematical theorem requires no physical observation comparison.
An observational study still requires verification of its data processing and statistical computations.
A missing applicable layer must not become a not-applicable declaration.
The principles must be adapted to the study, not forced through an invented simulation.

The original [ASCI validation methodology](https://www.sandia.gov/research/publications/details/general-concepts-for-experimental-validation-of-asci-code-applications-2002-03-01/)
provides the historical basis for the validation planning approach.
The universal scientific scope in this specification is a project design requirement.

SciCert is the complete scientific certification system.
GeoLean is its Lean formal verification subsystem.
GeoLean checks formal obligations under explicit assumptions.
SciCert also checks the execution record and the applicable scientific evidence.
A mathematical proof does not establish that a physical assumption is true.

**SCL-002.** The implementation must satisfy the following requirements together:

- This specification and its [source grammar](../specification/scientific-language.ebnf).
- The [language completion contract](../contracts/scientific-language.json).
- The [project completion contract](../contracts/project-completion.json).
- The [pilot support contract](../contracts/pilot-support.json).
- The complete [Earth Challenge corpus](../corpus/requirements.json) and [Earth conformance contract](../contracts/earth-conformance.json).
- The existing scientific semantics in the [normative specification](../specification/normative-spec.txt).

This document defines the new authoring language and its required behavior.
It does not change the meaning of an existing certificate or historical source version.
A conflict between these documents blocks release of the affected feature.
The responsible owners must resolve the conflict through a recorded version change.

In this document, **must** states a requirement.
**Must not** states a prohibition.
**Can** states a capability or a permitted alternative.
An example illustrates a requirement.
An example does not grant scientific qualification.

## 2. Read the language

The source describes the investigation before it describes the implementation.
Use descriptive names for physical quantities, observations, and claims.
Keep numerical methods separate from physical models.
Keep observations separate from predictions.
Keep a statistical procedure separate from one result of that procedure.

### 2.1 A calculation

```sci
language "1.0";
module examples.travel version "1.0";

fn travel_time(distance: Quantity<"m">, speed: Quantity<"m/s">)
    -> Quantity<"s"> {
    return distance / speed;
}

let duration = travel_time(900 [m], 3 [m/s]);
```

The result is `300 [s]`.
The compiler must reject a distance in seconds at this call.
The compiler must identify the argument and the expected unit.

### 2.2 A model equation

```sci
model water_store {
    domain = catchment;
    clock = forecast_clock;
    parameter residence_time: Quantity<"s">;
    constraint positive_residence_time = residence_time > 0 [s];
    state storage: Quantity<"m">;
    input rainfall: Quantity<"m/s">;
    output runoff: Quantity<"m/s">;
    equation water_balance = dt(storage) == rainfall - runoff;
    equation discharge = runoff == storage / residence_time;
    initial = {storage: initial_storage};
}
```

This fragment describes a lumped water store.
Its containing module must declare the domain, clock, and initial storage.
The model needs a positive residence time and an admitted numerical method.
This teaching model does not establish a flood prediction capability.

**SCL-003.** A reader must identify each applicable item below from the source and its resolved imports:

- The physical model and its inputs.
- The quantities that the study will calculate.
- The observations and their measurement meaning.
- The uncertainty and statistical procedure.
- The comparison protocol and reference method.
- The requested claims and their intended use.

An imported model must expose a readable semantic summary.
A single opaque script call must not represent the complete investigation.

## 3. Source text and names

**SCL-004.** A source file must start with a language header and a module header.
The compiler must reject an unknown language version.
The compiler must keep the original bytes before any formatting or normalization.

The source encoding is UTF-8.
Keywords and identifiers use ASCII characters in version 1.0.
Comments and strings can contain Unicode text.
An editor can show mathematical symbols through a display mode.
That display mode must preserve the ASCII source and its meaning.

Identifiers use letters, digits, and underscores.
An identifier must not start with a digit.
Names are case-sensitive.
Module names use full stops between components.
Comments start with `#` and end at the next line break.

Strings use double quotes and JSON-compatible character escapes.
Duplicate fields, duplicate local declarations, and unresolved names are errors.
An imported name must not replace a built-in scientific operation without an explicit alias.
Local shadowing of a parameter or local variable is an error.

**SCL-005.** The formatter must produce one stable source form for a parsed program.
It must preserve comments associated with declarations and statements.
It must not change values, binding, effects, or scientific meaning.
Formatting changes the source identity when the bytes change.
Semantic equivalence does not permit reuse of an old source identity.

The compiler must report both byte spans and readable line positions.
Limits must cover source size, tokens, nesting, identifiers, imports, and literal size.
Exceeding a limit must produce an explicit resource result.

## 4. Values, types, and units

### 4.1 Required value types

**SCL-006.** The type system must support these value families:

| Family | Required types or constructors | Meaning |
| --- | --- | --- |
| Basic values | `Bool`, `Integer`, `Rational`, `Real`, `String` | Logical, exact numerical, mathematical, and text values. |
| Machine numbers | `Float32`, `Float64` | Values with a stated rounding model. |
| General mathematical values | `Complex<T>`, `Set<T>`, `Map<K, V>`, `Graph<V, E>`, `Sequence<T>` | Complex quantities, collections, relations, networks, and ordered observations. |
| Collections | `Array<T, shape>`, `Vector<T, n>`, `Tensor<T, shape>` | Values with explicit element types and shapes. |
| Structured values | `record`, `enum`, `Option<T>`, `Result<T, E>` | Named fields, alternatives, missing values, and operational outcomes. |
| Physical values | `Quantity<unit>`, `Point<unit, frame>` | Differences and values with an origin. |
| Scientific support | `Domain`, `Mesh`, `Frame`, `Clock`, `Interval<T>` | Space, geometry, reference systems, time, and bounds. |
| Spatial values | `Field<T, domain, clock>` | Values on a stated spatial and temporal support. |
| Observations | `Dataset<Row>`, `Observation<T>`, `Calibration` | Measurements with support, uncertainty, and lineage. |
| Uncertainty | `Distribution<T>`, `RandomVariable<T>`, `Posterior<T>`, `IdentifiedSet<T>` | Distinct mathematical uncertainty objects. |
| Model objects | `Model`, `Coupling`, `SolverMethod`, `InferenceMethod` | Scientific definitions and admitted methods. |
| Study objects | `StudyMethod`, `Experiment`, `Validation`, `ValidationProtocol`, `AssurancePlan`, `Claim`, `Study`, `Certificate` | Procedures, assurance planning, execution, evaluation, assertions, and evidence. |
| Logical requests | `Proposition`, `AssumptionSet` | Unevaluated mathematical statements and identified premises, distinct from execution values and checked evidence. |
| Research interfaces | `ResearchProtocol`, `AdaptiveMethod`, `InteractionBinding`, `ResourceHandle<State>` | Research stages, bounded acquisition policies, apparatus operations, and access to live physical resources. |
| Scientific relations | `ModelRelation`, `DerivativeTarget`, `LongRunTarget` | Explicit approximation relations, derivative meanings, and long-horizon scientific targets. |
| External bindings | `ForeignBinding`, `InputManifest`, `ResourceLimits` | Admitted external methods, supplied inputs, and execution budgets. |
| Submitted evidence | `Submission`, `ArtifactSet`, `ClaimRequest`, `InterpretationPlan`, `Provenance`, `AccessPolicy`, `AdapterSet` | Original material, requested meaning, conversion, custody, and admitted evidence routes. |

These names describe type families.
A type constructor must keep the indices that determine its scientific meaning.
The standard library must publish each constructor and its exact type signature.
An unresolved family name in an example does not establish an implemented interface.

**SCL-074.** Constructor signatures must define their argument kinds, order, defaults, and identity rules.
`Array<T>` denotes a finite array with a runtime shape.
`Array<T, shape>` also constrains that shape.
Omitting a shape must not remove the runtime shape or permit implicit broadcasting.
An empty array requires an explicit or uniquely inferred element type.

A function type uses `(fn(T1, T2) -> R with {effects})`.
The effect annotation is optional for a pure function.
Closures capture immutable values and their scientific identities.
A closure must not capture a mutable variable or undeclared host state.
Scientific indices can refer to pinned immutable inputs, but not mutable execution state.

Integer literals have type `Integer` unless an explicit type context selects another exact numerical type.
Decimal and exponent literals have type `Rational` by default.
Exact division returns `Rational` for integer operands.
Implicit widening from `Integer` to `Rational` preserves its exact value.
Other conversions require a declared typing rule and an exact or bounded relation.

**SCL-085.** Mathematical structures must preserve the distinctions required outside continuum geoscience.
Complex arithmetic must retain conjugation, phase, units, and numerical error.
Matrix and operator multiplication must not assume commutativity.
Graphs must keep directed edges, node identities, topology, and uncertainty where applicable.
Sets and sequences must distinguish finite executable values from symbolic mathematical objects.
Symbolic or infinite objects require admitted evaluation methods and explicit resource bounds.

Typed libraries must support categorical states, counts, concentrations, sequences, populations, and relational observations.
They must also support angular quantities, periodic coordinates, observer frames, and applicable physical time references.
Chemical species, isotopes, charge, and molecular structure must retain their identities.
Quantum and relativistic models require their own explicit state, operator, observation, and approximation contracts.
No classical, deterministic, Euclidean, or continuum interpretation may be silently imposed on these objects.

### 4.2 Physical meaning

**SCL-007.** The type checker must check dimensions, units, shapes, frames, and support.
It must distinguish a temperature point from a temperature difference.
Subtracting compatible points produces a difference.
Adding two temperature points is an error.
A conversion between frames must name its transformation and uncertainty.

Quantities with equal dimensions can have different scientific meanings.
Carbon mass and carbon dioxide mass must keep different species labels.
Concentration and load must keep different definitions.
Pressure and stress must keep their scalar or tensor structure.
The compiler must not equate these meanings from dimensions alone.

**SCL-008.** Type inference must determine a unique type or request an annotation.
The compiler must not guess a frame, epoch, probability law, or scientific target.
Public module interfaces must state their types and effects.
The editor can insert inferred annotations for review.

### 4.3 Numerical meaning

Integers, finite decimal literals, and scientific notation denote exact rational values by default.
For example, `0.1` denotes one tenth.
The expression `1 / 3` denotes exact division when both operands permit exact arithmetic.
The expression `1 / 0` produces an explicit failure.

**SCL-009.** A conversion to a machine number must be explicit or part of an admitted numerical method.
The conversion must state its rounding behavior.
An error certificate must include the relevant rounding error.
NaN and infinity must not silently become finite scientific values.

`Real` describes mathematical real values.
The runtime must use an exact value, a symbolic value, or a declared numerical enclosure.
It must not claim that every real expression has an exact finite representation.
An enclosure must keep its error bound and the target that it encloses.

**SCL-076.** Every partial mathematical operation must state its domain and failure behavior.
These operations include division, roots, logarithms, inversion, and real comparisons.
An interval overlap does not establish equality or either strict order.
An executed comparison must produce a justified Boolean or an explicit unresolved-comparison failure.
Symbolic model predicates retain their mathematical meaning and generate obligations.

The runtime must not decide arbitrary real equality through a tolerance or unlimited refinement.
An approximate comparison needs an explicit tolerance, interpretation, and uncertainty obligation.

## 5. Expressions and computation

**SCL-010.** The language must support arithmetic, comparisons, Boolean operations, arrays, records, indexing, and function calls.
It must also support conditional expressions and exhaustive pattern matching.

| Order, lowest first | Operators | Rule |
| --- | --- | --- |
| Conditional | `if ... then ... else ...` | Evaluate only the selected branch. |
| Boolean alternative | `or` | Evaluate from left to right with short-circuit behavior. |
| Boolean conjunction | `and` | Evaluate from left to right with short-circuit behavior. |
| Boolean negation | `not` | Apply after comparison and before conjunction. |
| Comparison | `==`, `!=`, `<`, `<=`, `>`, `>=` | Do not permit chained comparisons. |
| Sum | `+`, `-` | Associate from left to right. |
| Product | `*`, `/` | Associate from left to right. |
| Unary | `+`, `-` | Apply after exponentiation. |
| Power | `^` | Associate from right to left. |
| Selection | Calls, fields, indices | Apply before arithmetic. |

Thus, `-2 ^ 2` means `-(2 ^ 2)`.
The expression `not x == y` means `not (x == y)`.
A dimensional base needs an exponent that the type system can justify.
Array indexing must check bounds.
Tensor contraction must state the axes or use a uniquely typed operation.

**SCL-011.** A `let` binding is immutable.
A `var` binding is local mutable state.
Assignment uses `:=` and can change only a local `var`.
A function must not change an input object through a hidden alias.
Scientific artifacts remain immutable.
A transformation produces a new artifact with a parent record.

Functions can have named parameters, generic types, and return types.
Named call arguments must follow positional arguments.
Duplicate call arguments are errors.
The implementation must check every possible branch before execution.

**SCL-012.** A `for` statement must iterate over a finite collection.
A `while` statement must state a finite iteration limit.
Recursion must have a checked termination argument or a declared runtime limit.
Exhaustion must not produce a successful scientific result.
The execution record must keep completed attempts before exhaustion.

Use `while (condition) limit count` for a bounded conditional loop.
`break` exits a sequential loop.
`continue` starts its next iteration.
The trace must keep their effects on the executed procedure.
Every normal function path must return a value of the declared type.

A sequential loop evaluates its collection or iteration limit once on entry.
The collection is an immutable snapshot with a stated iteration order.
A negative or noninteger limit is an error.
A `while` loop tests its condition before each body execution.
After the permitted iterations, a true condition produces `RESOURCE_LIMIT`; a false condition exits normally.

An optional function annotation uses `limit(count)` before the body.
The count must resolve to a nonnegative integer at the first call.
A recursive call group shares that fuel and must not replenish it on nested calls.
Each call consumes one unit before body entry.
Otherwise, recursion requires an admitted termination proof.
All evaluation remains subject to the enclosing execution budget.

Pattern matching uses enum constructors, literal values, or the wildcard `_`.
A bare name denotes a nullary constructor, not a new binding.
Constructor argument names bind only within their arm.
Duplicate or overlapping patterns are errors, except for one final wildcard.
The compiler must check exhaustiveness over the declared type.

```sci
fn accumulated_rain(values: Array<Quantity<"m">>) -> Quantity<"m"> {
    var total = 0 [m];
    for value in values {
        total := total + value;
    }
    return total;
}
```

## 6. Modules, effects, and external calls

**SCL-013.** Each import must state a module version.
A lock file must bind that version to exact content and dependencies.
The tool must create the lock file for the scientist to review.
An import must not silently change when a remote service changes.
Module dependency cycles are errors in version 1.0.
Mutually recursive functions within one module follow the termination rules.

```sci
import scicert.hydrology version "1.0" as hydro;
```

**SCL-014.** A function is pure when it has no effect annotation.
An effectful function must declare its permitted effects.
The implementation must infer the actual effects of every call.
The declared effects must include all actual effects.

| Effect | Permitted operation | Required execution record |
| --- | --- | --- |
| `read` | Read an authorized dataset or artifact. | Exact input identity, role, and access time. |
| `random` | Request a sample from a named stream. | Stream identity, law, dependence, and every attempt. |
| `solver` | Call an admitted numerical method. | Model, method, inputs, outputs, failures, and witnesses. |
| `service` | Call an authorized external model service. | Request, response, model identity, and service evidence. |
| `interact` | Perform an authorized physical preparation, intervention, or acquisition. | Apparatus, specimen, resource state, request, observed response, and remaining uncertainty. |
| `write` | Publish an authorized output. | Destination, output identity, and publication result. |

Pure expressions must not read clocks, files, environment variables, or hidden random state.
An effect declaration does not grant host permission.
The host must separately authorize the resource and operation.
Physical acquisition is distinct from reading an existing measurement artifact.
An external service that controls apparatus must also declare `interact`.
Section 29 defines physical resource and adaptive research contracts.

**SCL-015.** A foreign interface must state argument types, result types, units, shapes, effects, and failure behavior.
It must also state version identity and applicable scientific contracts.
A foreign function must not introduce an unchecked theorem or hide a scientific assumption.
The runner must keep raw producer output before conversion.

A service URL is not a model identity.
A OneStrata binding must keep the actual request, response, model identity, and applicable provenance.
Unknown model internals must remain explicit.
Validation of predictions must not imply verification of those internals.

The declaration `foreign fn` names an external method through an admitted binding.
The binding must exist before compilation and keep its exact contract identity.
The declaration must not load executable code during parsing or proof replay.

## 7. Space, time, and chronology

**SCL-016.** A field must identify its domain, support, and applicable coordinate and time references.
An admitted nontemporal field has no physical time reference.
The support type must establish that distinction; omitting a required clock is an error.
The language must distinguish point values, cell averages, integrals, and fluxes.
Interpolation and integration must preserve those distinctions.
A change of mesh or support must create a transfer obligation.

**SCL-017.** A clock must identify its unit, reference, applicable direction, and precision.
It must identify a calendar and epoch when those concepts apply.
The language must distinguish event time, acquisition time, forecast issue time, and publication time.
It must not treat publication time as observation availability.
An age before an epoch is not a duration after that epoch.

An uncertain chronology must be a joint object.
Shared dating errors must remain shared after conversion or transfer.
A model must represent hiatus, mixing, reworking, and reservoir corrections when the claim requires them.
Replacing uncertain ages with their means requires a stated approximation and a checked effect on the claim.

**SCL-018.** Time conversion must preserve the declared causal and chronology relations within their applicable model and domain.
It must not impose a universal ordering on all events.
A source must identify the reference epoch for geological ages.
The implementation must not assume an epoch from the abbreviation `Ma` alone.
Intervals at different time scales must keep their physical support.

## 8. Physical models and mathematical claims

**SCL-019.** A physical model must declare its domain, applicable clock, state, parameters, inputs, outputs, and equations.
It must state initial and boundary conditions where the equations require them.
It must keep constitutive laws, geometry, material labels, and source terms.
An imported model definition must provide the same information.

Required equation families include algebraic equations, ordinary differential equations, and partial differential equations.
They also include differential-algebraic systems and stochastic equations where an Earth Challenge requirement or required pilot needs them.
A stochastic equation must state the noise law and stochastic interpretation.
An unrecognized equation family must produce `UNSUPPORTED`.
That result blocks completion when the family is required.

**SCL-020.** An equation declaration contains exactly one outer equality between two mathematical expressions.
That equality defines an equation object.
It does not calculate a Boolean value from one approximate state.
Comparisons inside conditional expressions retain their Boolean or symbolic predicate meaning.
Parenthesize a conditional or other general expression on either side of the outer equality.

The operators `dt`, `grad`, `div`, and `integral` have typed scientific meanings.
Their definitions must identify domains, measures, derivatives, and boundary treatment.
The compiler must not select an interpretation from a variable name.

**SCL-075.** A model constraint must have explicit source syntax and a typed mathematical meaning.
Use `constraint name = predicate;` inside an inline model.
A constraint restricts the declared model domain; it does not prove that an input satisfies that restriction.
The compiler must create an applicability obligation for each relevant input and execution.

It must preserve a well-typed constraint system even when that system is infeasible.
An infeasibility claim can use that system as its subject.
Inconsistency must block unsupported positive feasibility claims, without becoming a syntax or type error by itself.

Boundary conditions must state their location, support, type, and compatibility requirements.
Algebraic and steady models must explicitly declare when initial conditions do not apply.
Weak solutions, discontinuities, inequalities, events, and topology changes need their own admitted semantics.
The compiler must not replace them with an unqualified smooth equation.

**SCL-021.** A scientific target must come from the model and the requested quantity.
A solver result must not define the target that it will verify.
The claim must state applicable existence, uniqueness, regularity, and stability obligations.
Nonunique models must use an appropriate set or conditional claim.
An unavailable proof must remain an open obligation.

**SCL-022.** A numerical method must declare the mathematical model that it approximates.
Its contract must identify solver, discretization, geometry, quadrature, rounding, and transfer errors where applicable.
An error claim must state its norm, domain, horizon, units, and target.
Local residuals must not become global error bounds without the necessary stability argument.

The language must support the required 2D and 3D mesh profiles.
It must not require the scientist to supply the exact unknown solution.
Mesh refinement and method changes must preserve the original target.

## 9. Coupled models and multiple scales

**SCL-023.** A coupling must identify each component and each exchanged quantity.
Each exchange must state direction, sign, units, applicable frame, support, and its admitted coupling mode.
Temporal exchanges must also state their physical time interval.
An algebraic or fixed-point coupling must not acquire an invented clock.
Its simultaneous equations, iteration semantics, and residual-to-error or convergence obligations must remain explicit.
Iteration count is not elapsed physical time.
It must identify interpolation, restriction, prolongation, and temporal averaging where used.
It must keep the uncertainty shared by both components.

```sci
coupling land_to_river {
    components = [land, river];
    exchanges = [
        transfer(land.runoff, river.inflow,
                 method = conservative_map,
                 interval = common_interval)
    ];
    schedule = multirate(land_step, river_step);
    balance = conserve("water");
    error = coupling_error_contract;
}
```

This fragment requires declarations for its component models and method objects.
Its balance statement creates an obligation.
It does not assert that the balance already holds.

**SCL-024.** Coupling semantics must state synchronization, substeps, events, and feedback iteration.
Each item applies according to the admitted coupling mode.
Temporal coupling must account for splitting and accumulated error over its physical horizon.
Nontemporal coupling must account for errors in its declared simultaneous-solution contract.
A component result must not substitute for a coupled-system result.
The language must keep lagged information and its error contribution.

**SCL-025.** Moving domains must account for material and flux across changing boundaries.
Topology changes must keep conservation and correspondence obligations.
Accelerated morphological or geological time must state its approximation contract.
A short-time result must not silently establish a long-time claim.
An unstable or unconverged coupling must not produce a qualified coupled result.

## 10. Data and observation processes

**SCL-026.** A dataset must state its schema, units, frames, clocks, support, and source identity.
It must keep acquisition, calibration, processing, assimilation, training, and selection lineage.
The data adapter must check actual content against the declared schema.
A file hash alone does not establish the meaning or origin of observations.

**SCL-027.** Missing, censored, saturated, and rejected measurements must have explicit representations.
Missing data must not become zero by default.
A transformation must declare its treatment of these values.
It must keep dependence, bias, and covariance where these affect the claim.

An observation block must connect model state to measured quantities through an observation operator.
The operator must identify its spatial and temporal support.
Its measurement model must state calibration, detection limits, and relevant systematic errors.
Covariance validation must support positive semidefinite and singular cases without an unjustified inverse.

**SCL-028.** Fossil observations must include the applicable observation processes.
These processes include deposition, preservation, reworking, collection, detection, and classification.
The model must distinguish absence of detection from absence of an organism.
An apparent turnover must not automatically become a biological turnover.
Independent age controls must remain independent of the hypothesis under evaluation.

```sci
observation fossil_record {
    source = collected_specimens;
    operator = deposition_to_collection;
    errors = preservation_and_detection_errors;
    chronology = shared_age_model;
    role = "confirmation";
}

inference earth_history {
    target = joint_climate_and_tectonic_history;
    model = coupled_earth_model;
    observations = [fossil_record, independent_dates, climate_proxies];
    method = admitted_history_method;
    assumptions = historical_assumptions;
    alternatives = competing_histories;
    resources = history_resource_limits;
}
```

This fragment uses typed objects supplied by its containing study.
The shared age model remains the same object throughout the investigation.
The result can keep several compatible histories.

**SCL-029.** A dataset role must distinguish fitting, calibration, validation, and confirmation.
The protocol must define the independent sampling unit.
Duplicate or related observations must keep their dependence.
The runner must record access to protected data.
Reusing confirmation data must trigger the protocol's stated exposure rule.

Compiler access to protected values also counts as data access.
Static checking must not silently inspect protected observation values.

## 11. Probability, statistics, and inference

**SCL-030.** A probability law must identify variables, support, dependence, conditioning, and parameters.
A seed identifies an execution stream.
It does not establish the required probability law or independence.
A sampler must state the relation between its implementation and the intended law.

The language must distinguish a distribution, an interval, and an identified set.
A confidence interval is not a posterior probability statement.
A posterior is conditional on its likelihood, prior, and model assumptions.
The language must not silently exchange these interpretations.

**SCL-031.** A statistical procedure must state its sampling, selection, stopping, and failure rules before confirmation.
It must keep unsuccessful simulations and sampling attempts.
It must account for shared randomness and reused observations.
Fallback behavior is part of the procedure.
Removing failed attempts requires a justified procedure change and a new identity.

The implemented `scientific_methods.stratified_decision_frame` validation operator lets a scientist declare physical cells, sampling blocks, finite-population comparisons and acceptance thresholds. A prospective signed study can adopt the original source and its pure module dependencies before fitting. The promotion gate checks the declared design when it opens the selected blocks. [Source authoring and signed evaluation](user-guide.md#author-the-evaluation-in-scicert-source)

**SCL-032.** Required methods include real-valued IID, sequential, declared-dependence, conformal, and rare-event procedures.
Required uncertainty methods include non-finite forward laws, continuous posterior bounds, and continuous-domain robust bounds.
Finite enumeration must not substitute for these required families.
Each admitted method must state its mathematical and empirical prerequisites.

**SCL-033.** Numerical error must propagate into the statistical claim.
The error relation must apply to the actual procedure and its full required input support.
A bound for observed samples alone must not become a uniform bound over unobserved inputs.
The risk calculation must keep dependence and multiple comparisons.

**SCL-034.** An inverse study must keep parameter, chronology, state, and observation uncertainty jointly where they interact.
It must keep distinct supported modes and model alternatives.
A unique fitted solution must not establish unique historical identification.
A sensitivity or robustness claim must name its variation set.
A causal claim must state its intervention and identification assumptions.

## 12. Validation and scientific use

**SCL-035.** A confirmatory validation protocol must precede access to confirmation outcomes.
It must specify the applicable endpoints, units, regimes, reference methods, and acceptance criteria.
It must specify applicable sample requirements, dependence, multiplicity, stopping, and uncertainty criteria.
The protocol must distinguish reconstruction, forecast, and scenario projection.
Retrospective or qualitative assessments must retain their actual design and exposure history.
They must not be relabeled as preregistered confirmation.

**SCL-036.** A validation result must use the actual claim-relevant observations and evidence records.
Predictive validation must also bind the actual predictions.
The result must keep the complete transformation and assessment chain.
It must distinguish applicable numerical error, measurement error, and model discrepancy.
A submitted `passed` label must not replace a calculation or an admitted review.

**SCL-037.** Useful results must meet the adopted accuracy and uncertainty criteria.
An arbitrarily wide interval must not automatically count as success.
An empty feasible set must not make every claim valid.
Insufficient data must produce an explicit unresolved result.
Aggregate scores must not hide a failed mandatory regime or endpoint.

**SCL-038.** The report must identify the intended use and supported regimes.
A change of site, horizon, intervention, or regime needs an applicable transport argument.
The report must map validated conditions to the requested use and retain unsupported gaps under SCL-108.
A historical fit must not establish forecast skill by itself.
A production match must not establish a reservoir formation history.
Physical qualification requires the applicable independent scientific evidence and review.

## 13. Experiments, execution, and parallel work

**SCL-039.** An experiment must declare its method, inputs, target, scope, uncertainty, and resource limits.
Simulation experiments must also declare their model and applicable initial conditions.
The runner must construct a static dependency graph or an admitted bounded graph template before execution.
Section 29 defines how an adaptive method instantiates that template from available results.
Scientific coupling cycles must use explicit coupling semantics.
Other unresolved dependency cycles are errors.

**SCL-040.** Expressions evaluate from left to right unless a construct explicitly declares parallel execution.
A conditional evaluates only its selected branch.
Both branches must satisfy static type and effect rules.
The reference interpreter must define operational outcomes for every admitted construct.

### 13.1 Core interpretation rules

The implementation must use a typed interpretation of the source grammar.
The typing judgment has the following form:

```text
Gamma ; Sigma |- expression : type ! effects => obligations

Gamma: types and meanings of bound names and static indices
Sigma: pinned scientific schemas, primitives, modules, and method interfaces
effects: all possible declared observable operations
obligations: mathematical, numerical, statistical, or empirical premises
```

An identifier gets its type and meaning from its unique binding.
A function call substitutes checked arguments into the declared interface.
The call includes the effects of its arguments and function body.
A conditional requires a Boolean condition and compatible branch types.
Its static effects include both branches.
Its dynamic trace includes only the selected branch.

Ordinary array elements must have a common type and compatible scientific indices.
A record must satisfy its declared field types.
A pattern match must cover every possible constructor.
Quantity arithmetic must use the declared unit and affine rules.
An unresolved scientific premise becomes an obligation, not an assumed fact.

Execution has the following state and transition form:

```text
state = (expression, immutable environment, local store, budget, trace)
step(state) -> next state or terminal outcome
run(source, inputs, imports, resources) -> (outcome, optional value, trace)
```

One semantic step enters one evaluation rule.
The runner checks the step budget before it enters that rule.
Method and external-call costs also consume their declared resource budgets.
The runner records an effect request before it invokes the external operation.
It records the returned value or explicit failure afterward.
A failed computation has no successful replacement value unless the source declares a fallback.

A pure exact expression denotes a mathematical value or a specified terminal outcome.
A stochastic expression denotes a probability law over values and observable traces.
A parallel plan denotes the traces permitted by its causal dependencies and scheduler contract.
Every primitive must provide its type, denotation, effects, and operational contract before admission.
An absent primitive definition produces `UNSUPPORTED`.

### 13.2 Outcomes and scheduling

An execution outcome is one of these values:

- `SUCCESS`: the requested computation returned a result.
- `FAILED`: an operation failed under its stated contract.
- `UNSUPPORTED`: the implementation does not support a required operation.
- `RESOURCE_LIMIT`: execution reached an assigned resource limit.
- `CANCELLED`: an authorized cancellation stopped execution.

None of these values alone grants scientific qualification.

**SCL-041.** Independent tasks can execute in parallel.
The runner must preserve declared causal dependencies and scientific effects.
A parallel loop must isolate local state and use an explicit result collection.
A reduction must state its numerical and ordering contract.
The scheduler must preserve the declared acquisition policy and its law, including any explicit dependence on completion order.
An undeclared completion-order selection is an error.
An adaptive experiment can use arriving results under SCL-112 without becoming an ordinary input-order parallel collection.

Use `parallel for item in items collect results` for an explicit parallel collection.
Each task must emit one result on every normal path.
The collected array must keep the input order.
The trace must also keep the actual execution order and failures.
Parallel tasks must not change outer variables.

**SCL-077.** A parallel collection must define its complete outcome when any task does not succeed.
Without an explicit failure policy, any unsuccessful task prevents a successful collection value.
The trace must retain every started task and identify tasks that were never started.
A declared policy can collect typed failures, but must not silently remove them.
`return`, `break`, and `continue` must not cross a parallel task boundary.
`emit` terminates its task's normal path and cannot emit a second result.

Replay can compare parallel traces through a declared causal equivalence.
That equivalence must not remove scientific effects, failures, selection, or data access.
Bitwise reproducibility requires a separately declared numerical and platform contract.

**SCL-042.** Every attempt must have an immutable identity and a terminal record.
Retries must keep earlier attempts.
Resume must not duplicate samples, evidence, or protected-data access.
A cache must bind source, inputs, methods, environment, and applicable trust state.
A cached computation must not silently become a current qualification decision.

Before an external call, the runner must durably record its attempt and request identity.
A lost response leaves an unresolved external outcome; it does not prove that the operation failed.
Resume must reconcile that attempt or use a checked service idempotency contract before retrying it.
Otherwise, the outcome stays unresolved and blocks dependent claims.
Offline proof replay must not repeat external side effects.
The record must distinguish a confirmed terminal outcome from an interruption with unknown external effects.

**SCL-043.** Resource limits must cover CPU, memory, wall time, accelerators, external calls, and proof replay as applicable.
An admitted profile must state its operating envelope.
The system must report representative verification cost before a large run.
Unsupported scale must remain explicit.

The controlled runner executes admitted operations.
The certificate verifier checks evidence.
The verifier must not execute arbitrary producer scripts or install producer dependencies.

## 14. Claims and certificates

**SCL-044.** A claim must identify its subject, target, scope, assumptions, and evidence obligations.
The claim kind must be explicit or uniquely inferred from an admitted constructor.
The system must keep the following claim kinds distinct:

| Claim kind | Meaning |
| --- | --- |
| Execution | A stated program produced the recorded outcome. |
| Mathematical | A proposition follows from its explicit premises. |
| Code verification | The bound implementation has specified verification evidence under a declared model and coverage scope. |
| Numerical | A computed quantity has a stated relation to a mathematical target. |
| Statistical | A procedure has a stated property under a probability law. |
| Empirical | Observations or reviewed evidence support a specified scientific conclusion under an adopted protocol. |
| Qualification | Evidence supports a stated use within specified regimes. |
| Training eligibility | The current evidence satisfies an adopted RSI feedback policy. |

**SCL-045.** The compiler must derive proof obligations from the actual source meaning.
A claim annotation must not create its own evidence.
A proof must refer to the exact proposition and assumptions that the source requested.
Reusing a proof after an input change requires a checked applicability argument.

**SCL-046.** Evidence composition must preserve all remaining assumptions and trust dependencies.
Only matching evidence can discharge a premise.
Empirical evidence must not acquire theorem status through a signature or wrapper.
Numerical and statistical failure risks must remain visible in the composed claim.

**SCL-047.** A certificate must bind the following records:

- Original source, imported modules, and the language version.
- Model, data, method, procedure, and target identities.
- Execution outcomes, attempts, transformations, and external calls.
- Numerical, mathematical, statistical, and empirical evidence.
- Proof environment, validator versions, trust state, and evaluation time.
- Intended use, supported regimes, unresolved obligations, and layer verdicts.

Each layer verdict is `ESTABLISHED`, `CONDITIONAL`, `REJECTED`, `NOT_ESTABLISHED`, or `UNSUPPORTED`.
Conditional evidence must list its unmet premises.
Unsupported required scope blocks that scope's completion.
An execution success must not substitute for any layer verdict.

**SCL-079.** A qualification decision must use an independently adopted policy and its exact required claim set.
The candidate must not choose a weaker policy, scope, or claim subset after seeing the results.
An empty claim list cannot qualify a required study.
Missing, rejected, unsupported, and unresolved required evidence must block the requested qualification.
An established conditional theorem does not establish its premises for the physical study.

The system must check assumption applicability and target scope before composing evidence.
A positive empirical or feasibility claim must satisfy its required nonempty-domain obligations.
Inconsistent premises must not establish such a positive claim.
Proof by contradiction and proofs of infeasibility remain valid when they establish the stated negative conclusion.
Local contradiction assumptions must be discharged through the proof rules.
Unresolved empirical applicability blocks the affected qualification, without requiring a proof of consistency of the entire mathematical foundation.

Assumptions need identities and evidence roles; matching text alone does not discharge them.

Protocol adoption and protected-data access must bind trusted custody records and exact content.
A caller-supplied timestamp or signature is insufficient without the adopted authority and custody policy.
The report must state the limits of recorded access, including unobserved external exposure.
Training eligibility must apply the same required-evidence rules through the separate RSI policy.

## 15. Verified compilation

### 15.1 Required compilation path

**SCL-048.** The compiler must implement this complete path:

```text
original source bytes and locked imports
    -> parsed syntax tree
    -> resolved names and typed effects
    -> scientific intermediate representation
    -> executable plan and claim obligations
    -> execution trace and certificate evidence
```

The compiler must keep a source map through each transformation.
The same scientific identities must reach the runner and the verifier.
A separate compiler-selected proposition must not replace the requested claim.

**SCL-049.** Each admitted transformation must have one of two forms of correctness evidence:

1. A GeoLean-checked theorem about the implemented transformation.
2. A translation certificate checked by a validator with a GeoLean-checked soundness theorem.

The second form must validate the actual translation for the actual source.
It must cover the original bytes and import resolution.
Checking only the generated IR is insufficient.

The host wrapper must have checked correspondence to the proven translation validator.
The checks must cover decoding, module resolution, and conversion to the proof representation.
An unproved host shortcut must not substitute for required kernel evidence.
A trust declaration must not replace a required proof of source meaning.

### 15.2 Preservation obligations

**SCL-050.** For exact deterministic programs, compilation must preserve values, observable effects, and terminal outcomes.
It must preserve scientific types, units, frames, epochs, targets, and assumptions.
It must preserve the order required by the source semantics.
It must not erase failed attempts or protected-data access.

For numerical programs, an admitted refinement relation can replace exact equality.
That relation must state all added errors and their effect on the final claim.
Floating-point reassociation requires that relation or an exact preservation proof.

**SCL-051.** For stochastic programs, correctness must preserve the stated law of observable results and traces.
The proof must include dependence, selection, stopping, fallback, and failure events.
Matching one seed is insufficient.
An approximate sampler needs an explicit law approximation bound where the claim requires one.

**SCL-052.** Correctness must cover each supported input within the admitted scope.
Proofs about selected closed examples do not establish general compiler correctness.
Per-translation proofs can have narrower scope when each accepted program supplies its required evidence.
Unsupported constructs must not reach a certified execution path.

The required relation has this form:

```text
accepted translation evidence for source S, imports I, plan P, and claim Q
    implies
P obeys the observable semantics of S under I
    and
Q means the claim requested by S under I
    and
all admitted refinements preserve their error, risk, and assumption obligations.
```

The formal definition must specify outcomes for failure, cancellation, and resource limits.
It must not prove correctness only after discarding those outcomes.

**SCL-078.** Compilation must preserve source resource semantics under an explicit resource relation.
An optimization must not change source fuel consumption merely because it uses fewer machine instructions.
The reference semantics must distinguish source fuel from measured host costs.
Host deadlines and cancellations are external events in the execution trace.

Preservation compares executions under the admitted relation between environments and event schedules.
It must not require identical wall-clock timing on different machines.
It must not hide timeout-dependent selection or turn a resource outcome into scientific success.

**SCL-053.** Compiler acceptance must also include independent reference execution, adverse controls, and native proof replay.
These checks supplement the formal evidence.
They do not replace it.
The audit must state all remaining compiler, runtime, operating-system, and foreign-method trust assumptions.

## 16. Complete study example

This example specifies the intended authoring experience for a flood study.
It is a version 1.0 design specimen, not a currently qualified executable example.
The names from `scicert.hydrology` are required library interfaces described below.
The host supplies actual inputs through a reviewed input manifest.
The example contains no fabricated measurements or scientific success claim.

```sci
language "1.0";
module examples.flood_study version "1.0";

import scicert.hydrology version "1.0" as hydro;

input basin: hydro.Domain;
input terrain: hydro.Terrain;
input rain_records: Dataset<hydro.RainRecord>;
input gauge_records: Dataset<hydro.DepthRecord>;
input boundaries: hydro.BoundaryConditions;
input initial_state: hydro.State;
input roughness: hydro.Roughness;
input method: SolverMethod;
input protocol: ValidationProtocol;
input reference: hydro.ReferenceForecast;

assurance flood_plan {
    use = protocol.intended_use;
    phenomena = protocol.phenomena;
    hierarchy = protocol.validation_hierarchy;
    code = protocol.code_verification;
    solution = protocol.solution_verification;
    validation = protocol;
    uncertainty = protocol.uncertainty_contract;
    adequacy = protocol.qualification_policy;
    applicability = protocol.layer_applicability;
    coverage = protocol.verification_coverage;
}

dataset rain {
    source = rain_records;
    schema = hydro.RainRecord;
    role = "forcing";
    clock = protocol.clock;
}

observation measured_depth {
    source = gauge_records;
    operator = hydro.depth_at_gauge;
    errors = protocol.measurement_errors;
    role = "confirmation";
}

model river {
    definition = hydro.shallow_water(
        domain = basin,
        terrain = terrain,
        roughness = roughness
    );
}

experiment flood {
    model = river;
    solver = method;
    inputs = {rain: rain, boundaries: boundaries};
    initial = initial_state;
    interval = protocol.forecast_interval;
    target = river.depth;
    uncertainty = protocol.forcing_law;
    sampling = protocol.sampling;
    failure = protocol.failure_policy;
    resources = protocol.resource_limits;
}

validation depth_skill {
    prediction = flood.depth;
    observation = measured_depth;
    reference = reference;
    protocol = protocol;
}

claim depth_error {
    kind = "numerical";
    subject = flood;
    target = river.depth;
    bound = protocol.numerical_tolerance;
    evidence = flood.error_certificate;
}

claim forecast_coverage {
    kind = "statistical";
    subject = flood;
    procedure = flood.procedure;
    law = protocol.forcing_law;
    statement = protocol.coverage_statement;
    risk = protocol.risk_budget;
    evidence = flood.statistical_certificate;
}

claim observed_skill {
    kind = "empirical";
    subject = depth_skill;
    protocol = protocol;
}

study flood_assessment {
    assurance = flood_plan;
    execute = [flood, depth_skill];
    claims = [depth_error, forecast_coverage, observed_skill];
    use = protocol.intended_use;
    report = "flood-assessment";
}
```

The hydrology library must expose the shallow-water equations and their parameter meanings.
It must expose boundary, wet/dry, geometry, and numerical obligations for the admitted regime.
The model factory must return that typed model definition.
It must not return an opaque external script.

The library must define each imported record and model port.
`depth_at_gauge` maps model depth to the support of each gauge observation.
`ValidationProtocol` must expose all referenced fields with their types and units.
The protocol must freeze its scientific choices before confirmation access.
The reference forecast must use the permitted information available at the forecast issue time.

The runtime resolves `flood.depth` only after the experiment has produced that output.
The type checker resolves its type before execution.
Missing error evidence leaves `depth_error` unresolved.
Missing procedure or law evidence leaves `forecast_coverage` unresolved.
Failed observation criteria reject `observed_skill` even when `depth_error` passes.

The coverage claim concerns the declared statistical procedure.
It does not assert that one realized interval contains the unknown physical value.
For an ensemble, `flood.depth` denotes a typed ensemble prediction.
The validation protocol must state how its observation comparison uses that prediction.

## 17. Scientific declaration contracts

**SCL-054.** Each block kind has a versioned schema and a typed semantic definition.
Unknown fields are errors.
The compiler must not infer semantics from arbitrary field names.
An extension needs an admitted schema, semantics, effects, and proof interface.

| Block | Required content | Additional rules |
| --- | --- | --- |
| `model` | Inline model declarations, or `definition`. | These two forms are exclusive. Section 8 applies. |
| `dataset` | `source`, `schema`, `role`. | Optional `clock`, `frame`, `support`, `missing`, and `lineage` refine the schema. |
| `observation` | `source`, `operator`, `errors`, `role`. | Optional `chronology`, `calibration`, and `support` keep measurement meaning. |
| `distribution` | `law`, `support`, `dependence`. | Optional `parameters`, `conditioning`, and `sampler` must keep law identity. |
| `coupling` | `components`, `exchanges`, `schedule`, `balance`, `error`. | Section 9 defines each required obligation. |
| `experiment` | `inputs`, `target`, `resources`, and exactly one of `method` or `solver`. | The method contract determines whether `interval` is required. `solver` also requires `model` and `initial`. |
| `inference` | `target`, `model`, `observations`, `method`, `assumptions`, `resources`. | Optional `prior`, `likelihood`, `alternatives`, and `sensitivity` depend on the method. |
| `validation` | Predictive form: `prediction`, `observation`, `reference`, `protocol`. Assessment form: `subject`, `evidence`, `protocol`. | Forms are exclusive. Assessment may add `reference` when the protocol requires one. |
| `claim` | `kind`, `subject`, and the fields required by that claim kind. | The kind selects a fixed typed claim constructor. |
| `submission` | `artifacts`, `claims`, `interpretation`, `provenance`, `access`, `adapters`. | Original material and requested claims remain distinct from checked evidence. Section 27 applies. |
| `assurance` | `use`, `phenomena`, `hierarchy`, `code`, `solution`, `validation`, `uncertainty`, `adequacy`, `applicability`, `coverage`. | Coverage resolves every verification aspect against the requested claims and adopted profile. |
| `study` | `assurance`, `execute`, `claims`, `use`, `report`. | The study and assurance plan must have the same intended use and required claim set. |

An inline model requires a `domain` property with its physical or mathematical meaning.
A temporal model also requires a `clock`; a nontemporal model must not acquire an invented physical clock.
It also requires typed state, parameter, input, or output declarations as applicable.
Each equation requires a name.
Each constraint also requires a name.

`initial`, `boundary`, `constitutive`, and `assumptions` are the additional model properties.
Model admission must check the complete model interface and required conditions.

State, input, and output declarations describe values on the model's stated support.
For a distributed model, the compiler must expose their resulting field types.
Parameters are spatially uniform unless their types declare a field.
The compiler must not silently broadcast array data across a domain.
State declarations must use the `initial` property for initial conditions.

An experiment can also specify `model`, `initial`, `uncertainty`, `sampling`, `failure`, and `protocol` when its method requires them.
The method interface must define its mode and every required field.
`interval` states the physical execution or observation interval when the model, method, or claim requires physical time.
A nontemporal method must not require an invented interval.
Its admitted interface must establish that physical time does not apply.
Solver iterations, proof steps, and runtime timestamps are not substitutes for physical time.
An omitted required interval is an error; a caller cannot waive it through a not-applicable label.
An explicitly typed not-applicable initial-condition object is permitted only when the model requires no initial state.
Optional uncertainty or failure fields use explicit method defaults, which the explanation and trace must show.
No default can silently introduce independence, delete failed trials, or authorize data access.

Model port and equation names share one local namespace.
Duplicate fields, constraints, and declarations are errors.
Block fields are declarative and must be pure; actual scientific effects occur only through scheduled methods.
Forward references must resolve uniquely before execution.
Imported aliases, local names, and scientific names must not shadow each other in the same scope.

Scientific collections can contain references to objects with different indexed types.
Each reference must preserve its object's full type and scientific identity.
These collections must not introduce an untyped escape into ordinary array operations.

The assessment form supports measurement, experimental, qualitative, and synthesis claims without an invented numerical prediction.
Its protocol must define evidence admissibility, scientific criteria, reviewer authority where used, and the exact conclusion supported.
It must preserve uncertainty, disagreement, dependence, and any required independent reference.
An attributed assessment must not become a formal theorem merely because it uses a validation block.

The numerical claim form requires `target`, `bound`, and `evidence`.
Its subject must expose the norm, domain, horizon, and remaining premises.
The empirical claim form requires `protocol` and a validation subject.
The mathematical form requires `statement`, `assumptions`, and `evidence`.
Its `statement` has type `Proposition`; its `assumptions` have type `AssumptionSet`.
These values preserve terms, domains, binders, quantifiers, and premise identities before proof checking.
A computed `Bool`, such as `true`, is not a proposition descriptor or proof evidence.
An admitted reflection method can connect a computed decision to an independently bound proposition.
That connection requires its own checked evidence; assigning a Boolean must not create it.
The `subject` must identify the mathematical objects or submitted target to which the proposition refers.
Typed logical constructors can describe a claim without deciding it during source evaluation.
The evidence interface must check that the exact proposition and assumptions match the checked result.
An empty assumption set still requires its declared type and foundation policy.
The `code_verification` form requires `model`, `suite`, `scope`, and `evidence`, with an implementation subject.
Its suite results must not become a general correctness theorem without the required proof.

The statistical form requires `procedure`, `law`, `statement`, `risk`, and `evidence`.
The execution form requires `request` and `trace`.
The qualification and training forms require `policy` and `evidence`.
All forms permit explicit `scope` and `assumptions` where these refine the subject.

**SCL-055.** A block can use a typed input for a method or protocol.
That input must bind its actual content and version before execution.
The explanation command must expand imported scientific meanings and protocol choices.
The scientist must not need to inspect internal JSON to understand the study.
Each delivered example must include its required library interfaces, locked inputs, and an executable binding recipe.
The recipe must bind every input through the public tool without user edits to generated certificate data.
The typed interface must expose each field used by that example, including its indices and evidence obligations.
Listing an undefined protocol or placing an investigation inside one opaque input does not complete the example.
An optional study `submissions` field binds imported material through typed submission references.
An empty `execute` list requests no new scientific producer run; ingestion and verification still follow their declared contracts.

## 18. Complete Earth Challenge and pilot coverage

**SCL-071.** The language must cover every requirement in the adopted Earth Challenge corpus.
The present corpus has 100 tasks, 161 required components, and 63 detailed subtests.
The nine pilots are mandatory demonstrations, not the boundary of language scope.
The [Earth coverage matrix](../specification/scientific-language-earth-coverage.json) binds each task and its nested requirements to exact corpus content.

Each task must have a readable source study and explicit input, target, evidence, and evaluation bindings.
Each component and subtest must map to its actual claim, method, observation, and acceptance obligations.
The binding must preserve the original task meaning, regimes, independence rules, baselines, failure conditions, and known limits.
A title match, count match, or generic capability label is insufficient.
Changing corpus content must invalidate its old binding, even when the task identifier stays unchanged.

Language acceptance requires compilation, reference execution, and adverse controls for each required task encoding.
Small fixtures can establish encoding behavior, but cannot replace required real evidence or establish a scientific solution.
An unsupported required method or unencoded subtest blocks complete language coverage.
Open scientific questions do not require invented answers.
The system must express and evaluate candidate claims and retain unmet scientific obligations.

**SCL-072.** Required model and observation families extend beyond the nine demonstration branches.
The standard library must implement the families required by the complete corpus.
Each family needs typed source interfaces, readable equations or procedures, error contracts, and admitted evidence routes.

| Earth Challenge area | Required language and library capability |
| --- | --- |
| Atmosphere, weather, and electricity | Reactive chemistry, aerosols, radiation, cloud microphysics, electrification, turbulence, and extreme-event prediction. |
| Climate, coasts, and cryosphere | Feedbacks, tipping, ice damage, fracture, phase changes, coastal movement, and coupled water and energy budgets. |
| Deep Earth, planets, and space weather | Planetary materials, gravity, rotation, electromagnetism, conducting fluids, plasma, orbital forcing, and comparative planetary boundary conditions. |
| Earthquakes, slopes, and volcanoes | Rupture, damage, contact, friction, seismic waves, granular flows, magma, moving interfaces, and disaster cascades. |
| Water, landscapes, resources, and engineered ground | Multiphase flow, transport, reactions, evolving networks, material deformation, extraction, storage, and intervention. |
| Oceans, ecosystems, and biogeochemistry | Mixing, circulation, reaction networks, species and population dynamics, nutrient limits, and ecological transitions. |
| Geological history, fossils, and origins of life | Joint chronology, preservation, phylogenetic and spatial graphs, evolutionary alternatives, biosignature discrimination, and laboratory evolution. |
| Measurement, inverse design, and human consequences | Observation retrieval, calibration, survey design, causal exposure, health outcomes, adaptation, and explicit intervention limits. |

Discrete, continuous, hybrid, network, particle, and field models must retain their distinct semantics.
An admitted extension can implement a required family without adding a new language keyword.
That extension must expose its meaning and satisfy the same compiler and evidence requirements.
An opaque external call cannot close a family gap.

**SCL-073.** The language must express all eight evaluation families in the corpus.
These families are forecast, process, history, inverse, causal, measurement, survey, and experiment.
The `experiment` block must support an admitted method for each applicable mode.
An observation-only study must not require an invented differential equation or numerical solver.

A causal study must state its estimand, intervention, control, exposure, confounders, and identification assumptions.
A survey must state selection, sampling effort, detection, resolution, and coverage limits.
A measurement study must state calibration, retrieval assumptions, reference information, and uncertainty propagation.
A laboratory study must keep interventions, controls, replicates, contamination checks, and observation custody.
Observation design must account for adaptive acquisition and its effects on subsequent inference.
Data assimilation must retain observation exposure and distinguish analysis from an issued forecast.

Each family needs a source example, an independent reference, and a plausible adverse candidate.
The examples must include complete held-out events, sites, histories, or campaigns where the corpus requires them.

**SCL-056.** The language must support source-authored investigations for all nine required branches.
Each branch must satisfy its full adopted regime matrix.
A narrow example must not close an entire branch.
The pilot contract remains authoritative for detailed physics and data requirements.

| Branch | Required scientific description | Required observation or failure distinction |
| --- | --- | --- |
| OneStrata | Chronology, fossils, sedimentary history, and linked historical inference. | Keep independent dates, preservation, prior influence, and alternative histories. |
| Flooding | Runoff, groundwater, river/floodplain flow, structures, and compound boundaries. | Distinguish issue-time forecasts from later reconstructions. |
| Carbon cycle | Land, atmosphere, ocean, rivers, burial, weathering, and climate feedback. | Keep component budgets, shared errors, and geological time support. |
| Oil extraction | Multiphase flow, wells, heat, reactions, fractures, and geomechanics. | Distinguish operating predictions from formation claims. |
| Mineral excavation | Grade, geometry, staged excavation, support, groundwater, and reactive transport. | Keep sample support and downstream environmental consequences. |
| Wildfire | Ignition, fuels, moisture, spread, atmosphere, heat, and emissions. | Distinguish fire occurrence, spread, smoke, and post-fire effects. |
| Harmful algal blooms | Hydrodynamics, nutrients, species, growth, toxins, and oxygen where claimed. | Chlorophyll alone must not establish toxicity. |
| River formation | Sediment transport, incision, moving geometry, topology, uplift, and base level. | Keep no-change controls and uncertain dated landforms. |
| Reservoir formation | Deposition, burial, maturation, migration, traps, seals, and preservation. | Include dry holes and alternative charge histories. |

**SCL-057.** The following links must preserve their shared states, chronology, uncertainty, and conservation obligations:

- `L-TIME-GEOLOGY`: chronology and geological history across dependent models.
- `L-WATER-CARBON`: water, sediment, carbon, and wetland exchanges.
- `L-EXTRACTION-WATER`: extraction, groundwater, deformation, and carbon consequences.
- `L-REACTION-PROPERTIES`: chemical changes to material and flow properties.
- `L-FIRE-LAND-WATER-CARBON`: fire effects on land, water, carbon, and nutrients.
- `L-RIVER-NUTRIENT-HAB`: river and catchment delivery to receiving waters.
- `L-SOURCE-TO-RESERVOIR`: deposition and organic matter through formation to extraction inputs.

The implementation must not break shared uncertainty by independently resampling the same physical quantity.
It must not omit an adverse downstream result from an aggregate success claim.

## 19. RSI execution and feedback

**SCL-058.** An RSI campaign must identify the baseline, proposed change, permitted inputs, and evaluation protocol.
The system must bind every result to the actual candidate source and model version.
The protocol must separate exploration from confirmation.
An agent must not change acceptance thresholds after it observes confirmation outcomes.

**SCL-080.** Adaptive RSI evaluation must account for selection across the whole campaign.
The campaign must retain candidate generation, tuning, retries, stopping, shared ancestry, and confirmation exposures.
Repeated nominally valid intervals must not imply a valid post-selection improvement claim.
The policy must specify its risk accounting and any fresh confirmation requirement.
Changing the evaluator requires separate admission and independent confirmation before its decisions can authorize training.

**SCL-059.** A reward must identify the scientific result that justifies it.
It must keep numerical, statistical, empirical, and qualification conditions.
Formatting a valid certificate must not earn scientific-improvement credit by itself.
Unresolved assumptions must not become training facts.
Promotion requires the separate campaign policy and current evidence.
SCL-110 distinguishes validity, reward eligibility, measured improvement, and checkpoint promotion.

**SCL-060.** A changed model, dataset, calibration, method, or trust dependency must trigger applicability review.
The system must invalidate affected results when the required relation no longer holds.
Revoked or exposed evidence must not remain eligible through a cache.
Unchanged evidence can be reused only through a checked dependency relation.

## 20. User tools and diagnostics

**SCL-061.** The installed tools must provide these versioned operations:

| Operation | Required result |
| --- | --- |
| `new` | A readable study template and an explicit input list. |
| `format` | Stable source formatting with preserved meaning. |
| `check` | Syntax, type, effect, and scientific-interface diagnostics. |
| `explain` | Expanded models, procedures, assumptions, inputs, and claim obligations. |
| `compile` | An executable plan, source map, and checked compilation evidence. |
| `run` | Execution records and outputs under stated resource limits. |
| `certify` | Evidence-derived verdicts for the requested claims. |
| `replay` | Independent rechecking against exact source and evidence identities. |
| `diff` | Scientific changes and their affected claims. |

The target command form is `scicert language <operation>`.
This form is a version 1.0 delivery requirement.
Current prototype commands can have different names and narrower scope.
The installed help must identify supported versions and features.

**SCL-062.** A diagnostic must state the source location, problem, expected meaning, and available correction.
The diagnostic must use the scientist's names.
It must not require knowledge of an internal proof term.
The detailed view can expose that term and its unresolved obligation.

Example diagnostic:

```text
flood.sci:18:24
The rainfall input has unit m.
The model requires a rainfall rate with unit m/s.
Use the observation duration to calculate the rate.
SciCert did not change the input.
```

The tool must not automatically change a scientific assumption to make a check pass.
Suggested changes must remain visible to the author.

**SCL-063.** The normal authoring path must hide generated identifiers and certificate serialization.
It must expose scientific assumptions, units, scope, and unresolved evidence.
Documentation must include examples from all nine branches.
It must also include the complete Earth Challenge encoding inventory and examples of all eight evaluation families.
Each example must identify its actual support limits.

### 20.1 Admission of other scientific disciplines

**SCL-083.** A new discipline must use the existing language, claim graph, compiler contract, and evidence authority rules.
Its profile must declare types, mathematical meanings, method interfaces, observation models, and applicable assurance layers.
It must also declare units, identities, uncertainty, failure behavior, resource limits, and intended-use boundaries.
Any new primitive requires an admitted denotation and the required implementation or translation evidence.
A library installation must not grant new proof authority or bypass the verifier.

Admission requires a useful positive, a plausible scientific negative, and an independent reference.
It also requires a scientist-readable study, installed replay, and review by an independent domain specialist.
New profiles must not require a fork of the trusted core or an Earth-specific record.
An unknown or unsupported profile must fail explicitly.
The process must support further disciplines without a fixed list of domain names in the core.

**SCL-084.** Completion requires three independent demonstrations outside Earth science, in addition to the complete Earth portfolio.
The [cross-science acceptance contract](../specification/scientific-language-cross-science.json) defines their required evidence and parallel owners.
Each demonstration must use fresh real observations and the same installed source-to-certificate system.
The examples below define minimum scientific distinctions; independent domain owners must adopt the actual data and thresholds.

| Demonstration | Required scientific content | Required adverse control |
| --- | --- | --- |
| Astronomy | Infer an orbital or stellar target from time-resolved observations with instrument response, observer/time references, selection, and joint uncertainty. | Reject a plausible result that changes a time reference, ignores selection, or uses the same fitted observations as independent confirmation. |
| Biology | Predict a held-out biological response from a population or reaction-network model with biological replicates, assay calibration, batch effects, and intervention assumptions. | Reject replicate leakage, a batch-confounded response, or a causal claim supported only by association. |
| Chemistry | Predict measured kinetics or equilibrium under changed conditions with species, stoichiometry, charge, thermodynamic conventions, detection limits, and parameter uncertainty. | Reject a species/charge imbalance, inconsistent equilibrium convention, or accurate fitted values with failed held-out conditions. |

Each demonstration must retain code verification, instance error evidence, statistical inference, empirical validation, and a scoped adequacy decision where applicable.
It must include both a supported useful result and a scientifically wrong candidate with valid syntax.
A separate pure-mathematics control must establish a theorem without inventing empirical validation.
The same control must fail if it requests an empirical conclusion without empirical evidence.
These demonstrations establish specified profiles, not universal qualification of their entire disciplines.

## 21. Language usability acceptance

**SCL-064.** At least six scientists outside the implementation team must complete the authoring trial.
The group must cover at least three required pilot domains.
The trial must record prior programming and Lean experience.
At least three participants must have no prior Lean experience.

Give each participant the language reference and a stated input package.
Permit up to 30 minutes for the common tutorial.
Then give each participant the following tasks:

1. Identify the model, target, observations, and assumptions in an unfamiliar study.
2. Change a forcing input and one declared model parameter.
3. Correct an introduced unit or time-reference error.
4. Add an independent observation comparison.
5. Run the supported study and explain its layer verdicts.

At least five participants must complete all tasks within 60 minutes after the tutorial.
They must not edit generated JSON or Lean.
An implementer must not operate the tools for them.
Record every intervention, failed task, and misunderstanding.
An independent scientist must check the scientific meaning of each submitted study.

**SCL-065.** A separate read-only trial must test interpretation of certification limits.
Every participant must distinguish a mathematical result from empirical qualification in the supplied examples.
Every participant must identify an unresolved assumption and an unsupported regime.
A critical misunderstanding blocks the usability gate until a revised trial succeeds.
These thresholds are project acceptance criteria, not claims about a general user population.

**SCL-086.** The authoring trial must also include independent scientists from astronomy, biology, and chemistry.
At least one participant from each added discipline must complete the tasks in SCL-064.
The original Earth-domain trial remains required.
Each added participant must explain code verification, solution verification, validation, and the limits of the resulting qualification.
The recorded study must use the common language without editing generated JSON, Lean, or the trusted core.

## 22. Acceptance and adverse controls

**SCL-066.** Each requirement must have a positive case, an adverse case, and an independent reference where applicable.
The [conformance matrix](../specification/scientific-language-conformance.json) assigns the cases and existing ledger checks.
Dogfooding must distinguish accepted syntax, executed calculations, checked claims, empirical support, and qualified use.
An expected unsupported result can pass a rejection test while leaving the requested scientific capability unmet.
An external reference calculation is test evidence, not an automatically issued SciCert certificate.
The [dogfooding record](../examples/language_dogfood/README.md) retains concrete programs and observed limits.
The following controls are mandatory:

| Area | Positive acceptance | Adverse control | Independent reference |
| --- | --- | --- | --- |
| Syntax | Parse and format every required construct. | Ambiguity, confusable names, invalid imports, and resource exhaustion. | Grammar oracle and bounded parser proof. |
| Types | Preserve units, shapes, frames, epochs, and effects. | Wrong support, affine arithmetic, hidden effects, and missing-data coercion. | Independent derivations and Lean denotations. |
| Execution | Reproduce values, attempts, failures, and declared effects. | Dropped failures, resumed duplicate draws, and order-dependent selection. | Reference interpreter and analytical traces. |
| Compilation | Preserve original source meaning through each admitted pass. | Changed IR, target, law, source map, or unproved optimization. | GeoLean proof replay and independent execution. |
| Coupling | Close the required budgets over the full horizon. | Duplicated flux, wrong sign, wrong epoch, or omitted feedback. | Analytical or independent numerical references. |
| Observations | Keep chronology, detection, calibration, and covariance. | Reworked fossils, correlated dates, censoring, and validation leakage. | Independent raw-data calculations and observations. |
| Statistics | Verify the actual procedure and required law. | Hidden stopping, selection, failed draws, or false independence. | Analytical laws and qualified method references. |
| Historical inference | Preserve supported alternatives and uncertainty. | Collapsed age modes or an unjustified unique history. | Controlled generative cases and independent real constraints. |
| Pilot use | Run fresh inputs with useful positive results. | Plausible wrong predictions and missing regimes. | Independent observations, users, and comparison methods. |
| RSI | Award only policy-eligible scientific improvement. | Confirmation reuse, changed thresholds, and stale evidence. | Independent campaign reconstruction. |

**SCL-067.** Each pilot must include fresh real inputs and independently adopted success criteria.
Its acceptance must include a useful positive and a scientifically wrong, valid-format candidate.
Synthetic examples can test mechanisms.
They must not replace required real observations.
An unavailable dataset remains an unmet obligation.

**SCL-068.** Full completion requires all language checks and all existing project checks.
The semantic acceptance engine must evaluate the language evidence and every required W55 predicate.
It must also check every required Earth task, component, and subtest binding under SCL-071.
It must check the cross-science demonstrations, profile admission, and authoring requirements in SCL-081 through SCL-086.
It must check the submission routes, verification aspects, and scientific mechanism controls in SCL-087 through SCL-104.
The application controls in SCL-105 through SCL-110 are also required.
The frontier research contracts and controls in SCL-111 through SCL-118 are also required.

It must not require its own terminal report as prerequisite evidence.
Status labels, signatures, or test totals alone must not establish completion.

## 23. Parallel implementation interfaces

**SCL-069.** Keep the existing 46 tasks and six additional language tasks.
The 52-task decomposition is a work allocation, not a limit on possible concurrency.
Preparation can start against versioned interfaces.
Acceptance consumes completed evidence.

| Interface | Primary owner | Required handoff |
| --- | --- | --- |
| Scientific types and effects | PP01 | Constructors, indices, typing rules, and Lean denotations. |
| Syntax and source maps | PP02 syntax tasks | Grammar, AST, parser obligations, and diagnostic positions. |
| Execution semantics | PP02 semantics tasks | Interpreter, trace model, outcomes, and safety obligations. |
| Compilation | PP02 compiler tasks | Typed IR, pass contracts, translation evidence, and preservation proofs. |
| Physical and numerical methods | PP03 and PP04 | Model meaning, method interfaces, coupling, and error obligations. |
| Statistics and uncertainty | PP05 and PP06 | Laws, procedures, inference, and risk/error composition. |
| Observations and scientific scope | PP07 | Measurement meaning, chronology, validation, and identification limits. |
| Modules and campaigns | PP08 | Admission, locks, effects, exposure, and evidence lifecycle. |
| Runtime and native checking | PP09 | Resource behavior, environment binding, replay, and proof audits. |
| Foreign methods and real studies | PP10 | Actual producers, datasets, user workflows, and independent review. |

Use the path reservations in the parallel manifest.
Publish incompatible interface changes under a new version.
Reference workers must keep independent expected results and separate output paths.
Do not wait for complete language delivery before acquiring pilot data or developing mathematical methods.

Earth task encodings can proceed concurrently in separate task namespaces.
Use `examples/scientific-language/earth/GCnnn/` for each task's source and fixtures.
Use separate implementation and independent-reference artifact directories under the assigned package.
Each task consumes the syntax, type, model, observation, and method interfaces that it actually uses.
An interface stub permits preparation, but does not satisfy an acceptance dependency.

PP10 alone integrates the complete coverage matrix and ledger; it must not become a preparation barrier.
Schedule all ready tasks within available resources and preserve the existing path reservations.

Prepare the astronomy, biology, and chemistry demonstrations concurrently in separate domain namespaces.
Each consumes the existing syntax, semantics, compiler, numerics, statistics, observation, and runtime interfaces as needed.
Use separate producer and independent-reference workers or sessions for each demonstration.
Domain preparation must not wait for completion of the Earth portfolio.
PP10 integrates evidence only after the required interfaces and independent reviews are available.

## 24. Versioning and implementation status

**SCL-070.** Version 1.0 must not silently reinterpret version 0.1 programs.
Migration must show changes in source, types, effects, and claim meaning.
Historical certificates keep their original semantics and trust scope.
The existing `scicert` APIs and `SciCert.*` Lean namespaces remain stable unless a separate version change authorizes migration.

The current implementation has a bounded parser, typed IR, interpreter, functions, imports, conditionals, and iteration.
It also has translation checks and Lean proofs for limited cases.
Those components are an implementation base.
They do not establish this complete version 1.0 specification.

The example programs in this document use the required target language.
They must not be advertised as current executable demonstrations.
The conformance matrix must keep that distinction.
W55-LANG01 remains the final language completion gate.

## 25. Traceability

| Existing ledger check | Required specification sections |
| --- | --- |
| W38-LANG01 | 3–5, 7–8, 11, 14 |
| W39-LANG01 | 2–5, 17, 20, and the grammar |
| W39-LANG02 | 5–7, 11, 13 |
| W39-LANG03 | 3, 14–15, 22 |
| W40-LANG01 | 6, 17, 24 |
| W43-LANG01 | 7–9, 18 |
| W44-LANG01 | 11–12, 19 |
| W46-LANG01 | 7, 10–12, 18 |
| W49-LANG01 | 6, 10–13, 19 |
| W50-LANG01 | 13, 15, 20 |
| W51-LANG01 | 6, 16–18 |
| W48-LANG01 | 14–17, 20, 22 |
| W53-LANG01 | 2, 16, 20–21, 24 |
| W52-LANG01 | 16, 18, 21–22 |
| W54-LANG01 | 15, 21–22 |
| W55-LANG01 | 1, 22, 24–25 |

The machine-readable matrix maps every SCL requirement to its owner and acceptance checks.
The original 48 LANG acceptance scenarios remain required.
The matrix adds specification-level cases without replacing those scenarios.
All existing PIL, SCI, RSI, E2E, and USE obligations remain required.
Section 28 adds application-boundary controls under the same language gates and owners.

## 26. Technical terms and writing rules

Use each technical term with the meaning below.
These are project technical nouns for software, mathematics, statistics, and geoscience.
They are not additions to the official STE dictionary.

| Term | Meaning in this specification |
| --- | --- |
| Artifact | An immutable input, output, or evidence record. |
| Assumption | A premise that the claim requires. |
| Calibration | A process that relates measurements or model parameters to reference information. |
| Closure | A function together with the immutable values that it captures. |
| Constraint | A predicate that restricts a mathematical model or its admissible inputs. |
| Certificate | A source-bound collection of claims, evidence, and verdicts. |
| Chronology | A model of event ages, ordering, and their joint uncertainty. |
| Claim | A precisely stated assertion about a specified subject. |
| Compiler | Software that transforms source into an executable plan and claim obligations. |
| Conformance | Satisfaction of a specified requirement. |
| Coupling | A defined exchange between component models. |
| Denotation | The mathematical meaning of a language object. |
| Discrepancy | A stated difference between a model and the physical system. |
| Effect | An observable operation beyond pure calculation. |
| Estimand | The precisely defined quantity that an inference procedure seeks to estimate. |
| Epoch | The reference origin of a time or age system. |
| Evidence | Information that supports a particular obligation under stated trust conditions. |
| Field | A quantity defined over stated spatial and temporal support. |
| Foreign interface | A typed boundary to an external method, dataset, or service. |
| Fuel | An explicit finite budget for semantic steps or recursive calls. |
| Idempotency | A service contract under which repeating an identified request does not repeat its scientific side effect. |
| Identified set | The conclusions compatible with the evidence and assumptions. |
| Inference | Derivation of conclusions from data, a model, and stated assumptions. |
| Intermediate representation, or IR | A typed representation between source and the executable plan. |
| Kernel | The small checker that accepts formal proof terms. |
| Law | A specified probability measure or conditional probability kernel. |
| Lineage | The recorded origins and transformations of an artifact. |
| Model | A mathematical description of a scientific system. |
| Observation operator | The map from a physical or model state to a measured quantity. |
| Posterior | A conditional distribution derived from a prior and a likelihood. |
| Profile | An admitted scientific method with explicit scope and evidence requirements. |
| Protocol | The adopted rules for an investigation or evaluation. |
| Qualification | A decision about a stated use based on applicable evidence. |
| Refinement | A proved relation between representations with explicit permitted differences. |
| Regime | A stated range of physical conditions or operating conditions. |
| Replay | Rechecking recorded computations or evidence against their bound inputs. |
| Risk | The stated probability of an adverse event under a specified law. |
| RSI | Recursive self-improvement through proposed changes and controlled evaluation. |
| Semantic preservation | Preservation of the specified meaning during a transformation. |
| Solver | An implementation that calculates a candidate solution to a model. |
| Support | The spatial, temporal, or probabilistic domain to which a value applies. |
| Target | The model-defined quantity or proposition that the study seeks to establish. |
| Trace | The ordered record of observable execution events. |
| Translation certificate | Evidence that a particular translation satisfies a proved validator contract. |
| Validation | Comparison with observations under an adopted scientific protocol. |
| Verification | Checking a specified mathematical or computational obligation. |
| Witness | Producer-supplied information that a checker uses to establish a claim. |

Technical verbs include `parse`, `compile`, `interpolate`, `resample`, `bind`, and `decode`.
Use these verbs only for their stated software or scientific operations.
Use one term for each item throughout the user documentation.

Keep an instruction to one action where possible.
Use no more than 20 words in a procedural sentence.
Use no more than 25 words in a descriptive sentence.
Keep paragraphs short and define necessary technical terms.

The writing references are the official [ASD-STE100 overview](https://www.asd-ste100.org/about_STE.html)
and [Issue 9 specification](https://www.asd-ste100.org/assets/files/ASD-STE100_ISSUE9.pdf).
Issue 9 was released on 15 January 2025.
The present document applies that writing approach to a new software specification.
Its language requirements are original project requirements.

## 27. Scientific submissions and verification coverage

### 27.1 Formats, meanings, and evidence routes

**SCL-087.** SciCert must accept scientific submissions through more than its native authoring language.
Required routes include derivations, formal proofs, symbolic results, executable workflows, supplied results, services, and learned models.
They also include observations, physical experiments, inverse explanations, designs, evidence syntheses, qualitative arguments, negative results, streams, and mixed submissions.
The [solution coverage contract](../specification/scientific-solution-coverage.json) defines the required route tests and verification aspects.

Submission formats, scientific claim kinds, verification methods, and evidence authority are separate dimensions.
A notebook can contain a proof, an empirical analysis, or both.
A document can state a correct result without supplying enough evidence to certify it.
A candidate can arrive from a person, an instrument, an agent, or a software service.
The producer identity must not change the required scientific evidence.

Required containers include text, mathematical notation, proof objects, source code, notebooks, containers, binaries, model weights, structured records, and observation files.
Multimodal material includes images, spectra, sequences, audio, video, and annotated records where scientifically relevant.
A physical specimen or apparatus uses a recorded identity and observation chain, not a fabricated digital copy.
The adapter registry must remain open to additional formats and methods.
An unavailable adapter produces an explicit unsupported ingestion result, not a scientific refutation.

**SCL-088.** An adapter must preserve the original submission and expose its interpreted scientific meaning.
It must bind exact artifact versions, extracted passages or cells, units, indices, assumptions, and requested conclusions.
The generated native representation must include a source map and a readable interpretation record.
The scientist must not need to rewrite the original work in SciCert or edit generated certificates.

An ambiguous statement requires an explicit adopted interpretation before certification.
An automated extraction or language-model interpretation is a proposal until its meaning is checked through the admitted route.
A formal proof about that interpretation must not be advertised as proof of an unchecked natural-language translation.
Importer correctness requires checked translation evidence for the semantics that the importer claims to preserve.
Review of an informal argument must remain distinct from mechanized proof.

Parsing, formatting, and evidence checking must not execute embedded producer code or obey instructions found inside artifacts.
Executable reproduction belongs in the authorized runner with bound inputs and effects.
Original artifact identity, successful decoding, semantic correspondence, and scientific correctness require separate results.
Missing material must remain missing; the adapter must not invent an execution, observation, or proof.

The following fragment describes imported material without running its original producer:

```sci
submission proposed_result {
    artifacts = original_files;
    claims = requested_claims;
    interpretation = adopted_interpretation;
    provenance = original_lineage;
    access = evidence_access_policy;
    adapters = admitted_adapters;
}
```

Its containing module must supply the typed inputs and the applicable assurance plan.
The `claims` field contains requested meanings, not established claim objects.
Adapters expose checked typed views after their admission, access, and interpretation obligations are satisfied.
The submission does not establish any result merely because its fields are present.

### 27.2 Verification aspects and applicability

**SCL-089.** Every assurance plan must resolve the complete verification-aspect inventory for its requested claims.
The inventory includes meaning, mathematics, model adequacy, implementation, calculation error, measurement, lineage, study design, statistics, and causality.
It also includes validation, uncertainty, sensitivity, transfer, reproducibility, evidence dependence, authority, resources, decision adequacy, and lifecycle.

Applicability is `REQUIRED`, `NOT_APPLICABLE`, or `UNRESOLVED`.
It is separate from the five evidence verdicts in section 14.
An unresolved applicability decision blocks qualification of the affected claim.
An approved not-applicable decision does not count as successful evidence.

The adopted question, target, method, actual operations, and evidence dependencies determine applicability.
A file format or submitter-selected route must not remove an obligation.
Mixed submissions inherit the union of applicable obligations from their components and connecting arguments.
The explanation must show each decision, its reason, policy authority, and exact scope.
Changing the question or route requires a new applicability assessment.

### 27.3 Required solution routes

**SCL-090.** Analytical, symbolic, and formal solutions must retain domains, quantifiers, side conditions, and the exact requested proposition.
Symbolic identities must preserve branches, singularities, limiting operations, and approximation conditions.
A computer algebra result is a candidate until its claimed identity or bound is checked.
An external proof system needs an admitted proof translation or sound checker with the required GeoLean evidence.
An imported success flag, unsupported axiom, or trusted oracle must not become a kernel-checked theorem.

Formal proofs can concern abstract objects without a physical clock, spatial domain, or observation model.
An informal derivation can receive an attributed review result while formal obligations remain open.
The report must distinguish the original assertion, adopted formal proposition, checked proof, and remaining interpretation assumptions.

**SCL-091.** Executable submissions must support existing scientific code and results from external languages and tools.
Required inputs include scripts, notebooks, binaries, containers, accelerator programs, remote services, and stored solver outputs.
Notebook evidence must bind cell order, hidden state, dependencies, and the executed content.
A result must not inherit a source-verification claim from a different build or unexecuted notebook.

A supplied result can satisfy an independently checked mathematical or numerical claim without rerunning its original producer.
Such evidence does not establish the producer's implementation or historical execution.
Verified compilation applies to the native program and any separately admitted source translation.
It must not imply verification of every external producer language or binary.
Black-box outputs retain explicit identity and provenance limits.

**SCL-092.** Experimental and observational submissions must preserve the complete measurement chain relevant to the claim.
This chain includes specimens, instruments, preparation, calibration, acquisition, transformations, annotations, selection, and rejection.
The study must identify its measured quantity, observation operator, reference information, and relevant systematic uncertainty.
A matching unit or file hash alone does not establish measurement validity.

Image crops, coordinate changes, spectral processing, segmentation, sequence alignment, and human labels must retain their scientific correspondence and error contributions.
Biological replicates, technical repeats, sites, subjects, instruments, and batches must keep their distinct sampling roles.
Physical experiments must retain controls, apparatus conditions, interventions, detection limits, and deviations from the protocol.
A proposed experimental procedure is not an executed experiment.
Robotic or remote execution requires separately authorized actions and actual execution records.

**SCL-093.** Data analyses and explanatory solutions must identify the exact estimand and the limits of identification.
Prediction, association, causal effect, mechanism, parameter recovery, and historical explanation are distinct claims.
The system must keep selection, missingness, censoring, confounding, multiplicity, and adaptive analysis where they affect the result.
An exploratory discovery needs an explicit confirmation route before it receives a confirmatory claim.

A compatible explanation must not become a unique mechanism without identification evidence.
Agreement on observed values must not establish an unobserved counterfactual.
A nonidentifiable target can produce a qualified identified set or a stated information limit.
The system must not force an unjustified unique answer.
Simulation-based inference must bind its simulator, summary statistics, selection, and approximation error.
Convergence diagnostics or asymptotic results must not become finite-run accuracy guarantees without the required conditions.

**SCL-094.** Learned-model submissions must bind the actual predictor and its inference procedure.
Bindings include weights or service identity, preprocessing, feature construction, prompts, retrieval, decoding, and postprocessing where used.
The evidence must state training and evaluation exposure, model ancestry, and any unknown provenance.
A changed service, checkpoint, prompt, or retrieval corpus requires applicability review.

A scientific surrogate must retain approximation, regime, and uncertainty obligations for the target it replaces.
Constraint satisfaction on sampled points does not establish a universal physical law.
A performance certificate must not imply verified training, known training data, or verified neural-network internals.
Unknown training provenance can limit claims without preventing appropriately scoped prediction evaluation.
A learned judge is another model, not an independent observation or expert authority by default.
Its evaluation contract must retain validation evidence and dependence on the candidate.

**SCL-095.** Optimization, design, and control solutions must distinguish feasibility, local optimality, global optimality, robustness, and performance.
They must state objectives, constraints, operating regimes, and numerical or statistical error in each decision criterion.
A solver's success flag is insufficient evidence of any of these properties.
An optimality claim needs the applicable bound, certificate, or proof over its stated search domain.

A designed material, apparatus, or intervention needs separate evidence for its predicted and realized properties.
Closed-loop claims must include the controller, observed plant, delays, actions, feedback, and disturbances.
Offline performance must not automatically establish online behavior.
Checking a proposed action must not execute that action.

**SCL-096.** Supported scientific conclusions must include counterexamples, null results, impossibility, infeasibility, nonidentifiability, and useful partial results.
The scientific conclusion and the verification verdict must remain separate.
A correctly verified refutation can be an established scientific result.
Failed search, a nonsignificant test, and an unsupported candidate do not by themselves establish impossibility, equivalence, or absence.

A counterexample must satisfy the original proposition's premises and refute its actual quantified conclusion.
An unlikely observation is not a logical refutation of a probabilistic model.
Empirical falsification must retain measurement uncertainty and statistical error.
An absence or equivalence claim must state its detection, effect-size, power, and uncertainty requirements where applicable.

A partial result must identify which original obligations it establishes and which remain open.
The report must not silently narrow the original scientific question.
RSI can use these results only under a policy that distinguishes information gained from positive predictive improvement.

**SCL-097.** Literature syntheses, qualitative arguments, and expert assessments must preserve their evidence and interpretation procedures.
A citation is evidence of a reported statement, not verification that the statement is true.
A synthesis must retain search scope, inclusion rules, exclusions, study dependence, contrary findings, and relevant publication or reporting bias.
Reused cohorts, shared instruments, common code, and overlapping source studies must not count as independent support.

Qualitative studies must state concepts, coding rules, observation selection, interpretation, and applicable disagreement or reflexivity procedures.
Expert judgments must have named scope, provenance, reasons, and an admitted review policy.
Human review can support an attributed empirical or interpretive warrant.
It cannot silently create a mathematical theorem or population-wide probability guarantee.
Retractions and substantive corrections must propagate through dependent claims.

```sci
validation archive_assessment {
    subject = declared_historical_explanation;
    evidence = reviewed_archive_records;
    protocol = adopted_interpretation_protocol;
}
```

This fragment uses typed inputs from its containing module.
Its protocol defines the conclusion, admissible records, interpretation rules, and reviewer authority.
The resulting assessment remains limited to those records and assumptions.

### 27.4 Composition, reproduction, and changing evidence

**SCL-098.** A mixed solution must expose the complete argument that connects its evidence to the final claim.
Each connection must preserve targets, domains, units, populations, chronology, assumptions, and evidence authority.
Shared data, model ancestry, calibrations, and numerical methods must retain their dependence.
The same uncertainty contribution must not be counted twice or silently removed.

Circular calibration, self-validation, and mutual citation do not create independent support.
Scientific feedback equations require their declared mathematical solution semantics; they do not justify circular evidence.
Independent component success is insufficient when their composition changes stability, error, selection, or physical meaning.
The report must retain conflicting admissible evidence and explain the policy that resolves or limits the conclusion.

**SCL-099.** A certificate must state which kind of reproduction its evidence supports.
Rechecking a proof, replaying an execution, reanalyzing the same data, and replicating with independent observations are different activities.
Bitwise equality is distinct from numerical agreement or agreement under a stochastic law.
A checked mathematical proof establishes its exact formal proposition relative to its accepted logical foundation.
None of these activities alone establishes an empirical conclusion beyond its stated assumptions and scope.

Restricted or proprietary evidence requires an explicit access and review contract.
The report must identify which checker could inspect which original material and which checks remain unavailable.
An attestation or content hash alone must not establish the contents' scientific properties.
An admitted cryptographic proof or trusted review supports only its precise verified or attributed statement.
Unavailable independent reproduction must remain visible and block claims whose policy requires it.

**SCL-100.** Streaming and adaptive studies must define the exact evidence cutoff for each issued claim.
They must retain late records, corrections, drift, repeated testing, adaptive acquisition, and policy changes where applicable.
A claim about the current prefix must not become a guarantee about an unobserved future stream.
Stopping, alarms, intervention changes, and resource-triggered selection belong to the actual procedure.

Corrections, retractions, changed calibrations, and revoked dependencies must invalidate affected qualifications and training eligibility.
The record must retain the earlier decision, its evidence, and the reason for the new decision.
A remaining theorem can stay mathematically valid while its application loses qualification.

### 27.5 Coverage, acceptance, and honest limits

**SCL-101.** Broad science support must be demonstrated across mathematical and observational mechanisms, not only discipline names.
Required controls cover continuous fields, discrete networks, hybrid events, stochastic hierarchies, complex operators, and non-Euclidean reference systems.
They also cover molecular constraints, population evolution, human constructs, algorithms, laboratory apparatus, coupled scales, qualitative history, and measurement surveys.
The solution coverage contract defines a positive, adverse, and independent reference case for each family.

These controls must use the same core types, compiler interfaces, and evidence rules.
Three renamed ordinary-differential-equation examples must not establish broad scientific coverage.
Controlled mechanism fixtures can establish formal or computational behavior.
They do not replace the required real Earth and cross-science demonstrations.
An unsupported required family remains a completion blocker.

**SCL-102.** Completion must exercise every required submission route through the installed verification system.
Each route needs a useful supported case, a plausible scientific adverse case, and an independent reference.
Tests must also cover mixed routes and changes of artifact format that preserve scientific meaning.
A consistent cross-format result must retain the same scientific obligations and authority limits.
Repackaging one dataset must not count as independent observations.

The acceptance matrix must include invalid imports, changed meanings, missing evidence, unsupported methods, and unresolved applicability.
It must also include a scientifically valid negative result and a valid supplied result with no historical execution claim.
All original scientific and language gates remain required.
Planning labels, file presence, hashes, and matrix counts do not satisfy these execution requirements.

**SCL-103.** Reports must distinguish intake failure, unsupported checking, missing evidence, scientific refutation, and use-specific rejection.
A malformed file does not prove its scientific claim false.
A false scientific hypothesis can have a valid refutation certificate.
An unsuccessful numerical method does not prove that the mathematical problem has no solution.
An unqualified application can still contain valid mathematical or partial scientific results.

Each result must name the exact claim, conclusion, applicability decisions, evidence verdicts, and unresolved obligations.
The aggregate decision must preserve mandatory failures and conflicting evidence.
User tools must explain what additional information or admitted method would permit the next check.
They must not promise that every true scientific statement is automatically decidable or provable.

**SCL-104.** New solution methods must enter through a defined extension and review process.
The process must declare representation, semantics, applicable aspects, evidence consumers, resource bounds, and authority limits.
It must include independent positive and adverse controls before admission.
An unknown method must remain inspectable as a submission while unsupported certification is stated explicitly.

Route adapters, scientific mechanisms, and independent references can be developed in parallel under separate path reservations.
Their acceptance waits only for the interfaces and evidence they actually consume.
The shared scientific claim model must remain stable across these routes.
Universal scientific scope is an architectural requirement, not a claim that every future method or unanswered problem is already supported.

## 28. Formal proof, scientific discovery, and supported use

### 28.1 What SciCert adds to Lean

Lean checks formal propositions relative to their definitions and logical assumptions.
Its ecosystem also provides proof replay, axiom inspection, and comparison with independently supplied target statements.
Those capabilities must be reused where suitable; they are not unique SciCert innovations.
See the [Lean proof validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

SciCert must connect that formal evidence to scientific interpretation, observations, execution, uncertainty, and a stated use.
It must keep the full argument and its limits accessible through one interface.
GeoLean supplies the Lean formal layer within that system.
SciCert does not provide a stronger logical foundation or convert empirical assumptions into mathematical facts.

The same scientific infrastructure could be built directly around Lean or another suitable formal system.
The SciCert language is this project's required authoring and integration interface.
It is not a logical prerequisite for every scientific certificate or proof-search training system.
For an already formalized mathematical theorem, Lean and an appropriate challenge-checking environment can be sufficient.

### 28.2 Relativistic models and discovery analyses

**SCL-105.** Relativistic models must distinguish proper time, coordinate time, observer frames, charts, and applicable causal relations.
Their contracts must state metric conventions, transformation domains, and any time-orientation or global-time assumptions.
A valid transformation can reverse coordinate ordering for spacelike-separated events.
The checker must preserve invariant relations required by the model, not impose an unjustified global clock.

Tensor components, coordinate-dependent quantities, and physical observables must retain their distinct transformation rules.
A coordinate singularity must not automatically become a physical singularity.
A checked solution of declared field equations is a mathematical or numerical result under its assumptions.
Agreement with specified observations supports that prediction in its stated regime.
Neither result alone establishes universal empirical validity of general relativity or another theory.

**SCL-106.** A discovery claim must bind its null and alternative hypotheses, test statistic, search scope, and selection procedure.
It must bind the likelihood or admitted test method, nuisance parameters, dependence, and calibration or background information.
The report must distinguish local from global significance and observed from expected sensitivity.
Tail calculations must retain applicable finite-sample, approximation, simulation, and numerical errors.

A nominal significance threshold must not replace measurement validity, independent review, or the adopted discovery criteria.
A frequentist significance value is not the posterior probability that the proposed theory is true.
Evidence for an excess or new entity must remain distinct from identification of its nature or properties.
The identifying claim requires its own discriminating observations and comparison with relevant alternatives.

Replaying a released likelihood checks the supplied statistical-analysis layer within its documented inputs and scope.
It does not create independent observations or establish the entire upstream detector and acquisition chain.
Absent upstream evidence must remain explicit.

### 28.3 Exact proof targets and empirical transport

**SCL-107.** A challenge evaluator must bind the requested target independently of the candidate that attempts to satisfy it.
It must bind the target's definitions, quantifiers, assumptions, answer obligations, and allowed logical foundation.
Candidate-controlled definitions must not silently replace the target or weaken its meaning.
The checker must inspect transitive proof dependencies and any extra trust introduced by compiled proof evaluation.

If a problem permits a supplied definition or answer slot, the admission contract must state what that answer must accomplish.
Defining the answer as the original unanswered proposition does not decide that proposition.
A reflexive equivalence must not receive credit for an unsatisfied decision or construction task.
Approved statement-comparison and proof-checking tools can provide these checks; their actual scope and trust dependencies must remain visible.

A manuscript needs a claim-by-claim map to its formal declarations and other evidence.
Each map must preserve hypotheses, quantifiers, domains, constants, asymptotic rates, and interpretation assumptions.
A proof of a weaker bound must not establish a stronger bound in the paper.
Formalized, informally reviewed, empirically assessed, and unresolved claims must retain separate statuses.

**SCL-108.** Predictive qualification must state the relation between validation conditions and intended-use conditions.
The relation must identify relevant extrapolation, omitted mechanisms, structural discrepancy, and the uncertainty that remains unassessed.
Input or parameter uncertainty must not substitute for model discrepancy or predictive error.
The evidence must justify each claimed transport relation under its declared assumptions.

When the requested predictive guarantee cannot be supported, the affected qualification must remain unresolved or limited to supported scope.
A broad numerical parameter sweep alone does not validate unobserved physical regimes.
This rule applies to coupled Earth systems and other scientific applications.
Generic assurance controls must use openly reviewable, non-weapon benchmarks.

### 28.4 Capability reporting and RSI

**SCL-109.** Capability reports must distinguish representation, execution, formal checking, empirical support, and qualification for a stated use.
These are separate evidence dimensions, not an automatic linear sequence.
A pure theorem can have formal support without empirical validation.
An empirical assessment can have a valid attributed warrant while a separate formal obligation remains unresolved.

Each advertised capability must name its actual profiles, methods, regimes, evidence roots, and unresolved requirements.
Coverage counts or an extensible type system do not establish support for every area of science.
All required Earth tasks, cross-science demonstrations, and solution routes retain their existing acceptance obligations.
New disciplines or methods require their own applicable evidence before support is advertised.

A software qualification report must not imply an external institutional, regulatory, or statutory certification decision.
The report can identify supplied decisions and their authority, but must not invent them.
The ASCI-style architecture is an evidence framework; it does not itself grant external certification authority.

**SCL-110.** An RSI claim must separate candidate validity, scientific reward eligibility, measured improvement, and checkpoint promotion.
A valid certificate does not by itself establish improvement over the baseline.
A comparison must bind matched tasks, data access, resources, metrics, stopping rules, and uncertainty as the adopted protocol requires.
Independent confirmation and regression checks must support the exact proposed update before promotion.

The existing RSI training, promotion, transfer, and rollback requirements remain authoritative.
SciCert evaluates their evidence and eligibility; external systems perform candidate generation, training, deployment, and rollback.
Pure proof-search RSI can use Lean with an appropriately secured evaluator.
Scientific RSI additionally needs the applicable measurement, numerical, statistical, empirical, and evidence-lifecycle controls.
These controls support reliable evaluation; they do not guarantee progress, discovery, or unbounded recursive improvement.

## 29. Open and frontier research

These requirements apply to scientific methods and claims, not to a list of fashionable disciplines.
They supplement the submission routes and preserve the full Earth and cross-science requirements.
The [frontier review](reviews/2026-11-13-frontier-research-review.md) records counterexamples and primary research sources.
An open research question can remain unresolved after correct execution and useful evidence collection.

### 29.1 Exploration, revision, and adaptive execution

**SCL-111.** Research workflows must distinguish permission to execute a proposed model from evidence that its scientific assumptions hold.
A new hypothesis built from admitted computational primitives can execute under an authorized exploratory protocol.
Unresolved empirical adequacy alone must not prevent that investigation.
Unsupported primitive semantics and unauthorized effects remain blocked.
Interface admission must not establish a new phenomenon, mechanism, or physical law.

A research protocol must identify exploratory, confirmatory, or retrospective stages and their evidence access.
Generated hypotheses, equations, programs, and interpretations are versioned proposals until their applicable checks succeed.
Changing a target, ontology, method, or hypothesis set must create an explicit revision with its scientific relationship to prior work.
The revision must retain abandoned candidates, selection history, contradictions, and reused observations where they affect the claim.
A revision must not reset campaign exposure or convert exploratory evidence into independent confirmation.
New definitions must not silently weaken the original challenge or create new proof authority.
Research information gain and predictive improvement retain their separate RSI meanings.

**SCL-112.** An adaptive method must declare a bounded policy for creating and scheduling requests from the evidence available at each decision.
Before execution, its template must define permitted node families, effects, interfaces, resource bounds, and termination behavior.
The realized graph must record each new request and its dependencies before the operation starts.
Unbounded graph generation must not bypass source fuel, experiment counts, or host limits.

Each decision must bind policy version, available evidence prefix, pending work, failures, resource state, and selected action.
Completion order can influence acquisition only through the declared policy.
Arrival times and informative execution delays belong to the procedure when they affect selection.
The system must not relabel adaptively selected observations as a fixed independent sample.
A changed policy or generated program requires its own source, admission, and exposure record.
Independent replay must reconstruct the actual decisions without access to later observations.
Replay checks the recorded trace; it must not repeat physical interventions.

### 29.2 Interaction with physical systems

**SCL-113.** Physical preparation, intervention, and acquisition must use the explicit `interact` effect with an admitted interaction contract.
The contract must bind apparatus, specimen, preparation, applicable preconditions, requested operation, and possible outcomes.
It must retain consumed material, resulting state, reset operations, measurement records, and unknown external effects.
Reading stored data and acquiring a new measurement are distinct operations.

A resource handle identifies controlled access to a physical resource; it is not a copy of that resource.
Copying a descriptor must not create another specimen, fresh preparation, or independent experimental unit.
The resource contract must define exclusive access, permissible sharing, splitting, consumption, and state transitions.
Parallel tasks must obey those dependencies even when their digital inputs are immutable.
A cached measurement cannot replace a new acquisition unless the requested claim explicitly concerns the stored observation.
The existing durable-attempt and unknown-outcome rules apply to apparatus calls.
Declared effects neither grant host authority nor establish scientific correctness.

### 29.3 Inference and derivative targets

**SCL-114.** An inference result must identify its exact conditioning target, model class, approximation relation, and diagnostic scope.
An implicit simulator can define a generative law without an evaluable likelihood.
A simulation-based method must bind its generative law, conditioning data, and any summary transformation.
A Bayesian method must also bind its prior and applicable reference measure.
Other methods must retain their actual targets and assumptions without an invented simulator or prior.
Approximate Bayesian computation must retain its discrepancy and tolerance.
Learned likelihoods, ratios, or posterior approximations must retain their training proposal, support corrections, and approximation obligations.
Finite-run, sampling, numerical, and model errors remain separate.

A summary-conditioned posterior must not become a full-data posterior without the required information-preservation relation.
Simulation-based calibration must state its tested quantities, reference population, resolution, and limits.
Passing marginal ranks, convergence diagnostics, or posterior predictive checks does not prove the posterior correct for every observed dataset.
Calibration under a simulator does not establish that the simulator describes the observed system.
A prior-returning procedure can pass insufficient diagnostics while ignoring informative observations.

An identified set must state its compatible model class and whether its bound is inner, outer, or exact.
A sharpness claim requires evidence of tightness under the declared model class and topology.
Attained bounds require feasible witnesses; unattained bounds require the applicable approximation or limit argument.
Endpoint inclusion must remain explicit; a sharp infimum is not necessarily a feasible value.
Model-prior probabilities cannot remove an observationally compatible explanation from an identified set.
Finite-sample uncertainty in estimated identification bounds must remain explicit.

**SCL-115.** A derivative claim must identify its primal target, differentiation variables, derivative notion, domain, and approximation relation.
The interface must distinguish derivatives of a mathematical model, a discretized solver, and a surrogate objective.
Forward-value accuracy alone must not establish derivative accuracy.
Automatic differentiation through code does not by itself prove a derivative of the intended scientific model.

Implicit solves, event times, reset maps, constraints, and branch changes must retain their derivative conditions and error contributions.
A derivative at a discontinuity must use an admitted generalized meaning or remain undefined.
A local event-path result must retain its event-order and crossing assumptions.
A stochastic gradient must state its target expectation, estimator law, bias, variance, and applicable interchange conditions.
A deliberately approximate or straight-through gradient must retain that meaning in downstream optimization and scientific claims.

### 29.4 Model relations, limits, and long horizons

**SCL-116.** A relation between scientific models must identify both models, its observable map, regime, assumptions, and evidence authority.
Reduction, equivalence, approximation, and empirical adequacy are different relations.
Each relation must preserve applicable units, symmetries, constraints, and scientific indices.
Coordinate or gauge representatives must not become physical observables without the declared interpretation.

Effective theories and limiting models must retain regulators, cutoffs, truncation order, matching assumptions, and limiting operations where applicable.
Interchanging limits or transferring a conclusion between models requires an explicit justified relation.
Numerical convergence for a truncated model does not establish the continuum, thermodynamic, or other limiting claim.
Theory errors must state whether they are proved bounds, estimates, assumptions, or unassessed contributions.
Correlated truncation and closure errors must remain correlated across predictions.
An unknown remainder must not become zero or an invented probability law.
Exploration can retain an unproved relation while affected certification remains conditional or unresolved.

**SCL-117.** A long-horizon claim must identify whether it concerns a trajectory, shadowing relation, distribution, average, response, or transition event.
Its initial conditions or ensemble, observable, metric, averaging window, and transient treatment must remain explicit.
Stationarity, mixing, ergodicity, and exchange of long-time limits require the evidence applicable to the requested claim.
Nonstationary systems must not acquire equilibrium assumptions by default.

A nearby shadowing trajectory does not establish accuracy for the original initial condition.
Agreement of means does not establish extreme events, transition rates, or response derivatives.
A short stable calculation does not establish equilibrium or reliable geological-time behavior.
Numerical, model, and finite-observation uncertainties must propagate to the stated long-horizon target.
Alternative admissible histories must remain visible when observations cannot distinguish them.

### 29.5 Quantum states and measurement

**SCL-118.** A quantum profile must define valid states, observables, transformations, and measurement instruments with their mathematical and physical scopes.
A mathematical state description is distinct from a prepared physical system.
The profile must check positivity, normalization, operator domains, and transformation conditions where applicable.
Complex tensor shape and units alone do not establish a valid physical state or channel.
Equivalent state descriptions can share observable predictions only through their admitted equivalence relation.

A measurement instrument must retain outcome probabilities, conditional state updates, preparation, and the order of noncommuting operations.
Reusing one prepared system must not become independent fresh preparations.
Postselection must retain rejected shots, conditioning events, acceptance probability, and the resulting target change.
An unconditional estimate requires its own valid reconstruction and uncertainty argument.
Ideal-model, encoding, device-noise, sampling, correction, and mitigation errors must remain distinct.
A mathematical qubit example does not establish performance or scientific validity of a physical device.

### 29.6 Interface delivery and parallel acceptance

These contracts refine the existing model, method, observation, claim, and assurance interfaces.
`ResearchProtocol` binds stage meaning through the method protocol and study assurance objects.
`AdaptiveMethod` refines the admitted study-method interface and exposes its bounded policy-state transition.
`InteractionBinding` supplies the external operation contract; `ResourceHandle<State>` preserves resource identity and access semantics.
`DerivativeTarget`, `ModelRelation`, and `LongRunTarget` provide typed claim targets and relations.
Quantum profiles must publish their state and instrument constructors with exact mathematical meanings.
All required signatures, indices, effects, failures, and evidence relations must be delivered under SCL-054 and SCL-055.
An interface name or opaque record alone does not establish support.
Interface field inventories describe the complete method family; they do not force every field onto every method.
Each typed variant must resolve field applicability under SCL-089 as required, not applicable, or unresolved.
Reasons must follow the actual method and claim, not a candidate's choice to omit difficult evidence.
Irrelevant fields must not contain invented priors, simulators, physical clocks, event resets, or equilibrium assumptions.
Unresolved relevant fields block the affected qualification; justified non-applicability is not missing evidence.

Each frontier control needs positive, adverse, and independent reference evidence through the installed system.
Reference counterexamples establish why a distinction is needed; they do not implement the distinction or close a language gate.
All eight controls use disjoint implementation and reference paths under existing owners.
Preparation starts without whole-package barriers; acceptance consumes only the named interface and evidence handoffs.
The original 52 task identities, Earth portfolio, real demonstrations, and RSI requirements remain mandatory.
