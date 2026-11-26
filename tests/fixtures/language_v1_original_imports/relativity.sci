language "1.0";
module dogfood.relativity version "1.0";

import scicert.logic version "1.0" as logic;

# c = 1. Coordinates use an explicit local record, not a global clock.
record Separation { time: Rational; space: Rational; }
fn boost(event: Separation) -> Separation {
    return {time: (5 / 4) * (event.time - (3 / 5) * event.space),
            space: (5 / 4) * (event.space - (3 / 5) * event.time)};
}
fn interval_value(event: Separation) -> Rational {
    return event.space ^ 2 - event.time ^ 2;
}
let original: Separation = {time: 1, space: 2};
let transformed = boost(original);
let invariant_preserved = interval_value(original) == interval_value(transformed);
let spacelike_order_changes = original.time > 0 and transformed.time < 0;
input checked_evidence: Certificate;
input assumptions: AssumptionSet;
input assurance_plan: AssurancePlan;
input protocol: ValidationProtocol;

claim invariance {
    kind = "mathematical";
    subject = transformed;
    statement = logic.and(
        logic.equal(interval_value(original), interval_value(transformed)),
        logic.less(transformed.time, 0)
    );
    assumptions = assumptions;
    evidence = checked_evidence;
}
study relativity_check {
    assurance = assurance_plan;
    execute = [];
    claims = [invariance];
    use = protocol.intended_use;
    report = "relativity-invariant";
}
