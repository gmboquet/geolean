language "1.0";
module scicert.logic version "1.0";

# These values record exact statements. Evidence is checked separately.
enum Relation { Equal; Less; }
record Comparison { relation: Relation; left: Rational; right: Rational; }
record Conjunction { left: Comparison; right: Comparison; }

fn equal(left: Rational, right: Rational) -> Comparison {
    return Comparison(Relation.Equal, left, right);
}

fn less(left: Rational, right: Rational) -> Comparison {
    return Comparison(Relation.Less, left, right);
}

fn and(left: Comparison, right: Comparison) -> Conjunction {
    return Conjunction(left, right);
}
