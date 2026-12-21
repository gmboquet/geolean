# Reusable mathematics and application boundaries

The shared library provides mathematical statements with explicit
hypotheses. An application supplies observation identities, model code,
parameter choices and independent evidence. Keep application-specific
runners, data, model schemas and recorded executions in the application
repository.

## Where to start

* [Finite age bands](../lean/GeoLean/Geochronology/IntervalReadout.lean)
  gives mass and normalized mean bounds. [Monotone paths](../lean/GeoLean/Geochronology/MonotonePath.lean)
  and [transition weights](../lean/GeoLean/Geochronology/TransitionPath.lean)
  describe order constraints on finite grids.
* [Gaussian scores](../lean/GeoLean/Statistics/GaussianScore.lean),
  [paired losses](../lean/GeoLean/Statistics/PairedLossBounds.lean) and
  [isotonic regression](../lean/GeoLean/Statistics/BoundedIsotonicRegression.lean)
  separate a conditional mathematical bound from a claim of empirical accuracy.
* [Softmax bounds](../lean/GeoLean/Numerics/SoftmaxBounds.lean) and
  [dyadic exponentials](../lean/GeoLean/Numerics/DyadicExponential.lean)
  state numerical conditions separately from any inference implementation.
* [Exact decimal text](../lean/GeoLean/Wire/DecimalText.lean) supports
  calculations across domains. A chronology receiver takes an explicit
  donor contract. Signed replays need the independently installed profile
  matching the registered digest and refuse a missing or altered profile.

## Historical records

Application-specific records were separated from the shared library.
Some older handoff paths and revision identifiers no longer resolve here.
Historical planning indexes in this checkout cover only the retained scope.
Mixed evidence archives were withdrawn as units to preserve their original
bytes at the application boundary. An absent artifact, a reduced inventory
or an earlier proof log cannot certify the current tree. Re-establish the
input, dependency and proof identities before relying on a replay.
