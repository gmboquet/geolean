import GeoLean.Statistics.BernoulliReport

open GeoLean.Statistics.BernoulliReport
open GeoLean.RecordedRun

private def parameters : Parameters :=
  ⟨2, 0, 1/2, 1/4, 1/2⟩

private def fallback (scope : Parameters) (bit : Bool) : Entry :=
  ⟨cond bit 1 0, bit, 0, 0, true, scope.lower, scope.upper⟩

private def verified : Entry :=
  ⟨1, true, 3/8, 1/4, false, 1/8, 1/2⟩

private def report (first second : Entry) (lower upper : ℚ) : Report :=
  ⟨true, [⟨0, first⟩, ⟨1, second⟩], lower, upper⟩

private def mixed : Report :=
  report (fallback parameters false) verified (-7/16) 1

private theorem mixedChecked : check (1/2) parameters mixed = true := by
  decide +kernel

example : Conditions (1/2) parameters mixed := check_iff.mp mixedChecked

example : check (1/2) parameters
    (report (fallback parameters false) (fallback parameters true) (-1/2) 1) = true := by
  decide +kernel

/-- Recompute the aggregate from the altered draws. Matching arithmetic
cannot make an artificially narrowed fallback valid. -/
example : check (1/2) parameters
    (report {fallback parameters false with upper := 0} (fallback parameters true) (-1/2) (3/4)) = false := by
  decide +kernel

private def excludesZero : Parameters := {parameters with lower := 1/8}
private def excludesOne : Parameters := {parameters with upper := 1/4}

example : check (1/2) excludesZero
    (report (fallback excludesZero false) (fallback excludesZero true) (-3/8) 1) = false := by
  decide +kernel

example : check (1/2) excludesOne
    (report (fallback excludesOne false) (fallback excludesOne true) (-1/2) (3/4)) = false := by
  decide +kernel

example : check (1/2) parameters {mixed with sealed := false} = false := by decide +kernel
example : check (1/2) parameters {mixed with draws := mixed.draws.reverse} = false := by decide +kernel
example : check (1/2) parameters {mixed with upper := 15/16} = false := by decide +kernel
