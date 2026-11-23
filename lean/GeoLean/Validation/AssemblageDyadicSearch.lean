import GeoLean.Validation.AssemblageDyadicBracket

/-! The accepted and rejected indices bracket the exact dyadic risk
cutoff. Each midpoint calculation retains both decisions. -/
namespace GeoLean.Validation.AssemblageObservation

theorem dyadicTailAtMost_downward {trials cutoff bits : ℕ} {risk : ℚ} {low high : ℕ}
    (ordered : low ≤ high) (within : high ≤ 2 ^ bits)
    (accepted : dyadicTailAtMost trials cutoff bits risk high = true) :
    dyadicTailAtMost trials cutoff bits risk low = true := by
  apply (dyadicTailAtMost_exact trials cutoff bits risk (ordered.trans within)).mpr
  exact (upperTail_monotone_success trials cutoff (2 ^ bits) (by positivity) ordered within).trans
    ((dyadicTailAtMost_exact trials cutoff bits risk within).mp accepted)

private def DyadicBracket.halve {trials cutoff bits : ℕ} {risk : ℚ}
    (bracket : DyadicBracket trials cutoff bits risk) (wide : 1 < bracket.high - bracket.low) :
    {next : DyadicBracket trials cutoff bits risk // next.high - next.low < bracket.high - bracket.low} := by
  let midpoint := (bracket.low + bracket.high) / 2
  have aboveLow : bracket.low < midpoint := by dsimp [midpoint]; omega
  have belowHigh : midpoint < bracket.high := by dsimp [midpoint]; omega
  by_cases accepted : dyadicTailAtMost trials cutoff bits risk midpoint = true
  · refine ⟨⟨midpoint, bracket.high, belowHigh, bracket.bounded, accepted, bracket.rejects_high⟩, ?_⟩
    change bracket.high - midpoint < bracket.high - bracket.low
    omega
  · refine ⟨⟨bracket.low, midpoint, aboveLow, belowHigh.le.trans bracket.bounded, bracket.accepts_low,
      Bool.eq_false_iff.mpr accepted⟩, ?_⟩
    change midpoint - bracket.low < bracket.high - bracket.low
    omega

structure AdjacentDyadicBracket (trials cutoff bits : ℕ) (risk : ℚ)
    extends DyadicBracket trials cutoff bits risk where
  adjacent : high = low + 1

private def finishWithin {trials cutoff bits : ℕ} {risk : ℚ} :
    (fuel : ℕ) → (bracket : DyadicBracket trials cutoff bits risk) →
      bracket.high - bracket.low ≤ fuel → AdjacentDyadicBracket trials cutoff bits risk
  | 0, bracket, bounded => False.elim (by have ordered := bracket.ordered; omega)
  | fuel + 1, bracket, bounded =>
    if wide : 1 < bracket.high - bracket.low then
      let next := bracket.halve wide
      finishWithin fuel next.val (by have decrease := next.property; omega)
    else
      ⟨bracket, by have ordered := bracket.ordered; omega⟩

def DyadicBracket.finish {trials cutoff bits : ℕ} {risk : ℚ}
    (bracket : DyadicBracket trials cutoff bits risk) : AdjacentDyadicBracket trials cutoff bits risk :=
  finishWithin (bracket.high - bracket.low) bracket le_rfl

theorem AdjacentDyadicBracket.greatest {trials cutoff bits : ℕ} {risk : ℚ}
    (bracket : AdjacentDyadicBracket trials cutoff bits risk) {point : ℕ} (within : point ≤ 2 ^ bits) :
    dyadicTailAtMost trials cutoff bits risk point = true ↔ point ≤ bracket.low := by
  constructor
  · intro accepted
    by_contra! tooHigh
    have above : bracket.high ≤ point := by rw [bracket.adjacent]; omega
    have highAccepted := dyadicTailAtMost_downward above within accepted
    rw [bracket.rejects_high] at highAccepted
    contradiction
  · intro below
    exact dyadicTailAtMost_downward below (bracket.ordered.le.trans bracket.bounded) bracket.accepts_low

#print axioms dyadicTailAtMost_downward
#print axioms DyadicBracket.finish
#print axioms AdjacentDyadicBracket.greatest

end GeoLean.Validation.AssemblageObservation
