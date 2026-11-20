import GeoLeanExamples.Statistical
open GeoLean GeoLeanExamples.Statistical

-- The generic conjunction rule returns budget 2, not a tighter budget.
example : Derivation fourFlips modelAssumptions
    (fun w x => assertedClaim w x && assertedClaim w x) 1 :=
  .conjunction fourFlips_certificate fourFlips_certificate
