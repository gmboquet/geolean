import GeoLeanExamples.Statistical
open GeoLean GeoLeanExamples.Statistical

example : Derivation fourFlips modelAssumptions assertedClaim 0 :=
  fourFlips_certificate
