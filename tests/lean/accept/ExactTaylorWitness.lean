import GeoLean.Wire.Scientific.Roots.TaylorWitness

namespace GeoLean.ExactTaylorFixture

open Wire Scientific.Roots
open GeoLean.Scientific.Predicates

private def inspect (source : String) :=
  checkTaylorWitness (source.toList.map fun c => UInt8.ofNat c.toNat)
    {bytes := 1024, nodes := 32, depth := 4, stringChars := 128}

private def retained :=
  inspect r#"{"argument":"165649/31250","degree":20,"lower":"200/1"}"#

theorem retained_accepted : retained.isSome = true := by decide +kernel

private def certificate := retained.get retained_accepted

theorem retained_radius_bound : (200 : ℝ) ≤ Real.exp ((165649 : ℝ) / 31250) := by
  have argument : certificate.argument.value = (165649/31250 : ℚ) := by decide +kernel
  have lower : certificate.lower.value = (200 : ℚ) := by decide +kernel
  simpa only [argument, lower, Rat.cast_div, Rat.cast_ofNat] using certificate.sound

theorem retained_tail_parameters :
    MeanTailCompatible 10000 0 (1/2) (407/50000) (1/100)
      certificate.argument.value certificate.lower.value := by decide +kernel

theorem retained_procedure_radius_sound :
    (2 : ℝ) / ((1/100 : ℚ) : ℝ) ≤
      Real.exp (bernoulliExponent 10000 0 (1/2) (407/50000) : ℝ) :=
  retained_tail_parameters.sound certificate.bound

theorem zero_degree_at_zero :
    (inspect r#"{"argument":"0/1","degree":0,"lower":"1/1"}"#).isSome = true := by decide +kernel

theorem zero_degree_at_positive_argument :
    (inspect r#"{"argument":"1/2","degree":0,"lower":"1/1"}"#).isSome = true := by decide +kernel

theorem exact_partial_sum :
    (inspect r#"{"argument":"1/2","degree":3,"lower":"79/48"}"#).isSome = true := by decide +kernel

theorem exact_partial_sum_value : rationalExpLower (1/2) 3 = 79/48 := by decide +kernel

theorem inflated_lower_refused :
    (inspect r#"{"argument":"1/2","degree":3,"lower":"5/3"}"#).isNone = true := by decide +kernel

theorem insufficient_degree_refused :
    (inspect r#"{"argument":"1/2","degree":2,"lower":"79/48"}"#).isNone = true := by decide +kernel

theorem degree_two_exact_partial_sum : rationalExpLower (1/2) 2 = 13/8 := by decide +kernel

theorem negative_argument_refused :
    (inspect r#"{"argument":"-1/2","degree":0,"lower":"1/1"}"#).isNone = true := by decide +kernel

theorem degree_outside_profile_refused :
    (inspect r#"{"argument":"1/1","degree":9223372036854775807,"lower":"1/1"}"#).isNone = true :=
  by decide +kernel

#print axioms retained_accepted
#print axioms retained_radius_bound
#print axioms retained_tail_parameters
#print axioms retained_procedure_radius_sound
#print axioms zero_degree_at_zero
#print axioms zero_degree_at_positive_argument
#print axioms exact_partial_sum
#print axioms exact_partial_sum_value
#print axioms inflated_lower_refused
#print axioms insufficient_degree_refused
#print axioms degree_two_exact_partial_sum
#print axioms negative_argument_refused
#print axioms degree_outside_profile_refused

end GeoLean.ExactTaylorFixture
