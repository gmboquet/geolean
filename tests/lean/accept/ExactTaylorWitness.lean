import GeoLean.Wire.Scientific.Roots.TaylorWitness

namespace GeoLean.ExactTaylorFixture

open Wire Scientific.Roots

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

example : (inspect r#"{"argument":"0/1","degree":0,"lower":"1/1"}"#).isSome = true := by decide +kernel
example : (inspect r#"{"argument":"1/2","degree":0,"lower":"1/1"}"#).isSome = true := by decide +kernel
example : (inspect r#"{"argument":"1/2","degree":3,"lower":"79/48"}"#).isSome = true := by decide +kernel
example : (inspect r#"{"argument":"1/2","degree":3,"lower":"5/3"}"#).isNone = true := by decide +kernel
example : (inspect r#"{"argument":"1/2","degree":2,"lower":"79/48"}"#).isNone = true := by decide +kernel
example : (inspect r#"{"argument":"-1/2","degree":0,"lower":"1/1"}"#).isNone = true := by decide +kernel
example : (inspect r#"{"argument":"1/1","degree":9223372036854775807,"lower":"1/1"}"#).isNone = true := by decide +kernel

#print axioms retained_accepted
#print axioms retained_radius_bound

end GeoLean.ExactTaylorFixture
