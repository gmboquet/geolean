import OneStrataArchivePositive

namespace OneStrataArchiveNegative

open OneStrataArchivePositive (reference request requestPin originalSection metadata limits hashKnown)

def changedReference := reference.set 121 49

def changedPin := "sha256:425edc24e132c8b914ecce1197ba4c6d6b05c84427b4f7634eb6e6387ff873d6"

def hashWithChanged (raw : List UInt8) : String :=
  if raw == changedReference then changedPin else hashKnown raw

def checkChanged := do
  let checked ← GeoLean.Proof.OneStrataUseSource.bind hashWithChanged requestPin request originalSection metadata limits
  let reference := GeoLean.Proof.OneStrataReference.bind checked changedReference
  return reference.isNone

#guard reference[121]? == some 48 && changedReference[121]? == some 49
#guard (GeoLean.Proof.OneStrataReference.decode changedReference).isSome
#guard checkChanged == some true

#print axioms GeoLean.Proof.OneStrataReference.CheckedReference.disclosure_originals

end OneStrataArchiveNegative
