import GeoLean.Dynamics.FEMForcingTransfer
import GeoLean.FEM.MixedSquareReplay

/-! Bind the mixed-square FEM certificate to the source of the staged affine
ODE and the full published trajectory. The two digest strings are supplied
by the verifier after measuring the corresponding original byte documents. -/
namespace GeoLean.Dynamics.RegisteredFEMReplay

open GeoLean.Wire
open GeoLean.FEM MixedSquareReplay
open GeoLean.Dynamics.ForcedMultirateHistory GeoLean.Dynamics.FEMForcingTransfer

structure Bindings (bits resultBits : Nat) (registrationDigest affineDigest : String)
    (numerical registration affine history : Value) (packet : AnisotropicSource.Packet)
    (fem : Claim) (reg : Registration) (input : OriginalHistory) (result : Result)
    (expected : Enclosure) : Prop where
  registered : decodeRegistration bits registration = some reg
  registeredAffineDigest : reg.affineSourceSha256 = affineDigest
  sourceMatches : checkOriginalAffineSource affine history = some ()
  digestLinks : checkInputLinks registrationDigest numerical history = some ()
  decodedHistory : decodeOriginalHistory bits resultBits history = some input
  replayed : input.replay = some result
  published : result.enclosure = expected
  endpoints : TransferConditions reg packet input.history fem.lower fem.upper

/-- The actual FEM quantity supplies the derivative on every registered
stage. Initial-state and real ODE conditions remain in `CoupledEnclosure`. -/
def FromOriginal (bits resultBits : Nat) (registrationDigest affineDigest : String)
    (numericalBytes requestBytes registrationBytes affineBytes historyBytes : List UInt8)
    (fem : Claim) (reg : Registration) (expected : Enclosure) : Prop :=
  ∃ numerical request registration affine history packet input result,
    Grammar.ByteDocument numericalBytes numerical ∧ Grammar.ByteDocument requestBytes request ∧
    Grammar.ByteDocument registrationBytes registration ∧ Grammar.ByteDocument affineBytes affine ∧
    Grammar.ByteDocument historyBytes history ∧ Checks bits numerical request packet fem ∧
    Bindings bits resultBits registrationDigest affineDigest numerical registration affine history
      packet fem reg input result expected ∧ CoupledEnclosure reg packet input.history result

theorem original_coupled {bits resultBits : Nat} {registrationDigest affineDigest : String}
    {numericalBytes requestBytes registrationBytes affineBytes historyBytes : List UInt8}
    {numerical request registration affine history : Value} {packet : AnisotropicSource.Packet}
    {fem : Claim} {reg : Registration} {input : OriginalHistory} {result : Result} {expected : Enclosure}
    (numericalSource : Grammar.ByteDocument numericalBytes numerical)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (registrationSource : Grammar.ByteDocument registrationBytes registration)
    (affineSource : Grammar.ByteDocument affineBytes affine)
    (historySource : Grammar.ByteDocument historyBytes history)
    (femChecked : Checks bits numerical request packet fem)
    (bindings : Bindings bits resultBits registrationDigest affineDigest numerical registration affine
      history packet fem reg input result expected) :
    FromOriginal bits resultBits registrationDigest affineDigest numericalBytes requestBytes
      registrationBytes affineBytes historyBytes fem reg expected :=
  ⟨numerical, request, registration, affine, history, packet, input, result, numericalSource,
    requestSource, registrationSource, affineSource, historySource, femChecked, bindings,
    couple femChecked.enclosures.continuumOutput
      (History.checked_report_encloses (OriginalHistory.replay_checked bindings.replayed))
      bindings.endpoints⟩

#print axioms original_coupled

end GeoLean.Dynamics.RegisteredFEMReplay
