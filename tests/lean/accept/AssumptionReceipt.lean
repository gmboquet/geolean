import GeoLean.Wire.Scientific.Methods.AssumptionReceipt
import GeoLean.Wire.Fields

namespace GeoLean.AssumptionReceiptFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Scientific.Methods
open GeoLean.Scientific.Roots

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def bytes (text : String) := text.toUTF8.data.toList
private def packet := bytes (include_str "../../fixtures/assumption_receipt/bundle.json")
private def controls := bytes (include_str "../../fixtures/assumption_receipt/cases.json")
private def packetLimits : Limits := {bytes := 131072, depth := 32, nodes := 16000}
private def receiptLimits : Limits := {bytes := 4096, depth := 16, nodes := 128}

private structure Case where
  selector : Graph.RootSelector
  receipt : Value

private def readCase (value : Value) : Option Case := do
  let fields ← object? ["accepted", "index", "name", "receipt"] value
  let index ← natural? 1023 (← field? fields "index")
  let receipt ← field? fields "receipt"
  let summary ← object? ["assumptions", "conclusion", "root"] receipt
  let root ← Graph.decodeRef (Canonical.normalizeFast (← field? summary "root"))
  some ⟨⟨index, root⟩, receipt⟩

private def readPath : Value → Option (String × (Nat × List String))
  | .array [.string entry, .integer (.ofNat index), path] => do
    let refs ← array? (fun | .string s => some s | _ => none) path
    some (entry, index, refs)
  | _ => none

private def readApproval (value : Value) : Option EnvironmentApproval := do
  let approved ← decodeEnvironment (Canonical.normalizeFast value)
  if valid : EnvironmentValid approved then
    if supported : SupportedEnvironment approved then some ⟨approved, valid, supported⟩ else none
  else none

private def input : Option (EnvironmentApproval × Graph.InventoryWitness × List Case) :=
  decodeBytes (fun value => do
    let fields ← object? ["approval", "cases", "inventory"] value
    let approval ← readApproval (← field? fields "approval")
    let paths ← array? readPath (← field? fields "inventory")
    let cases ← array? readCase (← field? fields "cases")
    some (approval, ⟨paths⟩, cases)) controls {bytes := 16384}

private def run (approval : EnvironmentApproval) (inventory : Graph.InventoryWitness)
    (test : Case) (receipt : Value) : Bool :=
  (certifyAssumptionReceipt packet (Canonical.candidate receipt) packetLimits receiptLimits
    test.selector inventory 32 32 approval).isSome

private def replace (name : String) (field : Value) : Value → Value
  | .object fields => .object (fields.map fun (key, value) => (key, if name = key then field else value))
  | value => value

private def archived : Option (List Bool) := do
  let (approval, inventory, cases) ← input
  some (cases.map fun test => run approval inventory test test.receipt)

-- Archived case order is conditional, false assumption, circular cut,
-- alternate assumption, independent proof, wrong replacement, broadened policy.
#guard archived == some [true, true, true, true, true, false, false]

private def tampered : Option (List Bool) := do
  let (approval, inventory, cases) ← input
  let falseCase ← cases[1]?
  let circular ← cases[2]?
  let alternate ← cases[3]?
  let discharged ← cases[4]?
  let circularFields ← object? ["assumptions", "conclusion", "root"] circular.receipt
  let .array assumptions ← field? circularFields "assumptions" | none
  let falseFields ← object? ["assumptions", "conclusion", "root"] falseCase.receipt
  let otherConclusion ← field? falseFields "conclusion"
  let summary := replace "assumptions"
  some [run approval inventory circular (summary (.array []) circular.receipt),
    run approval inventory alternate (summary (.array assumptions) alternate.receipt),
    run approval inventory discharged (summary (.array assumptions) discharged.receipt),
    run approval inventory circular (summary (.array (assumptions ++ assumptions)) circular.receipt),
    run approval inventory circular (replace "root" (Graph.refValue discharged.selector.expected) circular.receipt),
    run approval inventory circular (replace "conclusion" otherConclusion circular.receipt)]

#guard tampered == some [false, false, false, false, false, false]

end GeoLean.AssumptionReceiptFixture
