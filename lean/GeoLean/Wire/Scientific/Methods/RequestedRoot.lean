import GeoLean.Wire.Scientific.Methods.MethodConstruction

namespace GeoLean.Scientific.Methods

open GeoLean.Wire GeoLean.Scientific.Claims GeoLean.Scientific.Roots

structure CheckedStatementRequest (bytes : List UInt8) (limits : Limits) (expected : StatementData) where
  value : GeoLean.Wire.Value
  parsed : parseBytes bytes limits = .ok value
  exactStatement : Canonical.normalizeFast value = statementValue expected

/-- Bind the caller's original request to the entire resolved statement,
including its context and proposition. -/
def checkStatementRequest (bytes : List UInt8) (limits : Limits) (expected : StatementData) :
    Option (CheckedStatementRequest bytes limits expected) :=
  match parsed : parseBytes bytes limits with
  | .error _ => none
  | .ok value =>
    if exactStatement : Canonical.normalizeFast value = statementValue expected then
      some ⟨value, parsed, exactStatement⟩
    else none

theorem CheckedStatementRequest.original {bytes limits expected}
    (checked : CheckedStatementRequest bytes limits expected) :
    Grammar.ByteDocument bytes checked.value ∧ Grammar.Admissible limits bytes checked.value ∧
      Canonical.normalize checked.value = statementValue expected := by
  obtain ⟨document, admissible⟩ := Grammar.decoder_sound _ _ _ checked.parsed
  exact ⟨document, admissible, (Canonical.normalizeFast_eq _).symm.trans checked.exactStatement⟩

/-- Any change to the decoded statement's canonical content refuses the
original requested proposition, including changes to its context. -/
theorem checkStatementRequest_refuses_difference {bytes limits expected value}
    (decoded : parseBytes bytes limits = .ok value)
    (changed : Canonical.normalizeFast value ≠ statementValue expected) :
    checkStatementRequest bytes limits expected = none := by
  cases checkStatementRequest bytes limits expected with
  | none => rfl
  | some checked =>
    have original := Except.ok.inj (checked.parsed.symm.trans decoded)
    have exact := checked.exactStatement
    rw [original] at exact
    exact (changed exact).elim

structure RequestedMethodRoot (packet request : List UInt8) (limits requestLimits : Limits)
    (selector : Graph.RootSelector) (inventory : Graph.InventoryWitness) (depth : Nat)
    (approval : EnvironmentApproval) where
  root : ScientificRoot packet limits selector inventory depth approval
  requested : CheckedStatementRequest request requestLimits root.selected.conclusion.source.data

/-- Compose source-bound root verification with the exact typed request.
Hash confirmation of the selected object preimages remains a host obligation. -/
def certifyRequestedMethodRoot (packet request : List UInt8) (limits requestLimits : Limits)
    (selector : Graph.RootSelector) (inventory : Graph.InventoryWitness) (depth fuel : Nat)
    (approval : EnvironmentApproval) :
    Option (RequestedMethodRoot packet request limits requestLimits selector inventory depth approval) := do
  let root ← certifyMethodRoot packet limits selector inventory depth fuel approval
  let requested ← checkStatementRequest request requestLimits root.selected.conclusion.source.data
  some ⟨root, requested⟩

theorem RequestedMethodRoot.sound {packet request limits requestLimits selector inventory depth approval}
    (checked : RequestedMethodRoot packet request limits requestLimits selector inventory depth approval)
    (world : World) (holds : AssumptionsHold checked.root.selected.source.unique checked.root.assumptions world) :
    Graph.decodePacketBytes packet limits = .ok checked.root.selected.source.view.packet ∧
    checked.root.selected.reference.raw = selector.expected ∧
    Grammar.ByteDocument request checked.requested.value ∧
    Grammar.Admissible requestLimits request checked.requested.value ∧
    Canonical.normalize checked.requested.value = statementValue checked.root.selected.conclusion.source.data ∧
    statementMeaning checked.root.selected.source.unique checked.root.selected.conclusion world := by
  have original := scientificRoot_original_bytes checked.root
  obtain ⟨document, admissible, statement⟩ := checked.requested.original
  exact ⟨original.1, original.2.2.1, document, admissible, statement,
    scientificRoot_conclusion checked.root world holds⟩

end GeoLean.Scientific.Methods
