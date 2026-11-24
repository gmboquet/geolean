import ExactPacketSyntax
import GeoLean.Wire.Scientific.Methods.RequestedRoot
import GeoLean.Wire.Graph.ConfirmedRoot
import GeoLean.General.SourceCorrespondence

namespace GeoLean.ExactPacket
open Wire Scientific.Objects Scientific.Claims Scientific.Methods Scientific.Roots

set_option maxRecDepth 50000
set_option maxHeartbeats 400000
set_option exponentiation.threshold 10000
private def bytes (source : String) : List UInt8 :=
  source.toUTF8.data.toList

private def limits : Limits := {bytes := 4096, depth := 16, nodes := 128}

private def literal (value unit : String) : String :=
  r#"{"tag":"term","value":{"tag":"literal","unit":"# ++ unit ++ r#","value":""# ++ value ++ r#""}}"#

private def predicate (symbol bound : String) (unit := "[0,0,0,0,0,0,0]")
    (argument := "165649/31250") : String :=
  r#"{"args":["# ++ literal argument "[0,0,0,0,0,0,0]" ++ "," ++ literal bound unit ++
    r#"],"symbol":""# ++ symbol ++ r#"","tag":"predicate"}"#

private def payload (body : String) (context := "[]") : String :=
  r#"{"context":"# ++ context ++ r#","proposition":"# ++ body ++ "}"

private def retained : String := include_str "request.json"

private def exactQuantity (value : String) : Argument :=
  .term (.object [
    ("tag", .string "literal"),
    ("unit", .array (List.replicate 7 (.integer 0))),
    ("value", .string value)])

private def expected : StatementData :=
  ⟨[], .atom .expLower [exactQuantity "165649/31250", exactQuantity "200/1"]⟩

private def selector : Graph.RootSelector :=
  ⟨0, ⟨"sha256:22a360042fc09c69f7b89604f24884c1d363247767504fcce59003dceeb00cba", "certificate", "0.2"⟩⟩
private def statementDigest := "sha256:59f34b7ebee9889aba3588d8e86763f65b89d14940df6f6fbdf541666f94a505"
private def environmentDigest := "sha256:ec45223b2412ee0ece062dfa9ab9bfab4e8f519e7ee5619b53cea8293a0de397"
private def inventory : Graph.InventoryWitness :=
  ⟨[(selector.expected.digest, 0, []), (statementDigest, 0, [statementDigest]),
    (environmentDigest, 0, [environmentDigest])]⟩
private def environment : EnvironmentData :=
  ⟨"797c613eb9b6d4ec95db23e3e00af9ac6657f24b", "f897ebcf72cd16f89ab4577d0c826cd14afaafc7",
    ⟨"sha256:d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8", 2786, "application/json"⟩,
    "sha256:ab4c96a66aa8a5755437ad7861ba7cce0e31d1611eb953317474c579c06b81c0",
    "sha256:369d6a3b5695a0683c45af7b58374f03d8d128cd72c67b47f0e5e231f368ec03",
    ["propext", "Classical.choice", "Quot.sound"], "spd-bernoulli-mean/v1"⟩
private def approval : EnvironmentApproval := ⟨environment, by decide +kernel, by decide +kernel⟩
-- GRAPH INPUT

theorem original_packet_decodes : Graph.decodePacketBytes originalPacket packetLimits = .ok graph := by
  unfold Graph.decodePacketBytes
  rw [packetDecoded]
  rfl

private def originalSelection :=
  (SelectedSource.fromDecoded graph original_packet_decodes selector inventory 32).toOption

private theorem selectionChecked : originalSelection.isSome = true := by decide +kernel

private def source := originalSelection.get selectionChecked

private theorem packetMatches : source.view.packet = graph :=
  Except.ok.inj ((selectedSource_facts source).1.symm.trans original_packet_decodes)

private def reference : TypedRef "certificate" := ⟨selector.expected, by decide +kernel, rfl⟩

private def unique : Graph.UniqueEntries graph.objects := by decide +kernel

private def originalView := readCertificate 16 graph.objects approval reference

private theorem viewChecked : originalView.isSome = true := by decide +kernel

private def view := originalView.get viewChecked

private theorem statementEq {a b : StatementData} (validA : StatementValid a) (validB : StatementValid b)
    (same : statementValue a = statementValue b) : a = b := by
  let fuel := a.proposition.height + b.proposition.height + 1
  have first : decodeStatement fuel (statementValue a) = some a :=
    decodeStatement_exact.mpr ⟨rfl, validA, by dsimp [fuel]; omega⟩
  have second : decodeStatement fuel (statementValue a) = some b :=
    decodeStatement_exact.mpr ⟨same, validB, by dsimp [fuel]; omega⟩
  exact Option.some.inj (first.symm.trans second)

private theorem sourcePayload : view.conclusion.source.entry.object.payload = statementValue expected := by
  decide +kernel

private theorem expectedValid : StatementValid expected := by decide +kernel

theorem original_statement_exact : view.conclusion.source.data = expected :=
  statementEq view.conclusion.source.valid expectedValid (view.conclusion.source.source.symm.trans sourcePayload)

private theorem ruleChecked : (certifyMethod 16 unique view).isSome = true := by decide +kernel
private theorem declaredEmpty : view.header.payload.value.premises = [] := by decide +kernel
private theorem activeEmpty : view.active = [] := by decide +kernel
private theorem notCut : isCut view.witness = false := by decide +kernel
private theorem witnessEmpty : witnessAssumptions view.witness = [] := by decide +kernel

private def leaf {entries environment reference} (v : CertificateView entries environment reference)
    (u : Graph.UniqueEntries entries) (rule : RuleLemma u environment v)
    (declared : v.header.payload.value.premises = []) (active : v.active = [])
    (inference : isCut v.witness = false) (assumptions : witnessAssumptions v.witness = []) :
    ProofDAG entries u environment reference [] := by
  have declaredProof : PremiseDAG entries u environment v.header.payload.value.premises [] :=
    declared.symm ▸ PremiseDAG.nil
  have activeProof : PremiseDAG entries u environment v.active [] := active.symm ▸ PremiseDAG.nil
  have exactContext : canonicalRefs (witnessAssumptions v.witness ++ []) = [] := by simp [assumptions, canonicalRefs]
  exact Eq.mp (congrArg (ProofDAG entries u environment reference) exactContext)
    (.inference v declaredProof activeProof inference rule)

private theorem singletonOrder : rootCertificateRefs source.view.order = [reference] := by decide +kernel

private def discharged {entries environment reference} {v : CertificateView entries environment reference}
    {u : Graph.UniqueEntries entries} (selected : Option (PLift (RuleLemma u environment v)))
    (checked : selected.isSome = true) : RuleLemma u environment v :=
  (selected.get checked).down

-- Keep the decoded projections shared when assembling the dependent proof.
attribute [local irreducible] view source

private def proof : ProofDAG graph.objects unique approval reference [] :=
  @leaf graph.objects approval reference view unique
    (@discharged graph.objects approval reference view unique (certifyMethod 16 unique view) ruleChecked)
    declaredEmpty activeEmpty notCut witnessEmpty

private def assembleRoot {bytes limits selector inventory depth entries environment reference}
    (src : SelectedSource bytes limits selector inventory depth)
    (same : src.view.packet.objects = entries) (requested : reference.raw = selector.expected)
    (view : CertificateView entries environment reference) {unique : Graph.UniqueEntries entries}
    {assumptions}
    (proof : ProofDAG entries unique environment reference assumptions)
    (order : rootCertificateRefs src.view.order = [reference]) :
    ScientificRoot bytes limits selector inventory depth environment := by
  subst entries
  let selected : SelectedCertificateSyntax bytes limits selector inventory depth :=
    ⟨src, reference, requested, view.header, view.witness, view.witnessSource, view.witnessValid,
      view.rule, view.conclusion⟩
  exact ⟨selected, assumptions, proof, _, order.symm ▸ PremiseDAG.cons proof PremiseDAG.nil⟩

private theorem assembledStatement {bytes limits selector inventory depth entries environment reference}
    (src : SelectedSource bytes limits selector inventory depth)
    (same : src.view.packet.objects = entries) (requested : reference.raw = selector.expected)
    (view : CertificateView entries environment reference) {unique : Graph.UniqueEntries entries}
    {assumptions}
    (proof : ProofDAG entries unique environment reference assumptions)
    (order : rootCertificateRefs src.view.order = [reference]) :
    (assembleRoot src same requested view proof order).selected.conclusion.source.data = view.conclusion.source.data := by
  subst entries
  rfl

private theorem assembledAssumptions {bytes limits selector inventory depth entries environment reference}
    (src : SelectedSource bytes limits selector inventory depth)
    (same : src.view.packet.objects = entries) (requested : reference.raw = selector.expected)
    (view : CertificateView entries environment reference) {unique : Graph.UniqueEntries entries}
    {assumptions}
    (proof : ProofDAG entries unique environment reference assumptions)
    (order : rootCertificateRefs src.view.order = [reference]) :
    (assembleRoot src same requested view proof order).assumptions = assumptions := by
  subst entries
  rfl

private def root := @assembleRoot originalPacket packetLimits selector inventory 32 graph.objects approval reference
  source (congrArg Graph.Packet.objects packetMatches) rfl view unique [] proof singletonOrder

private theorem rootStatement : root.selected.conclusion.source.data = expected :=
  (@assembledStatement originalPacket packetLimits selector inventory 32 graph.objects approval reference
    source (congrArg Graph.Packet.objects packetMatches) rfl view unique [] proof singletonOrder).trans
    original_statement_exact

private theorem rootUnconditional : root.assumptions = [] :=
  @assembledAssumptions originalPacket packetLimits selector inventory 32 graph.objects approval reference
    source (congrArg Graph.Packet.objects packetMatches) rfl view unique [] proof singletonOrder

private def exactRequest := checkStatementRequest (bytes retained) limits expected

private theorem requestChecked : exactRequest.isSome = true := by decide +kernel

/-- The original packet and independent request select the same checked proposition. -/
def checkedRequest : RequestedMethodRoot originalPacket (bytes retained) packetLimits limits selector inventory 32 approval :=
  ⟨root, rootStatement.symm ▸ exactRequest.get requestChecked⟩

theorem original_request_normalizes :
    Canonical.normalize checkedRequest.requested.value = statementValue expected :=
  checkedRequest.requested.original.2.2.trans (congrArg statementValue rootStatement)

private theorem unconditional {packet request limits requestLimits selector inventory depth approval}
    (checked : RequestedMethodRoot packet request limits requestLimits selector inventory depth approval)
    (noAssumptions : checked.root.assumptions = []) (world : World) :
    statementMeaning checked.root.selected.source.unique checked.root.selected.conclusion world :=
  scientificRoot_without_assumptions checked.root noAssumptions world

theorem original_statement_proved (world : World) :
    statementMeaning checkedRequest.root.selected.source.unique checkedRequest.root.selected.conclusion world :=
  @unconditional originalPacket (bytes retained) packetLimits limits selector inventory 32 approval
    checkedRequest rootUnconditional world

-- MEASURED OBJECTS

private def measuredHash (input : List UInt8) : String :=
  ((measuredObjects.find? fun (raw, _) =>
    Canonical.hashPreimage (bytes raw) == input).map Prod.snd).getD ""

private def verifyPacket (request : String) (requested := selector) :=
  General.confirmExactMethodRequest measuredHash originalPacket (bytes request) packetLimits limits
    requested inventory 32 16 approval
private def reordered := r#" { "proposition": "# ++ predicate "exp_lower/v1" "200/1" ++ r#", "context": [] } "#
private def changedBound := payload (predicate "exp_lower/v1" "201/1")
private def changedDimension := payload (predicate "exp_lower/v1" "200/1" "[1,0,0,0,0,0,0]")
private def changedSymbol := payload (predicate "other/v1" "200/1")
private def changedContext := payload (predicate "exp_lower/v1" "200/1") "[true]"
private def changedArgument := payload (predicate "exp_lower/v1" "200/1" (argument := "2/1"))
private def foreignSelector : Graph.RootSelector := ⟨0, ⟨statementDigest, "statement", "0.2"⟩⟩


private def normalized (raw : List UInt8) (bounds : Limits) : Option String :=
  (parseBytes raw bounds).toOption.map (fun v => String.mk (Canonical.renderFast (Canonical.normalizeFast v)))

private def observed (label request : String) (candidate : Graph.RootSelector := selector) : Lean.Json :=
  Lean.Json.mkObj [
    ("label", .str label),
    ("original", .str request),
    ("canonical", Lean.toJson (normalized (bytes request) limits)),
  ("accepted", .bool (verifyPacket request candidate).toOption.isSome)]

private def confirmed := Graph.confirmPacketRoot measuredHash originalPacket packetLimits selector inventory 32
private def wrongHash := Graph.confirmPacketRoot (fun _ => "") originalPacket packetLimits selector inventory 32
private def refusedHash : Bool :=
  match wrongHash with
  | .error .hashMismatch => true
  | _ => false

private def combinedRefusedHash : Bool :=
  match General.confirmExactMethodRequest (fun _ => "") originalPacket (bytes retained)
      packetLimits limits selector inventory 32 16 approval with
  | .error (.graph .hashMismatch) => true
  | _ => false

theorem confirmed_request_uses_one_packet
    (checked : General.ConfirmedMethodRequest measuredHash originalPacket (bytes retained)
      packetLimits limits selector inventory 32 approval)
    (world : World) (holds : AssumptionsHold checked.methodRoot.root.selected.source.unique
      checked.methodRoot.root.assumptions world) :
    checked.methodRoot.root.selected.source.view.packet = checked.confirmedGraph.view.packet :=
  (checked.sound world holds).2.2.1

#guard confirmed.toOption.isSome
#guard refusedHash
#guard (verifyPacket retained).toOption.isSome
#guard combinedRefusedHash

#eval IO.println <| "W06-OBSERVATIONS " ++ (Lean.Json.mkObj [
  ("canonical_packet", Lean.toJson (normalized originalPacket packetLimits)),
  ("host_preimages_confirmed", .bool confirmed.toOption.isSome),
  ("wrong_hash_refused", .bool refusedHash),
  ("combined_method_confirmed", .bool (verifyPacket retained).toOption.isSome),
  ("combined_wrong_hash_refused", .bool combinedRefusedHash),
  ("requests", .arr #[
    observed "original" retained,
    observed "reordered" reordered,
    observed "changed-lower" changedBound,
    observed "changed-unit" changedDimension,
    observed "changed-symbol" changedSymbol,
    observed "changed-context" changedContext,
    observed "changed-argument" changedArgument,
    observed "foreign-selector" retained foreignSelector])]).compress

#print axioms original_packet_decodes
#print axioms original_statement_exact
#print axioms checkedRequest
#print axioms original_request_normalizes
#print axioms original_statement_proved
#print axioms confirmed_request_uses_one_packet

end GeoLean.ExactPacket
