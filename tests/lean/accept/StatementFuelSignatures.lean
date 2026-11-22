import GeoLean.Wire.Scientific.Claims.PropositionElaboration

namespace GeoLean.W38StatementSignature
open GeoLean.Wire GeoLean.Scientific GeoLean.Scientific.Claims
open GeoLean.Scientific.Objects

theorem codec {α : Type} {extract : Value → Option α} {encode : α → Value}
    {valid : α → Prop} [DecidablePred valid] {input : Value} {result : α} :
    Graph.checkedDecode extract encode valid input = some result ↔
      extract input = some result ∧ input = encode result ∧ valid result :=
  Graph.checkedDecode_exact

theorem proposition {fuel : Nat} {input : Value} {raw : RawProposition} :
    decodeProposition fuel input = some raw ↔
      input = propositionValue raw ∧ rawValid raw = true ∧ raw.height < fuel :=
  decodeProposition_exact

theorem statement {fuel : Nat} {input : Value} {source : StatementData} :
    decodeStatement fuel input = some source ↔
      input = statementValue source ∧ StatementValid source ∧ source.proposition.height < fuel :=
  decodeStatement_exact

theorem originalBytes {fuel : Nat} {input : List UInt8} {limits : Limits} {source : StatementData} :
    Fields.decodeBytes (decodeStatement fuel) input limits = some source ↔
      Grammar.ByteDocument input (statementValue source) ∧
      Grammar.Admissible limits input (statementValue source) ∧
      StatementValid source ∧ source.proposition.height < fuel :=
  decodeStatementBytes_exact

theorem children {entries : List Graph.Entry} {context : Context}
    (step : ∀ raw, Option (TypedProposition entries context (propositionValue raw)))
    (parts : List RawProposition) :
    (elaborateChildren step parts).isSome = true ↔ ∀ part ∈ parts, (step part).isSome = true :=
  elaborateChildren_accepts_iff step parts

theorem logical {entries : List Graph.Entry} {context : Context} {raw : RawProposition} {fuel : Nat}
    (hasLogicalSyntax : LogicalProposition raw) :
    (elaborateProposition fuel entries context raw).isSome = true ↔ rawValid raw = true ∧ raw.height < fuel :=
  elaborateLogical_exact hasLogicalSyntax

theorem graphRead {fuel : Nat} {entries : List Graph.Entry} {reference : TypedRef "statement"}
    {entry : Graph.Entry} {source : StatementData} :
    (readStatement fuel entries reference).map (fun result => (result.entry, result.data)) =
      some (entry, source) ↔
        Graph.resolve entries reference.raw = some entry ∧
        entry.object.payload = statementValue source ∧ StatementValid source ∧ source.proposition.height < fuel :=
  readStatement_exact

theorem graphLogical {fuel : Nat} {entries : List Graph.Entry} {reference : TypedRef "statement"}
    {entry : Graph.Entry} {source : StatementData} (logicalSource : LogicalProposition source.proposition) :
    (elaborateStatement fuel entries reference).map
      (fun result => (result.source.entry, result.source.data)) = some (entry, source) ↔
        Graph.resolve entries reference.raw = some entry ∧
        entry.object.payload = statementValue source ∧ StatementValid source ∧ source.proposition.height < fuel :=
  elaborateStatement_logical_exact logicalSource

#print axioms codec
#print axioms proposition
#print axioms statement
#print axioms originalBytes
#print axioms children
#print axioms logical
#print axioms graphRead
#print axioms graphLogical

end GeoLean.W38StatementSignature
