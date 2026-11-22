import GeoLean.Wire.FormalGrammar

namespace GeoLean.Wire.Grammar

structure ResourceUsage where
  nodes : Nat
  depth : Nat
  stringChars : Nat

mutual
  def measureValue : Value → ResourceUsage
    | .null | .bool _ | .integer _ => ⟨1, 0, 0⟩
    | .string s => ⟨1, 0, s.length⟩
    | .array values => let usage := measureArray values; ⟨usage.nodes + 1, usage.depth + 1, usage.stringChars⟩
    | .object fields => let usage := measureFields fields; ⟨usage.nodes + 1, usage.depth + 1, usage.stringChars⟩

  def measureArray : List Value → ResourceUsage
    | [] => ⟨0, 0, 0⟩
    | value :: tail =>
      let head := measureValue value
      let rest := measureArray tail
      ⟨head.nodes + rest.nodes, max head.depth rest.depth, max head.stringChars rest.stringChars⟩

  def measureFields : List (String × Value) → ResourceUsage
    | [] => ⟨0, 0, 0⟩
    | (key, value) :: tail =>
      let head := measureValue value
      let rest := measureFields tail
      ⟨head.nodes + 1 + rest.nodes, max head.depth rest.depth,
        max key.length (max head.stringChars rest.stringChars)⟩
end

theorem measureValue_shape (value : Value) :
    Shape value (measureValue value).nodes (measureValue value).depth (measureValue value).stringChars := by
  apply Value.recOn
    (motive_1 := fun v => Shape v (measureValue v).nodes (measureValue v).depth (measureValue v).stringChars)
    (motive_2 := fun vs => Shapes vs (measureArray vs).nodes (measureArray vs).depth (measureArray vs).stringChars)
    (motive_3 := fun fs => FieldShapes fs (measureFields fs).nodes (measureFields fs).depth (measureFields fs).stringChars)
    (motive_4 := fun f => Shape f.2 (measureValue f.2).nodes (measureValue f.2).depth (measureValue f.2).stringChars) value
  · exact .null
  · intro b; exact .bool b
  · intro i; exact .integer i
  · intro s; exact .string s
  · intro vs ih; exact .array _ _ _ _ ih
  · intro fs ih; exact .object _ _ _ _ ih
  · exact .nil
  · intro v vs head tail; exact .cons _ _ _ _ _ _ _ _ head tail
  · exact .nil
  · intro field fs head tail
    cases field with
    | mk k v => exact .cons _ _ _ _ _ _ _ _ _ head tail
  · intro k v ih; exact ih

/-- Check the same resource limits as the byte grammar for an independently
    constructed document witness. Object keys count toward the node and string limits. -/
def checkDocumentLimits (limits : Limits) (bytes : List UInt8) (value : Value) : Bool :=
  let usage := measureValue value
  decide (0 < limits.bytes ∧ 0 < limits.depth ∧ 0 < limits.nodes ∧ 0 < limits.stringChars ∧
    bytes.length ≤ limits.bytes ∧ usage.nodes ≤ limits.nodes ∧
    usage.depth ≤ limits.depth ∧ usage.stringChars ≤ limits.stringChars)

theorem checkDocumentLimits_sound {limits bytes value}
    (checked : checkDocumentLimits limits bytes value = true) : Admissible limits bytes value := by
  unfold checkDocumentLimits at checked
  have ⟨pb, pd, pn, ps, length, nodes, depth, chars⟩ := of_decide_eq_true checked
  exact ⟨pb, pd, pn, ps, length, _, _, _, measureValue_shape value, nodes, depth, chars⟩

end GeoLean.Wire.Grammar
