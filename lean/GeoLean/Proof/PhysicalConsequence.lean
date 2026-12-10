/-! A physical implication with a realizable law and a falsifiable conclusion.
The physical basis is reviewed independently. All state variables range over
the same raw world in all three obligations. -/
namespace GeoLean.Proof

structure PhysicalConsequence {World : Type} (laws claim : World → Prop) : Prop where
  sound : ∀ w, laws w → claim w
  realizable : ∃ w, laws w
  counterexample_without_laws : ∃ w, ¬ claim w

end GeoLean.Proof
