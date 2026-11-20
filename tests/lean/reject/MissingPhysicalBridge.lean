import GeoLean
open GeoLean

example {World : Type} (A Q : World → Prop) (f : World → Nat)
    (modelProof : ∀ w, A w → f w = 10) : ∀ w, A w → Q w := modelProof
