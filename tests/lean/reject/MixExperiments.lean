import GeoLean
open GeoLean

example {W O : Type} (E F : Experiment W O) (A : W → Prop)
    (C : W → O → Bool) (h : Derivation E A C 1) : Derivation F A C 1 := h
