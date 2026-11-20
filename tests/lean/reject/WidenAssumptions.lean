import GeoLean
open GeoLean

example {W O : Type} (E : Experiment W O) (A B : W → Prop)
    (C : W → O → Bool) (h : Derivation E A C 1) : Derivation E B C 1 := h
