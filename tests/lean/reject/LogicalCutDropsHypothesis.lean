import GeoLean.Semantics

-- A source requiring A cannot become an unconditional C using an unrelated True.
example (A C : Prop) (source : A → C) : C := by
  exact GeoLean.Semantics.cut A C source True.intro
