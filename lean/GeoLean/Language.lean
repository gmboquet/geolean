import GeoLean.Finite
import GeoLean.Physics
import GeoLean.Units

/-! An embedded declaration form; normal Lean notation and tactics remain available.
    The frontend expands to ordinary kernel-checked definitions. -/
syntax (docComment)? "science_claim " ident " : " term " := " term : command

macro_rules
  | `($[$doc:docComment]? science_claim $name:ident : $type:term := $proof:term) =>
      `($[$doc:docComment]? def $name : $type := $proof)
