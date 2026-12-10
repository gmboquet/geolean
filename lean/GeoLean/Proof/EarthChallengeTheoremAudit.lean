import Lean

/-!
# Inspecting a source theory proof in the aggregate Lean environment

The completion register reads this command's JSON messages. It checks the
reviewed theorem statement, premise inventory, transitive proof references
and axiom list against declarations loaded by the aggregate build.
-/

namespace GeoLean.Proof.EarthChallengeTheoremAudit

open Lean Elab Command

private def moduleOf (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.allImportedModuleNames[index.toNat]?

/-- Traverse project proof terms to check reuse through paper-specific wrappers.
Stop at library declarations after recording their names. -/
private partial def usedDeclarations (env : Environment) (pending : List Name)
    (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then
      usedDeclarations env rest seen
    else
      let seen := seen.insert name
      let imports := (moduleOf env name).any (fun name => (`GeoLean).isPrefixOf name)
      let dependencies := if imports then
        ((env.find? name).bind fun info => info.value? (allowOpaque := true)).map
          (fun proof => proof.getUsedConstants.toList) |>.getD []
        else []
      usedDeclarations env (dependencies ++ rest) seen

elab "#earth_theorem_audit " theoremName:ident " uses " "[" names:ident,* "]" : command => do
  let env ← getEnv
  let name := theoremName.getId
  let some (.thmInfo theoremInfo) := env.find? name
    | throwErrorAt theoremName "expected an imported Lean theorem"
  let some moduleName := moduleOf env name
    | throwErrorAt theoremName "cannot identify the theorem's imported module"
  unless (`GeoLean).isPrefixOf moduleName do
    throwErrorAt theoremName "expected a GeoLean theorem"
  let used := usedDeclarations env theoremInfo.value.getUsedConstants.toList {}
  let requirements := names.getElems.map (·.getId)
  for need in requirements do
    if need == name || !used.contains need then
      throwErrorAt theoremName "proof term does not use {need}"
    let some (.thmInfo _) := env.find? need
      | throwErrorAt theoremName "proof reference {need} is not a theorem"
  let axioms ← collectAxioms name
  let (statement, premises) ← liftTermElabM <| withOptions
    (fun opts => opts.setBool `pp.fullNames true |>.setBool `pp.universes true) do
      let statement := (← Meta.ppExpr theoremInfo.type).pretty
      Meta.forallTelescope theoremInfo.type fun binders _ => do
        let premises ← binders.mapM fun binder => do
          let decl ← binder.fvarId!.getDecl
          let binderType := (← Meta.ppExpr decl.type).pretty
          let isProposition ← Meta.isProp decl.type
          pure <| Json.mkObj [
            ("name", toJson decl.userName.toString),
            ("type", toJson binderType),
            ("proposition", toJson isProposition)]
        pure (statement, premises)
  let payload := Json.mkObj [
    ("theorem", toJson name.toString),
    ("module", toJson moduleName.toString),
    ("statement", toJson statement),
    ("binders", toJson premises),
    ("axioms", toJson (axioms.map (·.toString))),
    ("checked_uses", toJson (requirements.map (·.toString)))]
  logInfo m!"earth-theorem-audit {payload.compress}"

end GeoLean.Proof.EarthChallengeTheoremAudit
