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

/-- Reverse kernel-dependency edges. A module can reach a target only if it
imports the target's defining module (possibly transitively). Private and
generated declarations participate as intermediate nodes. -/
private def reversePhysicalEdges (env : Environment) (laws : Array Name) :
    NameMap (List Name) := Id.run do
  let mut possible : NameSet := .ofList (laws.toList.filterMap (moduleOf env))
  for i in [:env.header.modules.size] do
    let some mod := env.header.modules[i]? | continue
    let modName := mod.module
    if env.header.moduleData[i]!.imports.any (fun dep => possible.contains dep.module) then
      possible := possible.insert modName
  let mut users : NameMap (List Name) := {}
  for (name, info) in env.constants.toList do
    let some modName := moduleOf env name | continue
    unless possible.contains modName && (`GeoLean).isPrefixOf modName do continue
    for dep in info.getUsedConstantsAsSet do
      users := users.insert dep (name :: (users.getD dep []))
  return users

private partial def reverseReachable (users : NameMap (List Name)) (pending : List Name)
    (seen : NameSet) : NameSet :=
  match pending with
  | [] => seen
  | name :: rest =>
    if seen.contains name then reverseReachable users rest seen
    else reverseReachable users (users.getD name [] ++ rest) (seen.insert name)

/-- References describe kernel expression dependencies, including project
declarations referred to by types and proof terms. A reference alone does
not establish that a theorem follows from a law without other premises. -/
private def lawReferences (name : Name) (info : ConstantInfo) (laws : Array Name)
    (reaches : NameMap NameSet) : Json := Id.run do
  let mut directType : Array String := #[]
  let mut directProof : Array String := #[]
  let mut indirect : Array String := #[]
  if laws.any (fun law => (reaches.getD law {}).contains name) then
    let types := info.type.getUsedConstants
    let proof := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    for law in laws do
      if types.contains law then directType := directType.push law.toString
      if proof.contains law then directProof := directProof.push law.toString
      let via := fun dep => dep != law && (reaches.getD law {}).contains dep
      if types.any via || proof.any via then indirect := indirect.push law.toString
  return Json.mkObj [("direct_type", toJson directType), ("direct_proof", toJson directProof),
                     ("via_project_declaration", toJson indirect)]

private def emitPremises (requested : String) (laws : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  for law in laws do
    unless (moduleOf env law).any (fun m => (`GeoLean).isPrefixOf m) do
      throwError "unknown imported GeoLean law {law}"
  let mut reaches : NameMap NameSet := {}
  if !laws.isEmpty then
    let users := reversePhysicalEdges env laws
    for law in laws do
      reaches := reaches.insert law (reverseReachable users [law] {})
  let mut names := #[]
  for (name, info) in env.constants.toList do
    let .thmInfo _ := info | continue
    if name.isInternal || name.isInternalDetail || isPrivateName name then continue
    let some modName := moduleOf env name | continue
    unless (`GeoLean).isPrefixOf modName do continue
    if !requested.isEmpty && modName.toString != requested &&
        !modName.toString.startsWith (requested ++ ".") then continue
    names := names.push name
  let modules := env.allImportedModuleNames.filter (fun n => (`GeoLean).isPrefixOf n)
  logInfo m!"geolean-modules {toJson (modules.map Name.toString)}"
  for name in names.qsort (fun a b => a.toString < b.toString) do
    let some info := env.find? name | continue
    let some modName := moduleOf env name | continue
    let refs := lawReferences name info laws reaches
    let row ← liftTermElabM <| withOptions (fun opts => opts.setBool `pp.fullNames true) do
      Meta.forallTelescope info.type fun xs conclusion => do
        let binders ← xs.mapM fun x => do
          let decl ← x.fvarId!.getDecl
          pure <| Json.mkObj [("name", toJson decl.userName.toString),
            ("type", toJson (← Meta.ppExpr decl.type).pretty),
            ("proposition", toJson (← Meta.isProp decl.type))]
        pure <| Json.mkObj [("module", toJson modName.toString), ("theorem", toJson name.toString),
          ("law_references", refs), ("binders", toJson binders), ("conclusion", toJson (← Meta.ppExpr conclusion).pretty)]
    logInfo m!"geolean-premises {row.compress}"

elab "#geolean_premises " modulePrefix:str : command =>
  emitPremises modulePrefix.getString #[]

elab "#geolean_premises " modulePrefix:str " tracing " "[" laws:ident,* "]" : command =>
  emitPremises modulePrefix.getString (laws.getElems.map (·.getId))

end GeoLean.Proof.EarthChallengeTheoremAudit
