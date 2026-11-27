import GeoLean.Language.V1.ParserSoundness
import GeoLean.Language.V1.ModulesNative

/-! Interpret the original language 1.0 headers and contiguous leading imports.
The remaining declarations and the module graph keep their separate checks.
Matching a graph edge assumes the host has measured the selected original files. -/

namespace GeoLean.Language.V1.ImportSource

open Parser

structure LocatedImport where
  name : String
  nameSpan : Span
  version : String
  versionSpan : Span
  namespaceAlias : Option (String × Span)
  location : Span
  deriving DecidableEq

def LocatedImport.importNamespace (decl : LocatedImport) : String :=
  (decl.namespaceAlias.map Prod.fst).getD decl.name

structure SourceImports where
  header : Module
  declarations : List LocatedImport
  bodyStart : Nat
  deriving DecidableEq

private def readImport (bytes : List UInt8) (cursor : Cursor) : Option (LocatedImport × Cursor) := do
  let (opening, nameStart) ← consume bytes cursor (.word "import")
  let first ← nameStart.tokens.head?
  let ((name, nameSpan), _) ← parseModuleName (bytes.length + 1) [] first.location nameStart.tokens
  let afterName ← grammarQualifiedName bytes (bytes.length + 1) (qualifiedComponents name)
    nameSpan first.location.start nameStart
  let (_, versionStart) ← consume bytes afterName (.word "version")
  let (versionToken, _) ← takeString versionStart.tokens
  let version := stringValue versionToken
  ensure (!version.isEmpty)
  let (versionToken, afterVersion) ← consume bytes versionStart (.text version)
  let (namespaceAlias, afterAlias) ←
    if afterVersion.tokens.head?.map Token.kind == some (.word "as") then do
      let (_, aliasStart) ← consume bytes afterVersion (.word "as")
      let (aliasToken, _) ← takeIdentifier aliasStart.tokens
      let name := wordValue aliasToken
      let (checked, afterAlias) ← consume bytes aliasStart (.word name)
      pure (some (name, checked.location), afterAlias)
    else pure (none, afterVersion)
  let (finish, remaining) ← consume bytes afterAlias (.symbol ";")
  let location : Span :=
    ⟨opening.location.start, finish.location.finish, opening.location.line, opening.location.column⟩
  some (⟨name, nameSpan, version, versionToken.location, namespaceAlias, location⟩, remaining)

private def readLeadingImports (bytes : List UInt8) :
    Nat → Cursor → Option (List LocatedImport × Cursor)
  | remaining, cursor =>
      if cursor.tokens.head?.map Token.kind != some (.word "import") then some ([], cursor)
      else match remaining with
        | 0 => none
        | remaining + 1 => do
            let (decl, following) ← readImport bytes cursor
            let (decls, finish) ← readLeadingImports bytes remaining following
            some (decl :: decls, finish)
termination_by structural remaining _ => remaining

/-- Return the checked leading import prefix and cursor at the original body. -/
def parseSourceImportPrefix (limits : Limits) (bytes : List UInt8) : Option (SourceImports × Cursor) := do
  let tokens ← lex limits bytes
  let (header, remaining) ← parseHeader tokens
  ensure (header.language == "1.0" && !header.version.isEmpty)
  let start ← grammarHeader bytes tokens header
  ensure (start.tokens == remaining)
  let (decls, finish) ← readLeadingImports bytes limits.maxDeclarations start
  let next ← finish.tokens.head?
  some (⟨header, decls, next.location.start⟩, finish)

/-- Return the located leading import prefix and the position of the next token. -/
def parseSourceImports (limits : Limits) (bytes : List UInt8) : Option SourceImports :=
  (parseSourceImportPrefix limits bytes).map Prod.fst

/-- Source declares namespace, name and version. The selected graph measures the target file. -/
def matchesEdge (decl : LocatedImport) (edge : ModulesNative.Import) : Bool :=
  (edge.importNamespace == decl.importNamespace && edge.targetName == decl.name) &&
    edge.targetVersion == decl.version

theorem matchesEdge_sound (decl : LocatedImport) (edge : ModulesNative.Import)
    (matched : matchesEdge decl edge = true) :
    edge.importNamespace = decl.importNamespace ∧ edge.targetName = decl.name ∧
      edge.targetVersion = decl.version := by
  unfold matchesEdge at matched
  obtain ⟨nameChecks, versionCheck⟩ := Bool.and_eq_true_iff.mp matched
  obtain ⟨namespaceCheck, targetCheck⟩ := Bool.and_eq_true_iff.mp nameChecks
  exact ⟨beq_iff_eq.mp namespaceCheck, beq_iff_eq.mp targetCheck, beq_iff_eq.mp versionCheck⟩

inductive ImportError where
  | sourceGrammar
  | missingOriginal (name version : String) (location : Span)
  | ownerMismatch
  | edgeMismatch
  deriving DecidableEq

/-- Check the selected owner's edge order and the source declaration on every
edge. A module outside the admitted prefix needs a separate grammar check. -/
def checkOriginalImports (limits : Limits) (bytes : List UInt8)
    (nodes : List ModulesNative.ModuleNode) (owner : Nat) : Except ImportError SourceImports := do
  let some source := parseSourceImports limits bytes | .error .sourceGrammar
  if let some missing := source.declarations.find? (fun decl =>
      !nodes.any (fun node => node.name == decl.name && node.version == decl.version)) then
    throw (.missingOriginal missing.name missing.version missing.location)
  let some root := nodes[owner]? | .error .ownerMismatch
  if root.name != source.header.name || root.version != source.header.version ||
      root.language != source.header.language then
    throw .ownerMismatch
  if root.imports.length != source.declarations.length ||
      !(source.declarations.zip root.imports).all (fun (decl, edge) =>
        matchesEdge decl edge && ModulesNative.validImport nodes owner edge) then
    throw .edgeMismatch
  pure source

#print axioms matchesEdge_sound

end GeoLean.Language.V1.ImportSource
