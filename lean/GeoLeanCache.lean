import Cache.Requests

/- Download only theorem artifacts for archive-pinned dependencies. This helper
   omits the unrelated ProofWidgets JavaScript release fetch. The upstream
   source files and cache hash algorithm remain unchanged. -/
open Cache IO Hashing Requests in
 def main (args : List String) : IO Unit := CacheM.run do
  let roots ← parseArgs ("get" :: args)
  let memo ← getHashMemo roots
  let hashes ← memo.filterByRootModules roots.keys
  let parallel ← validateCurl
  validateLeanTar
  downloadFiles "leanprover-community/mathlib4" hashes false parallel true
  unpackCache hashes false
