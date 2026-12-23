import Emit.Package
/-! Writing a package into a folder: only what changed, and nothing the generator didn't list. -/
namespace Emit
open Lean (Json)

/-- Whether a path stays inside the folder it is written to. -/
def safePath (p : String) : Bool :=
  !p.isEmpty && !p.startsWith "/" && (p.splitOn "/").all (fun part => part != "" && part != "." && part != ".." && !part.contains '\\')

/-- The paths a folder's manifest lists, when it has one that can be read. -/
def listedIn (dir : System.FilePath) : IO (List String) := do
  let path := dir / "flow-manifest.json"
  if !(← path.pathExists) then return []
  match Json.parse (← IO.FS.readFile path) with
  | .error _ => return []
  | .ok j =>
    let files := ((j.getObjValAs? (Array Json) "files").toOption.getD #[]).toList
    return files.filterMap (fun f => (f.getObjValAs? String "path").toOption)

/-- Writes `files` under `dir`. A file whose bytes are the same is left alone. A file the last manifest listed and
this package doesn't have is removed. A body file that is there is kept as it is, and none is ever removed. Nothing
else in the folder is touched. Gives how many were written, left unchanged, removed and kept. -/
def writeOut (dir : System.FilePath) (files : List File) : IO (Nat × Nat × Nat × Nat) := do
  let old ← listedIn dir
  let mut written := 0
  let mut unchanged := 0
  let mut removed := 0
  let mut kept := 0
  for f in files do
    if !safePath f.path then throw (IO.userError s!"won't write outside the folder: {f.path}")
    let path := dir / f.path
    if f.once && (← path.pathExists) then
      kept := kept + 1
      continue
    let same ← (do
      if ← path.pathExists then pure ((← IO.FS.readBinFile path) == f.content.toUTF8) else pure false)
    if same then unchanged := unchanged + 1
    else
      if let some parent := path.parent then IO.FS.createDirAll parent
      IO.FS.writeBinFile path f.content.toUTF8
      written := written + 1
  for p in old do
    if (⟨p, ""⟩ : File).once then
      if !files.any (·.path == p) && (← (dir / p).pathExists) then kept := kept + 1
      continue
    if safePath p && !files.any (·.path == p) && (← (dir / p).pathExists) then
      IO.FS.removeFile (dir / p)
      removed := removed + 1
  return (written, unchanged, removed, kept)

end Emit
