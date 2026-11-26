import LeanExport.Basic

open Lean

private def nameParts : Name → List Json
  | .anonymous => []
  | .str parent part => nameParts parent ++ [toJson part]
  | .num parent part => nameParts parent ++ [toJson part]

private def decodeRoot (line : String) : Except String Name := do
  let parts ← (← Json.parse line).getArr?
  parts.foldlM (init := Name.anonymous) fun name part =>
    match part with
    | .str s => pure (.str name s)
    | _ => do return .num name (← part.getNat?)

def main (args : List String) : IO Unit := do
  let [modulesFile, rootsFile, inventoryFile] := args
    | throw <| IO.userError "expected module roster, additional roots, and declaration inventory"
  let readNames (path : String) : IO (List Name) := do
    let data ← IO.FS.readFile ⟨path⟩
    return (data.splitOn "\n").filterMap fun line =>
      let spelling := line.trimAscii.toString
      if spelling.isEmpty then none else some spelling.toName
  let modules ← readNames modulesFile
  let data ← IO.FS.readFile ⟨rootsFile⟩
  let rootLines := (data.splitOn "\n").filter (fun line => !line.trimAscii.isEmpty)
  let extraRoots ← IO.ofExcept (rootLines.mapM decodeRoot)
  if modules.isEmpty then
    throw <| IO.userError "empty project module roster"
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun mod => { module := mod }) {} 0
  let owners := env.allImportedModuleNames
  let projectModules := Std.HashSet.ofList modules
  for mod in modules do
    unless owners.contains mod do
      throw <| IO.userError s!"missing project module {mod}"
  let mut totalRoots := #[]
  let mut rows := #[]
  for (name, info) in env.constants do
    if let some idx := env.getModuleIdxFor? name then
      let mod := owners[idx.toNat]!
      if projectModules.contains mod then
        rows := rows.push (name, mod, info.isUnsafe, info.isPartial)
        unless info.isUnsafe || info.isPartial do
          totalRoots := totalRoots.push name
  for name in extraRoots do
    let some info := env.find? name
      | throw <| IO.userError s!"missing required declaration {name}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"unsafe or partial required declaration {name}"
  IO.FS.withFile ⟨inventoryFile⟩ .write fun handle => do
    for (name, mod, unsafeDecl, partialDecl) in rows.qsort (fun a b => Name.lt a.1 b.1) do
      handle.putStrLn <| Json.compress <| Json.mkObj [
        ("module", toJson mod.toString),
        ("name", toJson name.toString),
        ("parts", toJson (nameParts name)),
        ("unsafe", toJson unsafeDecl),
        ("partial", toJson partialDecl)
      ]
  -- All transitively required declarations are still dumped by the toolchain.
  LeanExport.dumpEnv env (some (extraRoots ++ (totalRoots.qsort Name.lt).toList))
