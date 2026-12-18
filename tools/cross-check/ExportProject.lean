import LeanExport.Basic

/-!
# Export a dependency-closed set of declarations from the pinned build

The archive is for kernel checking, so all
theorem bodies must be present. Extra occurrences of automatically generated
theorems receive fresh names, just as they do in KernelReplay.lean.
-/
open Lean LeanExport

private def failIO {α} (s : String) : IO α := throw <| IO.userError s

private def freshTheorem (old new : ConstantInfo) (index : Nat) : IO Declaration := do
  let (.thmInfo a, .thmInfo b) := (old, new)
    | failIO s!"Unexpected duplicate declaration {new.name}"
  unless a.type == b.type && a.levelParams == b.levelParams do
    failIO s!"Inconsistent theorem types at {new.name}"
  return .thmDecl { b with name := .num `KSReplay.duplicate index }

private def projectRoots (env : Environment) (manifest : IO.FS.Handle) :
    IO (Environment × List Name) := do
  let mut k := env.toKernelEnv
  let mut roots := #[]
  let mut seen : NameSet := {}
  let mut renamed : NameSet := {}
  let mut duplicates := 0
  let mut proofs := 0
  let mut helpers := 0
  let mut runtime := 0
  let mut modules := 0
  for h : i in [:env.header.moduleNames.size] do
    let name := env.header.moduleNames[i]
    unless (`KSRefinement).isPrefixOf name do continue
    let md := env.header.moduleData[i]!
    if name == `KSRefinement then
      unless md.constants.isEmpty do failIO "Expected an import-only root"
      continue
    modules := modules + 1
    for c in md.constants do
      if c.isUnsafe then
        runtime := runtime + 1
        continue
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          failIO s!"Unexpected partial declaration {c.name}"
        helpers := helpers + 1
        continue
      if c.isAxiom then failIO s!"Unexpected project axiom {c.name}"
      let some original := env.find? c.name | failIO s!"Missing imported {c.name}"
      let mut n := c.name
      -- The module index can point to a different copy of an equation
      -- theorem than the body retained by the imported environment.
      if seen.contains n || original.value? true != c.value? true then
        renamed := renamed.insert n
        duplicates := duplicates + 1
        let new ← freshTheorem original c duplicates
        match k.addDeclCore 0 0 new none with
        | .ok k' => k := k'
        | .error _ => failIO s!"Cannot check duplicate of {c.name}"
        n := .num `KSReplay.duplicate duplicates
      else
        unless original.name == n && original.type == c.type &&
            original.levelParams == c.levelParams && original.value? true == c.value? true do
          failIO s!"Changed declaration {n}"
      if seen.contains n then failIO s!"Duplicate export root {n}"
      seen := seen.insert n
      if c.isTheorem then proofs := proofs + 1
      roots := roots.push n
      let kind := if c.isTheorem then "theorem" else "other"
      manifest.putStrLn s!"{name}\t{kind}\t{n}\t{c.name}"
  for n in renamed do
    unless seen.contains n do failIO s!"Changed declaration {n}"
  if roots.isEmpty then failIO "Project roots missing"
  IO.eprintln s!"Exporting {roots.size} declarations including {proofs} theorem entries in {modules} modules."
  IO.eprintln s!"Renamed {duplicates} repeated proofs. Excluded {helpers} generated recursion helpers and {runtime} unsafe runtime entries."
  return (Environment.ofKernelEnv k, roots.toList)

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["all", path] =>
    let env ← importModules #[{ module := `KSRefinement }] {}
    let (env', roots) ← IO.FS.withFile path .write (projectRoots env)
    dumpEnv env' (some roots)
  | "roots" :: moduleName :: targets =>
    if targets.isEmpty then failIO "Supply at least one root"
    let env ← importModules #[{ module := moduleName.toName }] {}
    for t in targets do
      unless (env.find? t.toName).any (·.isTheorem) do failIO s!"Missing theorem {t}"
    dumpEnv env (some (targets.map String.toName))
  | _ => failIO "Use all MANIFEST, or roots MODULE THEOREM..."
