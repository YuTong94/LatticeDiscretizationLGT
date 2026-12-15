import Lean

/-!
# Look up manuscript references in the compiled library

Run after the pinned build. The manifest contains ordinary named project
declarations. The separate kernel replay also checks generated and
repeated proofs that are not suitable for citations.
-/
open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "Supply the manifest path"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `KSRefinement }] {}
  IO.FS.withFile path .write fun out => do
    for moduleName in env.header.moduleNames, md in env.header.moduleData do
      unless (`KSRefinement).isPrefixOf moduleName do continue
      for c in md.constants do
        if c.isUnsafe || c.isPartial || c.name.isInternal || c.name.isAnonymous then continue
        if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {c.name}"
        unless env.getModuleIdxFor? c.name |>.any (fun i => env.header.moduleNames[i]! == moduleName) do
          continue
        unless (env.find? c.name).any (fun t => t.type == c.type) do
          throw <| IO.userError s!"Missing or changed {c.name}"
        let kind := if c.isTheorem then "theorem" else "other"
        out.putStrLn s!"{moduleName}\t{kind}\t{c.name}\t{c.name}"
