import Lean
import LeanExport.Parse

/-!
# Replay an NDJSON export in a new Lean 4.36 kernel

Init.Core supplies reference statements for the three allowed axioms only.
It is never used to initialize the kernel that checks the export.
-/
open Lean

private def failIO {α} (s : String) : IO α := throw <| IO.userError s

private def checkManifest (path : String) (cs : Std.HashMap Name ConstantInfo) :
    IO Unit := do
  let mut table : Std.HashMap String Name := {}
  for (n, _) in cs do
    if table.contains n.toString then failIO s!"Ambiguous printed name {n}"
    table := table.insert n.toString n
  let mut seen : NameSet := {}
  let mut proofs := 0
  for line in ← IO.FS.lines path do
    let [mod, kind, printed, _] := line.splitOn "\t"
      | failIO s!"Malformed line {line}"
    unless mod.startsWith "KSRefinement." && (kind == "theorem" || kind == "other") do
      failIO s!"Bad module or declaration kind at {printed}"
    let some n := table[printed]? | failIO s!"Project declaration absent from export {printed}"
    if seen.contains n then failIO s!"Duplicate manifest name {n}"
    if cs[n]!.isTheorem != (kind == "theorem") then failIO s!"Wrong declaration kind {n}"
    seen := seen.insert n
    if kind == "theorem" then proofs := proofs + 1
  if proofs == 0 then failIO "Empty project theorem list"
  IO.println s!"Located {seen.size} project entries including {proofs} theorem entries."

def main (args : List String) : IO Unit := do
  let manifest :: targets := args | failIO "Supply a manifest (or -) and theorem names"
  if targets.isEmpty then failIO "Supply at least one theorem name"
  initSearchPath (← findSysroot)
  let reference ← importModules #[{ module := `Init.Core }] {}
  let contents ← LeanExport.parseStream (← IO.getStdin)
  let cs := contents.constMap
  let allowed := [`propext,`Classical.choice,`Quot.sound]
  let mut axioms := #[]
  let mut proofs := 0
  for (name, ci) in cs do
    if name != ci.name || ci.isUnsafe || ci.isPartial then
      failIO s!"Unexpected declaration {name}"
    if ci.isTheorem then proofs := proofs + 1
    if ci.isAxiom then
      unless allowed.contains name do failIO s!"Unexpected axiom {name}"
      let some std := reference.find? name | failIO s!"No reference axiom {name}"
      unless std.isAxiom && std.type == ci.type && std.levelParams == ci.levelParams do
        failIO s!"Unexpected axiom type at {name}"
      axioms := axioms.push name
  unless cs.size == contents.constOrder.size do failIO "Duplicate name"
  if manifest != "-" then
    checkManifest manifest cs
    unless axioms.size == allowed.length do failIO "Unexpected axiom count"
  IO.println s!"Parsed {cs.size} declarations including {proofs} theorems. Axioms {axioms}."
  (← IO.getStdout).flush
  let starting := (← mkEmptyEnvironment 0).toKernelEnv
  -- As in leanchecker, adding Quot creates its other three primitives.
  let extra := [`Quot.mk, `Quot.lift, `Quot.ind]
  let env ← starting.replay (extra.foldl (init := cs) (·.erase ·))
  for (name, ci) in cs do
    let some checked := env.find? name | failIO s!"Missing {name}"
    unless ci.type == checked.type && ci.levelParams == checked.levelParams &&
        ci.value? true == checked.value? true do
      failIO s!"Changed declaration at {name}"
    if ci matches .quotInfo _ then
      unless ci == checked do failIO s!"Changed quotient primitive {name}"
  for arg in targets do
    unless (env.find? arg.toName).any (·.isTheorem) do
      failIO s!"Missing checked theorem {arg}"
    IO.println s!"Checked {arg}"
  IO.println s!"Lean {versionString} replayed {cs.size} declarations from the empty kernel environment."
