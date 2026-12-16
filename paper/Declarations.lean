import Lean

/-!
# Verify the sources cited in the manuscript

Traverse both the proof of (P) and the union of the cited declarations.
The manifest distinguishes actual dependencies of (P) from separately
proved statements about the model and the intermediate estimates.
-/
open Lean

private def failIO {α} (message : String) : IO α := throw <| IO.userError message

private def citations (table : System.FilePath) : IO (Std.HashSet String) := do
  let mut names : Std.HashSet String := {}
  for line in ← IO.FS.lines table do
    if line.isEmpty || line.startsWith "#" then continue
    let [label, _, _, references] := line.splitOn "\t"
      | failIO s!"Malformed manuscript entry {line}"
    if references == "-" then continue
    for printed in references.splitOn " " do
      if printed.isEmpty then failIO s!"Empty declaration name at {label}"
      names := names.insert printed
  unless names.contains "KS.Paper.theorem_P" do failIO "Missing paper theorem"
  return names

private def dependencies (env : Environment) (roots : Array Name) : IO NameSet := do
  let collect : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, state) := (collect.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      failIO s!"Unexpected axiom {ax}"
  let optional := #[`KSRefinement.Response, `KSRefinement.Tilt, `KSRefinement.RoundedResponse,
    `KSRefinement.ResponseTV, `KSRefinement.Interpolation, `KSRefinement.ResponseConvergence]
  for n in state.visited do
    unless (env.checked.get.find? n).isSome do failIO s!"Missing dependency {n}"
    if (env.getModuleIdxFor? n).any (fun i => optional.contains env.header.moduleNames[i]!) ||
        n == `KS.Model.response_trace_refinement ||
        n == `KS.PhysicalParameters.response_trace_refinement then
      failIO s!"Unexpected dependency on Section 11 at {n}"
  return state.visited

def main (args : List String) : IO Unit := do
  let (path, table) ← match args with
    | [path] => pure (path, "paper/statements.tsv")
    | [path, table] => pure (path, table)
    | _ => failIO "Supply the manifest path and optionally the manuscript table"
  let requested ← citations table
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `KSRefinement }] {}
  let mut entries : Array (Name × String × Name) := #[]
  let mut roots := #[]
  let mut missing := requested
  for moduleName in env.header.moduleNames, md in env.header.moduleData do
    unless (`KSRefinement).isPrefixOf moduleName do continue
    for c in md.constants do
      if c.isUnsafe || c.isPartial || c.name.isInternal || c.name.isAnonymous then continue
      if c.isAxiom then failIO s!"Unexpected project axiom {c.name}"
      unless (env.getModuleIdxFor? c.name).any (fun i => env.header.moduleNames[i]! == moduleName) do
        continue
      unless (env.checked.get.find? c.name).any (fun t =>
          t.type == c.type && t.levelParams == c.levelParams && t.isTheorem == c.isTheorem &&
          t.value? true == c.value? true) do
        failIO s!"Missing or changed {c.name}"
      let kind := if c.isTheorem then "theorem" else "other"
      entries := entries.push (moduleName, kind, c.name)
      if requested.contains c.name.toString then
        unless missing.contains c.name.toString do failIO s!"Ambiguous citation {c.name}"
        missing := missing.erase c.name.toString
        roots := roots.push c.name
  unless missing.isEmpty do failIO s!"Missing Lean declarations {missing.toList}"
  let used ← dependencies env #[`KS.Paper.theorem_P]
  let _ ← dependencies env roots
  let count := (roots.filter used.contains).size
  IO.println s!"Checked {roots.size} citations independently of Section 11. {count} occur in the dependency closure of (P)."
  IO.FS.withFile path .write fun out => do
    for (m, kind, n) in entries do
      let role := if used.contains n then "P" else if requested.contains n.toString then "separate" else "-"
      out.putStrLn s!"{m}\t{kind}\t{n}\t{role}"
