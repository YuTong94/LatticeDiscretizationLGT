import ProofDependencies

/-!
# Verify the sources cited in the manuscript

Traverse the proofs of (P) and (RT) separately, then the union of the
cited declarations. Record which main results use each citation.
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
  unless names.contains "KS.RealTime.theorem_real_time" do failIO "Missing real-time theorem"
  return names

private def dependencies (env : Environment) (roots : Array Name) : IO NameSet := do
  let (visited, axioms) ← IO.ofExcept (proofDependencies env roots)
  for ax in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      failIO s!"Unexpected axiom {ax}"
  let optional := #[`KSRefinement.Response, `KSRefinement.Tilt, `KSRefinement.RoundedResponse,
    `KSRefinement.ResponseTV, `KSRefinement.Interpolation, `KSRefinement.ResponseConvergence]
  for n in visited do
    if (env.getModuleIdxFor? n).any (fun i => optional.contains env.header.moduleNames[i]!) ||
        n == `KS.Model.response_trace_refinement ||
        n == `KS.PhysicalParameters.response_trace_refinement then
      failIO s!"Unexpected dependency on Section 11 at {n} (archived response argument)"
  return visited

/-- Syntactic result heads, ignoring assumptions. Follow the positive
wrappers that occur in the existence and iteration estimates in the paper.
This check cannot tell whether the arguments match the application. -/
private def resultHeads : Expr → List Name
  | .forallE _ _ b _ | .lam _ _ b _ | .letE _ _ _ b _ | .mdata _ b => resultHeads b
  | .app (.app (.const `And _) a) b => resultHeads a ++ resultHeads b
  | .app f a =>
    if f.isAppOf `Exists || f.isAppOf `Nonempty || f.isAppOf `KS.WithFailure then
      resultHeads a
    else f.getAppFn.constName?.toList
  | .const n _ => [n]
  | _ => []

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
  let mut seen : NameSet := {}
  let mut repeated : NameSet := {}
  for moduleName in env.header.moduleNames, md in env.header.moduleData do
    unless (`KSRefinement).isPrefixOf moduleName do continue
    for c in md.constants do
      if c.isUnsafe || c.isPartial || c.name.isInternal || c.name.isAnonymous then continue
      if c.isAxiom then failIO s!"Unexpected project axiom {c.name}"
      let some t := env.toKernelEnv.find? c.name | failIO s!"Missing {c.name}"
      unless t.type == c.type && t.levelParams == c.levelParams && t.isTheorem == c.isTheorem do
        failIO s!"Changed declaration {c.name}"
      -- A generated equation lemma can occur in several modules. Select
      -- the copy whose proof the imported kernel environment retained.
      if seen.contains c.name || t.value? true != c.value? true then
        unless c.isTheorem do failIO s!"Changed or repeated definition {c.name}"
        repeated := repeated.insert c.name
        continue
      seen := seen.insert c.name
      let kind := if c.isTheorem then "theorem" else "other"
      entries := entries.push (moduleName, kind, c.name)
      if requested.contains c.name.toString then
        unless missing.contains c.name.toString do failIO s!"Ambiguous citation {c.name}"
        missing := missing.erase c.name.toString
        roots := roots.push c.name
  for n in repeated do
    unless seen.contains n do failIO s!"Missing imported proof {n}"
  unless missing.isEmpty do failIO s!"Missing Lean declarations {missing.toList}"
  let equal ← dependencies env #[`KS.Paper.theorem_P]
  let real ← dependencies env #[`KS.RealTime.theorem_real_time]
  let _ ← dependencies env roots
  IO.println s!"Checked {roots.size} citations independently of the archived response argument."
  IO.println s!"Cited dependencies of (P): {(roots.filter equal.contains).size}, of (RT): {(roots.filter real.contains).size}."
  IO.FS.withFile path .write fun out => do
    for (m, kind, n) in entries do
      let role := match equal.contains n, real.contains n with
        | true, true => "both"
        | true, false => "P"
        | false, true => "RT"
        | false, false => if requested.contains n.toString then "separate" else "-"
      let field := (env.getProjectionStructureName? n).map toString |>.getD "-"
      let mut results := "-"
      if field == "-" && kind == "theorem" && requested.contains n.toString then
        let some entry := env.toKernelEnv.find? n | failIO s!"Unknown declaration {n}"
        let heads := (resultHeads entry.type).filter (fun key => (`KS).isPrefixOf key)
        unless heads.isEmpty do results := String.intercalate " " (heads.eraseDups.map toString)
      let loc := (declRangeExt.find? env n).map (·.selectionRange)
      if requested.contains n.toString then
        unless loc.any (fun r => r.pos.line == r.endPos.line && r.pos.column < r.endPos.column) do
          failIO s!"No source identifier for {n}"
      let r := loc.getD default
      out.putStrLn s!"{m}\t{kind}\t{n}\t{role}\t{field}\t{r.pos.line}\t{r.pos.column}\t{r.endPos.column}\t{results}"
