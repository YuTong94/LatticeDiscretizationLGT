import Lean
import LeanExport.Parse

/-!
# Compare an entire proof export with the pinned kernel environment

All project roots, including repeated proof entries, are enumerated from
the original modules. The imported dependencies in the export are also
matched against their original kernel declarations. No exported proof is
assumed to be the one constructed by the project merely because it checks.
-/
open Lean

private def failIO {α} (s : String) : IO α := throw <| IO.userError s

-- The JSON exporter drops expression metadata and the let optimisation flag.
-- Keep de Bruijn indices, universe levels, projections, types and values.
private partial def strip (e : Expr) : StateM (Std.HashMap ExprStructEq Expr) Expr := do
  if let some out := (← get)[(⟨e⟩ : ExprStructEq)]? then return out
  let out ← match e with
    | .mdata _ a => strip a
    | .app f a => pure <| .app (← strip f) (← strip a)
    | .forallE n d b bi => pure <| .forallE n (← strip d) (← strip b) bi
    | .lam n d b bi => pure <| .lam n (← strip d) (← strip b) bi
    | .letE n d v b _ => pure <| .letE n (← strip d) (← strip v) (← strip b) false
    | .proj n i a => pure <| .proj n i (← strip a)
    | a => pure a
  modify fun s => s.insert ⟨e⟩ out
  return out

private def clean (e : Expr) : Expr := (strip e).run' {}

private def canonical : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with type := clean d.type, value := clean d.value }
  | .thmInfo d => .thmInfo { d with type := clean d.type, value := clean d.value }
  | .opaqueInfo d => .opaqueInfo { d with type := clean d.type, value := clean d.value }
  | .axiomInfo d => .axiomInfo { d with type := clean d.type }
  | .quotInfo d => .quotInfo { d with type := clean d.type }
  | .inductInfo d => .inductInfo { d with type := clean d.type }
  | .ctorInfo d => .ctorInfo { d with type := clean d.type }
  | .recInfo d => .recInfo { d with
      type := clean d.type
      rules := d.rules.map fun r => { r with rhs := clean r.rhs } }

-- BEq for Expr is alpha equivalence, ignoring binder names and binder
-- annotations. In particular this does not perform definitional reduction.
deriving instance BEq for Lean.QuotKind, Lean.QuotVal, Lean.InductiveVal, Lean.ConstantInfo

private def same (source parsed : ConstantInfo) : Bool :=
  source == parsed || canonical source == parsed

private def compareEntry (source parsed : ConstantInfo) : IO Unit := do
  if source.isPartial || source.isUnsafe || parsed.isPartial || parsed.isUnsafe then
    failIO s!"Unexpected unsafe or partial entry at {source.name}"
  unless same source parsed do
    let expected := canonical source
    if expected.type != parsed.type then failIO s!"Changed type at {source.name}"
    if expected.value? true != parsed.value? true then failIO s!"Changed body at {source.name}"
    failIO s!"Changed declaration data at {source.name}"

private def project (env : Environment) (cs : Std.HashMap Name ConstantInfo) : IO NameSet := do
  let mut seen : NameSet := {}
  let mut renamed : NameSet := {}
  let mut duplicates := 0
  for h : i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless (`KSRefinement).isPrefixOf m do continue
    for c in env.header.moduleData[i]!.constants do
      if c.isUnsafe then continue
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do failIO s!"Unexpected partial entry {c.name}"
        continue
      if c.isAxiom then failIO s!"Unexpected project axiom {c.name}"
      let mut src := c
      let some original := env.find? c.name | failIO s!"Missing imported {c.name}"
      if seen.contains c.name || original.value? true != c.value? true then
        renamed := renamed.insert c.name
        let .thmInfo thm := c | failIO s!"Unexpected duplicate {c.name}"
        duplicates := duplicates + 1
        src := .thmInfo { thm with name := .num `KSReplay.duplicate duplicates }
      if seen.contains src.name then failIO s!"Duplicate root {src.name}"
      let some out := cs[src.name]? | failIO s!"Missing project declaration {src.name}"
      compareEntry src out
      seen := seen.insert src.name
  for n in renamed do
    unless seen.contains n do failIO s!"Changed declaration {n}"
  unless seen.contains `KS.Paper.theorem_P do failIO "Missing paper theorem"
  IO.println s!"Matched {seen.size} project declarations, including {duplicates} repeated proofs."
  return seen

def main (args : List String) : IO Unit := do
  let (root, single) ← match args with
    | ["project"] => pure (`KSRefinement, none)
    | ["root", m, n] => pure (m.toName, some n.toName)
    | _ => failIO "Use project or root MODULE THEOREM"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {}
  let data ← LeanExport.parseStream (← IO.getStdin)
  let cs := data.constMap
  unless cs.size == data.constOrder.size do failIO "Duplicate exported declaration"
  let done ← match single with
    | none => project env cs
    | some n => do
      unless cs[n]?.any (·.isTheorem) do failIO s!"Missing theorem {n}"
      pure ({} : NameSet)
  let mut proofs := 0
  for (n, c) in cs do
    if c.isTheorem then proofs := proofs + 1
    for dep in c.getUsedConstantsAsSet do
      unless cs.contains dep do failIO s!"Missing dependency {dep} of {n}"
    if let .recInfo recursor := c then
      for rule in recursor.rules do
        for dep in rule.rhs.getUsedConstants do
          unless cs.contains dep do failIO s!"Missing dependency {dep} in a rule of {n}"
    if done.contains n then continue
    let some source := env.checked.get.find? n | failIO s!"Unknown dependency {n}"
    compareEntry source c
  IO.println s!"Matched {cs.size} declarations, including {proofs} theorems, against Lean {versionString}."
