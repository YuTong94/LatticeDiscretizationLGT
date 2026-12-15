import Lean

/-!
# Replay the compiled project proofs with the Lean kernel

Run with `lake env lean --run KernelReplay.lean` after `lake build`.
The initial environment contains only external dependencies. The
project modules are read in dependency order. Each one's declarations
are checked by Lean.Environment.replay before proceeding to the next.
-/

open Lean

private def kernelBase (all : ImportState) : IO Environment := do
  let mut base : ImportState := {}
  let mut deps : Array Import := #[]
  for name in all.moduleNames, md in all.moduleData, region in all.regions do
    unless (`KSRefinement).isPrefixOf name do
      base := { moduleNameSet := base.moduleNameSet.insert name
                moduleNames := base.moduleNames.push name
                moduleData := base.moduleData.push md
                regions := base.regions.push region }
      deps := deps.push { module := name }
  finalizeImport base deps {} 0 false false

/-- Multiple modules can generate the same equation lemma. Check that
their statements agree and submit the repeated proof under a fresh name. -/
private def freshCopy (old new : ConstantInfo) (index : Nat) : IO ConstantInfo := do
  let (.thmInfo a, .thmInfo b) := (old, new)
    | throw <| IO.userError s!"Unexpected duplicate declaration {new.name}"
  unless a.type == b.type && a.levelParams == b.levelParams do
    throw <| IO.userError s!"Inconsistent theorem types at {new.name}"
  return .thmInfo { b with name := .num `KSReplay.duplicate index }

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_,all) ← (importModulesCore #[{ module := `KSRefinement }]).run
  let mut env ← kernelBase all
  let mut count := 0
  let mut theoremCount := 0
  let mut modules := 0
  let mut duplicates := 0
  let mut generated := 0
  let mut runtime := 0
  for name in all.moduleNames, md in all.moduleData do
    unless (`KSRefinement).isPrefixOf name do continue
    if name == `KSRefinement then
      unless md.constants.isEmpty do throw <| IO.userError "Expected an import-only root"
      continue
    -- Reset per-module elaborator state while retaining the checked kernel environment.
    env := Environment.ofKernelEnv env.toKernelEnv
    let mut constants : Std.HashMap Name ConstantInfo := {}
    for c in md.constants do
      if c.isUnsafe then
        runtime := runtime + 1
        continue
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw <| IO.userError s!"Unexpected partial declaration {c.name}"
        generated := generated + 1
        continue
      if c.isAxiom then throw <| IO.userError s!"Unexpected project axiom {c.name}"
      let c ← match env.toKernelEnv.find? c.name with
        | none => pure c
        | some old => do
          duplicates := duplicates + 1
          freshCopy old c duplicates
      if constants.contains c.name then
        throw <| IO.userError s!"Duplicate within {name} at {c.name}"
      constants := constants.insert c.name c
      if c.isTheorem then theoremCount := theoremCount + 1
      count := count + 1
    env ← env.replay constants
    for (n, _) in constants do
      unless (env.toKernelEnv.find? n).isSome do
        throw <| IO.userError s!"Missing checked declaration {n}"
    modules := modules + 1
    if modules % 100 == 0 then
      IO.println s!"Replayed {modules} modules through {name}"
      (← IO.getStdout).flush
  unless (env.toKernelEnv.find? `KS.PhysicalParameters.theorem_P).any (·.isTheorem) do
    throw <| IO.userError "Main theorem missing from replay"
  IO.println s!"Replayed {count} declarations including {theoremCount} theorem entries in {modules} modules."
  IO.println s!"Rechecked {duplicates} repeated proofs. Excluded {generated} generated recursion helpers and {runtime} unsafe runtime entries."
