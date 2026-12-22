import Lean

open Lean

/-- Traverse proof bodies as well as types. Lean's cached axiom lists alone
cannot tell us whether a particular intermediate theorem was used. -/
def proofDependencies (env : Environment) (roots : Array Name) :
    Except String (NameSet × NameSet) := do
  let kernel := env.toKernelEnv
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  let mut pending := roots
  while let some n := pending.back? do
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    let some c := kernel.find? n | throw s!"Missing dependency {n}"
    if c.isAxiom then axioms := axioms.insert n
    for dep in c.getUsedConstantsAsSet do
      unless visited.contains dep do pending := pending.push dep
  return (visited, axioms)
