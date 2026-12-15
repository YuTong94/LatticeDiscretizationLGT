import KSRefinement.PaperFrame
import KSRefinement.WilsonPhysicalTime
import KSRefinement.PhysicalExistence

/-!
# The actual Wilson trajectories in Pauli coordinates

The derivative is taken before evaluating a Wilson loop. It acts on a
single link, holding every other link of the same configuration fixed.
-/
noncomputable section
namespace KS.Paper
open Wilson
open scoped RealInnerProductSpace
variable {n : ℕ} [NeZero n]

def costD (e : Energy.Link n) (j : Fin 3) (U : Config n) : ℝ :=
  deriv (fun t => Energy.energy (rotate e j t U)) 0

theorem cost_hasDerivAt (e : Energy.Link n) (j : Fin 3) (U : Config n) :
    HasDerivAt (fun t => Energy.energy (rotate e j t U))
      (4 * ⟪Energy.gradient U e, generator j * Energy.embed U e⟫) 0 := by
  have hz : rotate e j 0 U = U := by
    change Hamiltonian.turn e j.rev (-0) U = U
    rw [neg_zero,Hamiltonian.turn_zero]
  have hd := (Energy.differentiable_ambientEnergy (n := n) (Energy.embed (rotate e j 0 U)))
    |>.hasFDerivAt.comp_hasDerivAt 0 (rotate_deriv e j U)
  rw [hz,Energy.gradient_pairing _ _ (direction_tangent _ _ _),Energy.casimir,PiLp.inner_apply] at hd
  have he : ∑ d, ⟪Energy.gradient U d,direction e j U d⟫ =
      ⟪Energy.gradient U e,generator j * Energy.embed U e⟫ := by
    rw [Finset.sum_eq_single e]
    · simp [direction]
    · intro d _ h
      simp [direction,h]
    · simp
  rw [he] at hd
  simpa only [Function.comp_def,Energy.ambientEnergy_embed] using hd

theorem gradient (U : Config n) (e : Energy.Link n) :
    Energy.gradient U e =
      ∑ j, costD e j U • (generator j * Energy.embed U e) := by
  simp only [costD,(cost_hasDerivAt e _ U).deriv]
  exact frame (U e.1 e.2) (Energy.gradient U e) (Energy.gradient_tangent U e)

/-- The actual trajectory used by the operator insertions. -/
theorem flow (p : PhysicalParameters n) (l : ℕ) (U : Config (n*2^l)) (s : ℝ) (hs : 0 ≤ s)
    (x : Vertex (n*2^l)) (i : Fin 2) :
    let a := p.a₀ / 2^l
    let V := fun t => p.model.flow l t U
    HasDerivWithinAt (fun t => (V t x i : Q))
      ((-(4/a^2)) • ∑ j, costD (x,i) j (V s) • (generator j * (V s x i : Q))) (Set.Ici 0) s := by
  intro a V
  have h := (WilsonHeat.flow_solves p.model l).ode U s hs
  have hc := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Energy.Link (n*2^l) => Q) (x,i)).hasFDerivAt
    |>.comp_hasDerivWithinAt s h
  change HasDerivWithinAt (fun t => (V t x i : Q))
    ((-(4/a^2)) • Energy.gradient (V s) (x,i)) (Set.Ici 0) s at hc
  rw [gradient] at hc
  exact hc

end KS.Paper
