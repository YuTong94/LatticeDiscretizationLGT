import KSRefinement.PartitionFloor

/-!
# Exact decomposition of the spacetime Wilson cost

The two temporal plaquettes are exactly the displacement measured
against the gauged next slice. This calculation also handles wrapping
plaquettes and the time seam.
-/

noncomputable section
namespace KS.Micro
open Wilson Energy Grid Torus Real Finset Axial

variable {N T : ℕ} [NeZero N] [NeZero T]

theorem time_cost (U : SpaceTime N T) (t : ZMod T) (x : Vertex N) (i : Fin 2) :
    cost (face (lift U) (site (t,x)) 0 i.succ) =
      localCost (U.1 t) (Wilson.gauge (U.2 t) (U.1 (t+1))) x i := by
  simp only [face,Grid.lift,← next_site,project_site,next_space,next_time,oriented_time,
    oriented_space]
  let u := U.1 t x i
  let v := Wilson.gauge (U.2 t) (U.1 (t+1)) x i
  change cost (v*u⁻¹) = cost (u⁻¹*v)
  rw [← cost_conj u (u⁻¹*v),← mul_assoc,mul_inv_cancel,one_mul]

theorem space_cost (U : SpaceTime N T) (t : ZMod T) (x : Vertex N) :
    cost (face (lift U) (site (t,x)) 1 2) = cost (square x (U.1 t)) := by
  change cost (face _ _ (0:Fin 2).succ (1:Fin 2).succ) = _
  simp only [face,Grid.lift,← next_site,project_site,next_space,oriented_space,square_eq]

theorem W_eq (U : SpaceTime N T) :
    W U = ∑ t : ZMod T, (energy (U.1 t) +
      shiftCost (U.1 t) (Wilson.gauge (U.2 t) (U.1 (t+1)))) := by
  rw [W,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro t _
  simp only [siteCost,space_cost]
  simp only [show (1:Fin 3) = (0:Fin 2).succ from rfl,
    show (2:Fin 3) = (1:Fin 2).succ from rfl,time_cost,sum_add_distrib]
  rw [shift_eq,add_comm]
  rfl

theorem weighted_slab {D r : ℝ} {K : SlabKernel N} (hp : ∀ U V, 0 < K U V)
    (hs : ∀ U V, exp (r * (energy U + shiftCost U V)) * K U V ≤ exp (fee D N))
    (U : SpaceTime N T) :
    exp (r * W U) * slabWeight K U ≤ exp (T * fee D N) := by
  rw [W_eq,Finset.mul_sum,Real.exp_sum,slabWeight,← prod_mul_distrib]
  refine (prod_le_prod₀ (fun _ _ => mul_nonneg (exp_pos _).le (hp _ _).le)
    (fun _ _ => hs _ _)).trans_eq ?_
  rw [prod_const,card_univ,ZMod.card,Real.exp_natCast_mul]

end KS.Micro
