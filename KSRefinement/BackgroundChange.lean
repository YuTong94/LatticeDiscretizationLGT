import KSRefinement.ClippedLinks
import KSRefinement.PeriodicDomain

/-!
# Uniform curvature variation in the free exponential coordinates

A uniform scalar link Lipschitz constant suffices. Each plaquette has
four factors even when a period identifies some of the participating links.
-/
noncomputable section
namespace KS.Flat
open Axial Wilson Smooth Metric Cover
open scoped Classical

variable {N T k : ℕ} [NeZero N] [NeZero T]
  {x y : Source N T k → ℝ} {B : Links} {δ r b : ℝ}

def linkRate := (controlled 1).choose

theorem linkRate_pos : 0 < linkRate := zero_lt_one.trans_le (controlled 1).choose_spec.1

theorem clipped_change (B : Links) (x y : Source N T k → ℝ) (e : Edge) :
    gap (clipped N T k B y e * (clipped N T k B x e)⁻¹) ≤ linkRate*‖y-x‖ := by
  have hh : Smooth.Bound 1 (fun z => (clipped N T k B z e : Q)) 1 linkRate :=
    (controlled 1).choose_spec.2 N T k B e
  rw [gap_ratio]
  refine (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun z => (clipped N T k B z e : Q)) (fun z _ =>
      hh.smooth.differentiable (by simp) z) ?_ (Set.mem_univ x) (Set.mem_univ y)
  intro z _
  refine ContinuousLinearMap.opNorm_le_bound _ linkRate_pos.le fun v => ?_
  have he := (iteratedFDeriv ℝ 1 (fun w => (clipped N T k B w e : Q)) z).le_opNorm
    (fun _ => v)
  simp only [iteratedFDeriv_one_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    pow_one] at he
  have ht := hh.estimate 1 le_rfl z
  rw [pow_one,one_mul] at ht
  exact he.trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

theorem background_change (hx : ‖x‖ < 1/3) (hy : ‖y‖ < 1/3)
    (hb : Axial.Regular δ (background N T k B x)) :
    Axial.Regular (4*(linkRate*‖y-x‖)+δ) (background N T k B y) := by
  refine perturb hb fun e => ?_
  rw [← clipped_inside B hx,← clipped_inside B hy]
  exact clipped_change B x y e

theorem strict_of_regular {U : Links} (hu : Axial.Regular r U)
    (hb : r^2 < 2*b) : U ∈ Tile.good b := by
  intro z i j
  have he := (pow_le_pow_left₀ (show 0 ≤ gap (face U z i j) from norm_nonneg _)
    (hu z i j) 2).trans_lt hb
  rw [gap_sq] at he
  linarith

end KS.Flat
