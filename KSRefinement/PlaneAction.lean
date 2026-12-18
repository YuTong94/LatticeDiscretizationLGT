import KSRefinement.SlabEstimate
import KSRefinement.ZoneInversion

/-!
# Action of the universal-cover lift on a plane wave

This identifies the absolutely summable kernel with the inverse of
the actual saddle system at every real momentum.
-/

noncomputable section
namespace KS.Strip
open Fiber Real Finset
open Cover (Site Edge)

theorem sum_apply {ι κ : Type} [Fintype ι] (s : Finset κ) (f : κ → EuclideanSpace ℂ ι)
    (i : ι) : (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => ℂ) i) f s

theorem expand (v : Vector) : ∑ j, v j • axis j = v := by
  apply PiLp.ext
  intro i
  rw [Strip.sum_apply]
  simp [axis,PiLp.smul_apply]

theorem lift_linear (N : ℕ) (c : ℝ) (z : Point) (v : Vector) :
    lift N c z v = ∑ j, v j • lift N c z (axis j) := by
  let A : Vector →L[ℂ] Links N :=
    (ContinuousLinearMap.fst ℂ _ _).comp ((inverse N c z).comp (ContinuousLinearMap.inr ℂ _ _))
  change A v = ∑ j, v j • A (axis j)
  simp only [← map_smul,← map_sum,expand]

theorem reconstruct_linear (N : ℕ) (c : ℝ) (x : Site) (i : Dir) (v : Vector) (z : Point) :
    reconstruct N c x i v z = ∑ j, v j * reconstruct N c x i (axis j) z := by
  unfold reconstruct
  rw [lift_linear N c z v]
  simp only [Strip.sum_apply,PiLp.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end KS.Strip

namespace KS.Slab
open Fiber Strip Brillouin Cover Finset Real

variable {N : ℕ} {c : ℝ}

theorem physical_row (hc : 0 < c) (hN : 0 < N) (a : Edge) : Summable (physical N c a) := by
  have h := extend_sum hc hN (B := fun _ => 1) ⟨1,zero_le_one,fun _ => le_of_eq abs_one⟩ a
  simpa only [mul_one] using h.summable

theorem angles_row (hc : 0 < c) (hN : 0 < N) (a : Edge) : Summable (angles N c a) :=
  (physical_row hc hN a).div_const _

theorem transform (hc : 0 < c) (hN : 0 < N) (a : Edge) (j : Dir) :
    Transforms (fun y => (physical N c a (y,j):ℂ))
      (fun θ => reconstruct N c a.1 a.2 (axis j) (center θ)) := by
  refine inversion (reconstruct_regular hc hN _ _ _) ?_
    (fun n => physical_eq hN c a.1 a.2 (n,j))
  exact Complex.hasSum_ofReal.mpr ((physical_row hc hN a).comp_injective
    (i := fun y => (y,j)) (fun _ _ h => congrArg Prod.fst h)).hasSum |>.summable

theorem plane_action (hc : 0 < c) (hN : 0 < N) (a : Edge) (θ : Momentum) (v : Vector) :
    HasSum (fun b => (physical N c a b:ℂ) * (character (center θ) b.1 * v b.2))
      (reconstruct N c a.1 a.2 v (center θ)) := by
  let f (b : Edge) := (physical N c a b:ℂ) * (character (center θ) b.1 * v b.2)
  have hs : Summable f := by
    refine Summable.of_norm_bounded ((physical_row hc hN a).norm.mul_right ‖v‖) ?_
    intro b
    unfold f
    rw [norm_mul,Complex.norm_real,norm_mul,character_norm,one_mul]
    exact mul_le_mul_of_nonneg_left (component v _) (norm_nonneg _)
  have hh := (Equiv.prodComm Dir Site).hasSum_iff.mpr hs.hasSum
  have ht := hh.prod_fiberwise (g := fun j => v j * reconstruct N c a.1 a.2 (axis j) (center θ))
    (fun j => ((transform hc hN a j θ).mul_left (v j)).congr_fun (fun y => by
      change f (y,j) = v j * ((physical N c a (y,j):ℂ) * character (center θ) y)
      unfold f
      ring))
  have he := ht.tsum_eq
  rw [tsum_fintype] at he
  rw [reconstruct_linear,he]
  exact hs.hasSum

end KS.Slab
