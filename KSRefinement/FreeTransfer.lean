import KSRefinement.DensityTransfer
import KSRefinement.InteriorEnvelope

/-!
# Comparing the full gradient of the incoming fine interaction

The extensive sum is taken after separating the tails at each site.
The remaining exponential weights are summable on either torus.
-/
noncomputable section
namespace KS.Tile.Box
open Flat Cover Grid Axial ShellChart Decay Real Trial Block Smooth Finset Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R μ t D C L : ℝ} {B V : Links}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ} {v : Jets}

theorem free_grad_sum (hA : A.Regular) (m : ℕ) (ht : |t| ≤ 1)
    (B : Links) (hx : ‖x‖ < 1/3) (j : Source N T k) :
    gradVec (freeEnergy A m t B) x j =
      ∑ i, gradVec (clippedRoot N T k S.μ t (A.atRatio m) B i) x j := by
  obtain ⟨_,_,hv⟩ := A.initial hA
  obtain ⟨_,_,hc⟩ := root_decay S.positive 1
  let f := clippedRoot N T k S.μ t (A.atRatio m) B
  have he : freeEnergy A m t B =ᶠ[𝓝 x] fun v => ∑ i, f i v := by
    filter_upwards [continuous_id.norm.continuousAt.eventually (gt_mem_nhds hx)] with v h
    change ‖v‖ < 1/3 at h
    simp only [f,freeEnergy,rootedTotal,Function.comp_apply,clippedRoot,clipped_inside B h]
  have hs (i) (_ : i ∈ univ) : ContDiff ℝ (↑(1:ℕ)) (f i) := (hc N T k B (hv m) ht i).1
  have hh := congrArg (fun F => F (fun _ : Fin 1 => unit j)) (iterated_eq he 1)
  simp only [iteratedFDeriv_sum hs,sum_apply,ContinuousMultilinearMap.sum_apply,
    iteratedFDeriv_one_apply] at hh
  exact hh

theorem DensityBound.partial (ha : DensityBound μ C) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hv : ∀ d, ‖v d‖ ≤ D) (ht : |t| ≤ 1) (hc : 0 ≤ C) (hL : D*C ≤ L)
    (B : Links) (x : Source N T k → ℝ) (j : Source N T k) (i : SmallPoint N T k) :
    |gradVec (clippedRoot N T k μ t v B i) x j| ≤
      L*exp (-(μ/2/2)*dist (finePos N T k j) (rootPos N T k i)) := by
  exact ((ha N T k B hD hv ht i x).2.2 j).trans
    (mul_le_mul hL (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg))
      (exp_pos _).le ((mul_nonneg hD hc).trans hL))

theorem free_matched (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
      ∀ (B V : Links), Repeats N T B → Repeats M P V →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Fits N T R) (hy : Fits M P R),
      Agrees z y R B V → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ), ‖x‖ < 1/3 → ‖w‖ < 1/3 →
      Matches z y R x w →
      InteriorError (finePos N T k) (Flat.position z) R (S.μ/8) L
        (gradVec (freeEnergy A m t B) x -
          (fineMap k z y hz hy).mat *ᵥ gradVec (freeEnergy A m t V) w) := by
  have hμ := S.positive
  obtain ⟨D,hd,hv⟩ := A.initial hA
  obtain ⟨C,hc,h₁⟩ := density_bound hμ
  obtain ⟨H,hh,h₂⟩ := density_bound (half_pos hμ)
  obtain ⟨G,hg,h₃⟩ := root_growth k (by positivity : 0 < S.μ/8)
  let L := D*C+D*exp (S.μ/2)*H
  have hl : 0 ≤ L := by unfold L; positivity
  have hL : D*C ≤ L := le_add_of_nonneg_right (by positivity)
  refine ⟨L*G+L*G,by positivity,?_⟩
  intro N T M P _ _ _ _ B V hb hw z y R hz hy he m t ht x w hx hw' ha j
  let F := fineMap k z y hz hy
  let E := placeMap k z y hz hy
  have hf := h₁.partial hμ hd.le (hv m) ht hc hL B x j
  have hf' := h₁.partial hμ hd.le (hv m) ht hc hL V w (F.send j)
  rw [Pi.sub_apply,BoxMap.mulVec_apply,free_grad_sum hA m ht B hx]
  split
  next hj =>
    rw [free_grad_sum hA m ht V hw']
    refine E.decay_sum (by positivity) (by linarith) (C := S.μ/2) (by linarith) hl
      (h₃ N T) (h₃ M P) (F.radial_weight hj _) hf hf' ?_
    intro i hi
    refine (he.partial hz hy hb hw i hi hμ hd.le (hv m) ht h₁ h₂ ha j hj).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show D * (exp (S.μ/2) * exp (-(S.μ/2)*(R-dist (Flat.position z) (rootPos N T k i)))) * H =
        D * exp (S.μ/2) * H * exp (-(S.μ/2)*(R-dist (Flat.position z) (rootPos N T k i))) by ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (exp_pos _).le
  next hj =>
    rw [innerWeight,clearance_outside (le_of_not_ge hj),mul_zero,exp_zero,one_mul,sub_zero]
    exact (BoxMap.plain_sum (by linarith) hl (h₃ N T) hf).trans
      (le_add_of_nonneg_right (by positivity))


theorem free_transfer (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T M P, ∀ [NeZero N] [NeZero T] [NeZero M] [NeZero P],
      ∀ (B V : Links), Repeats N T B → Repeats M P V →
      ∀ (z : Point N T) (y : Point M P) (R : ℝ) (hz : Fits N T R) (hy : Fits M P R),
      Agrees z y R B V → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ (x : Source N T k → ℝ) (w : Source M P k → ℝ), ‖x‖ < 1/3 → ‖w‖ < 1/3 →
      ∀ {η L : ℝ}, 0 ≤ η → η ≤ S.μ/12 → 0 ≤ L →
      InteriorError (finePos N T k) (Flat.position z) R η L
        (x - (fineMap k z y hz hy).mat *ᵥ w) →
      InteriorError (finePos N T k) (Flat.position z) R η (C*(L+1))
        (gradVec (freeEnergy A m t B) x -
          (fineMap k z y hz hy).mat *ᵥ gradVec (freeEnergy A m t V) w) := by
  obtain ⟨C,hc,h₁⟩ := free_matched A hA k
  obtain ⟨D,_,hd,_,h₂⟩ := free_rows A hA k
  refine ⟨D+C,add_nonneg hd hc,?_⟩
  intro N T M P _ _ _ _ B V hb hv z y R hz hy he m t ht x w hx hw η L hη hμ hL hi
  let F := fineMap k z y hz hy
  have hw' := (F.mul_norm w).trans_lt hw
  have h₃ := h₁ N T M P B V hb hv z y R hz hy he m ht _ w hw' hw (matches_copy hz hy w)
  have hh := hi.map (convex_ball (0 : Source N T k → ℝ) (1/3))
    (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hw')
    (hessian (freeEnergy A m t B))
    (fun _ h => gradVec_derivative (freeEnergy_smooth A hA m 2 ht B
      (mem_ball_zero_iff.mp h)))
    (fun v h => (h₂ N T B m ht v v (mem_ball_zero_iff.mp h)
      (mem_ball_zero_iff.mp h)).1) hη hμ hL
  have hg := hh.add (h₃.weaken hη (by linarith [S.positive]) le_rfl le_rfl)
  rw [sub_add_sub_cancel] at hg
  exact hg.weaken hη le_rfl le_rfl (by nlinarith [mul_nonneg hc hL])

end KS.Tile.Box
