import KSRefinement.PatchFrame
import KSRefinement.PatchRows

/-!
# Uniform gap above a fixed side-count threshold

The window radius is chosen from the pure-gauge gap and the forward
rows. Then the local comparison sets the patch radius, and only then
do we choose the curvature tolerance.
-/
noncomputable section
namespace KS.Flat
open Decay Axial Block Grid
open scoped Matrix Classical

variable {S : Schedule} {N T : ℕ} [NeZero N] [NeZero T]

def unposition (z : Center N T) : Point N T := (z.first,z.second,z.third)

omit [NeZero N] [NeZero T] in
theorem position_unposition (z : Center N T) : position (unposition z) = z := rfl

theorem large_penalty (A : Interaction S) (hA : A.Regular) (k : ℕ) :
    ∃ (w e d : ℝ) (K : ℕ), 0 < w ∧ 0 < e ∧ 0 < d ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], K < N → K < T →
      ∀ B, Repeats N T B → Axial.Regular d B → ∀ m,
        Gap e (penalty N T k A m B w) := by
  obtain ⟨w,b,hw,hb,hg⟩ := pure_penalty A hA k
  obtain ⟨r,θ,C,hr,hθ,hC,h⟩ := penalty_rows A hA k hw.le
  obtain ⟨M,_,scale⟩ := choose_budget hb hθ (show 0 < C+1 by positivity) 0
  obtain ⟨R,u,hR,hu,hl⟩ := penalty_patch A hA k hw scale.radius
    (by positivity : 0 < b/4)
  obtain ⟨K,hK⟩ := exists_nat_gt R
  let d := min r (u/(1+2*K))
  have hd : 0 < d := by unfold d; positivity
  have he : d*(1+2*K) ≤ u := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have he' : 2*K*d ≤ u := by linarith only [he,hd]
  have hdu : d ≤ u := by linarith only [he,show 0 ≤ 2*K*d by positivity]
  refine ⟨w,b/2,d,2*(K+1),hw,half_pos hb,hd,?_⟩
  intro N T _ _ hN hT B hp hB m
  letI := fineMetric N T k
  let g (z : Center N T) := patchFrame (unposition z) B
  let F (z : Center N T) := penalty N T k A m (Axial.gauge (g z) 1) w
  have hs := penalty_symm N T k A hA m B w
  have ht (z : Center N T) := penalty_symm N T k A hA m (Axial.gauge (g z) 1) w
  have hv (z : Center N T) : NearAt z R u B (Axial.gauge (g z) 1) :=
    patch_near hp hB hd.le hN hT hK.le he' (unposition z)
  have heM : Rows θ (C+1) (penalty N T k A m B w) :=
    (h N T B (hB.weaken (min_le_left ..)) m).mono (le_add_of_nonneg_right zero_le_one)
  refine relative_ball_half_gap hθ (by norm_num : (0:ℝ) ≤ 64) scale.radius
    (fun i j => congrFun (congrFun hs j) i) heM (finePos N T k) (fun _ _ => le_rfl)
    (torus_doubling M) F (fun z => hg N T m (g z) (patch_period _ _))
    (fun z i j => congrFun (congrFun (ht z) j) i) ?_ le_rfl scale.ims
  intro z
  exact hl N T B _ (hB.weaken hdu) ((identity_flat.gauge (g z)).weaken hu.le) z (hv z) m

end KS.Flat
