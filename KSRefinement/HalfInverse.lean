import KSRefinement.SelectedGraph
import KSRefinement.ParameterLinks
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Quantitative smoothness of a selected contraction

The derivative of the update in the unknown has norm at most one
half. The inverse of identity minus that derivative costs at most
two in every Banach space.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {x : E} {n : ℕ} {f : E → F} {g : E × F → F} {A B : ℝ}

theorem half_inverse {L : F →L[ℝ] F} (h : ‖L‖ ≤ 1/2) :
    ∃ T : F →L[ℝ] F, (∀ v, T (v-L v) = v) ∧ (∀ w, T w - L (T w) = w) ∧ ‖T‖ ≤ 2 := by
  let U := Units.oneSub L (h.trans_lt (by norm_num))
  have hl := U.inv_mul
  have hr := U.mul_inv
  let T : F →L[ℝ] F := ↑U⁻¹
  have he : (1-L)*T = 1 := hr
  have hf : T*(1-L) = 1 := hl
  have hg (w : F) : T w - L (T w) = w := DFunLike.congr_fun he w
  refine ⟨T,fun v => DFunLike.congr_fun hf v,hg,T.opNorm_le_bound (by norm_num) fun w => ?_⟩
  have hh := (L.le_opNorm (T w)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hi := norm_sub_norm_le (T w) (L (T w))
  rw [hg] at hi
  linarith

def defect (g : E × F → F) (p : E × F) := p.2 - g p

variable [CompleteSpace E]

theorem contract_bound (hg : AtBound (n+1) g (x,f x) A)
    (he : ∀ᶠ y in 𝓝 x, g (y,f y) = f y)
    (hs : ∀ᶠ z in 𝓝 (x,f x), g z = z.2 → f z.1 = z.2)
    (hl : ∀ᶠ v in 𝓝 (f x), ‖g (x,v) - g (x,f x)‖ ≤ (1/2:ℝ)*‖v-f x‖)
    (hx : ‖x‖ ≤ B) (hf : ‖f x‖ ≤ B) :
    AtBound (n+1) f x (implicitCost (max B 1 + A) B 2 (n+1)) := by
  let S := ContinuousLinearMap.inr ℝ E F
  let L := (fderiv ℝ g (x,f x)).comp S
  have hi : HasFDerivAt (fun v => (x,v)) S (f x) :=
    (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
  have hd := (hg.smooth.differentiableAt (by simp)).hasFDerivAt
  have hh : HasFDerivAt (fun v => g (x,v)) L (f x) := hd.comp _ hi
  obtain ⟨T,ht,hv,hT⟩ := half_inverse (hh.le_of_lip' (by norm_num) hl)
  have hp := (AtBound.identity (show ‖(x,f x)‖ ≤ B from norm_prod_le_iff.mpr ⟨hx,hf⟩) (n+1)).snd
  have hb : AtBound (n+1) (defect g) (x,f x) (max B 1 + A) := hp.sub hg
  have ha (v : F) : alongGraph (defect g) f x (0,v) = v - L v := by
    unfold alongGraph
    have hd' := (hasFDerivAt_snd (𝕜 := ℝ) (p := (x,f x))).sub hd
    rw [show fderiv ℝ (defect g) (x,f x) = _ from hd'.fderiv]
    rfl
  refine selected_bound hb ?_ (Or.inr ?_) (T := T) ?_ ?_ hT hx hf
  · filter_upwards [he] with y hy
    exact sub_eq_zero.mpr hy.symm
  · filter_upwards [hs] with y hy
    exact fun h => hy (sub_eq_zero.mp h).symm
  · intro v; rw [ha,ht]
  · intro w; rw [ha,hv]

end KS.Smooth
