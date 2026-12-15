import KSRefinement.TaperCurl

/-!
# Periodic tree gauge and a cutoff on a large torus
-/
noncomputable section
namespace KS
open Axial Cube Cover Grid Wilson
open scoped Classical

theorem Grid.Repeats.gauge {N T : ℕ} {U : Links} (h : Repeats N T U)
    {g : Frame} (hg : Period N T g) : Repeats N T (Axial.gauge g U) := by
  intro x y he i
  simp only [Axial.gauge,h _ _ he,hg _ _ he,
    hg (step x i) (step y i) (by rw [project_step,he,project_step])]

theorem Grid.Period.inverse {N T : ℕ} {g : Frame} (hg : Period N T g) : Period N T g⁻¹ :=
  fun _ _ he => congrArg Inv.inv (hg _ _ he)

namespace Flat
variable {N T K : ℕ} [NeZero N] [NeZero T] {U : Links} {z : Center N T} {R δ : ℝ}

theorem gauge_distance (g : Frame) (U : Links) (e : Edge) :
    gap (Axial.gauge g⁻¹ U e) = gap (Axial.gauge g 1 e * (U e)⁻¹) := by
  rw [← gap_inv (Axial.gauge g⁻¹ U e),← gap_conj (g e.1)]
  simp only [Axial.gauge,Pi.inv_apply,Pi.one_apply]
  congr 1
  group

theorem tree_patch (hp : Repeats N T U) (hu : Axial.Regular δ U) (hd : 0 ≤ δ)
    (hN : 2*(4*K+1) < N) (hT : 2*(4*K+1) < T) (a : Point N T) :
    TreePatch (position a) K (8*K*δ) (Axial.gauge (patchFrame a U)⁻¹ U) := by
  have hh := patch_near (R := 4*(K:ℝ)) (u := 8*K*δ) hp hu hd hN hT
    (by push_cast; exact le_rfl) (by push_cast; exact le_of_eq (by ring)) a
  intro e he
  rw [gauge_distance]
  exact hh e he

structure CutoffPatch (z : Center N T) (R δ d : ℝ) (U V : Links) : Prop where
  repeats : Repeats N T V
  matchOn : MatchAt z R U V
  links : ∀ e, gap (V e) ≤ d
  regular : Axial.Regular d V
  input : ∀ f, |baseCurl (coarseAngles N T V) f| ≤ patchCurlCost*δ

theorem TreePatch.cutoff (h : TreePatch z R (8*R*δ) U) (hR : 1 ≤ R)
    (hδ : 0 ≤ δ) (hp : Repeats N T U) (hu : Axial.Regular δ U)
    (hw : 8*R*δ < Chart.width/4) (hc : coordCost*(8*R*δ) < logRadius)
    (hd : 4*Axial.logCost*(4*(8*R*δ))^2 ≤ δ) {d : ℝ} (he : 96*coordCost*R*δ ≤ d) :
    CutoffPatch z R δ d U (taper z R U) := by
  have hr := zero_lt_one.trans_le hR
  have hs := h.chord hr (by positivity)
  have hm : 4*(3*(coordCost*(8*R*δ))) ≤ d := (le_of_eq (by ring)).trans he
  refine ⟨taper_repeats hp z R,h.matching hr hw,fun e => (hs e).trans ?_,
    (chord_regular hs).weaken hm,h.linear_input hR hc hδ hd hp hu⟩
  have := coordCost_nonneg
  exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hm

end Flat
end KS
