import KSRefinement.TrackLocalLeft

/-!
# Spatial locality of the two transport integrals
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Filter Topology Set Real Finset Metric Function Decay Smooth
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N M : ℕ} [NeZero N] [NeZero M] {x z : Vertex N} {y w : Vertex M}
  {p : Data N} {q : Data M} {R r s t A B C D η θ β : ℝ} {n k : ℕ}
  {e l : Link N} {i : Fin 2} {j : Fin 3}
variable {a b : Plane}
variable {F G : SiteFn}

def RegularSites (F : SiteFn) := ∀ N, ∀ [NeZero N] (x : Vertex N), Good (F N x)

def firstSites (F : SiteFn) : SiteFn := fun N _ x => firstTerm (F N x)
def nextSites (k : ℕ) (F : SiteFn) : SiteFn := fun N _ x => nextTerm k (F N x)

theorem Within.ray_le (h : Within p) (t : Time) : ‖raySpeed p t‖ ≤ 2 := by
  rw [raySpeed_at]
  refine norm_prod_le_iff.mpr ⟨by simp,norm_prod_le_iff.mpr ⟨?_,?_⟩⟩
  · exact (at_le _ _).trans (h.small.le.trans (by norm_num))
  exact (norm_snd_le p.2).trans ((norm_snd_le p).trans h.bound)

theorem Match.short_comparison (h : Match x y R p q) (hp : Zone r p) (hq : Zone r q)
    (hR : 0 ≤ R) (hf : Fits N M R) (hd : DirectionDecay F r η C) (t : Time) :
    |fderiv ℝ (F N x) (pull p t) (raySpeed p t) -
      fderiv ℝ (F M y) (pull q t) (raySpeed q t)| ≤ C * exp (-(η/2) * R) := by
  have hr : R/2 ≤ R := half_le_self hR
  have he : exp (-pathRate*R) ≤ exp (-pathRate*(R/2)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hr (neg_nonpos.mpr pathRate_pos.le))
  rw [show -(η/2)*R = -η*(R/2) by ring]
  exact hd (hp.shorter t) (hq.shorter t) (by positivity) (hf.shrink hr)
    ((h.pull_near hp.within hq.within hR t).shrink le_rfl he)
    ((h.rate_near hp.within hq.within hR t).shrink le_rfl he)
    (hp.within.ray_le t) (hq.within.ray_le t)

namespace Local

theorem first (h : Local F) (hg : RegularSites F) : Local (firstSites F) := by
  constructor
  · intro r hr n
    obtain ⟨A,_,hj⟩ := h.jets hr (n+1)
    let C := 2^n * AtBound.compCost n A (pullCost n) * raySpeedCost n
    exact ⟨max 1 C,le_max_left ..,fun N _ p hp x =>
      ((hg N x).first_bound hp.safe (fun t => hj (hp.shorter t) x)).mono (le_max_right ..)⟩
  intro r hr
  obtain ⟨η,C,hη,hc,hd⟩ := h.direction hr
  refine ⟨η/2,C,half_pos hη,hc,?_⟩
  intro N M _ _ x y p q R hp hq hR hf hm
  change |mean (averaging (alongRate (F N x) p)) - mean (averaging (alongRate (F M y) q))| ≤ _
  rw [← Real.norm_eq_abs,← map_sub,← map_sub]
  refine (mean_le _).trans ((averaging_le _).trans ((ContinuousMap.norm_le _
    (mul_nonneg (zero_le_one.trans hc) (exp_pos _).le)).mpr fun t => ?_))
  rw [ContinuousMap.sub_apply,(hg N x).rate_at hp.safe,(hg M y).rate_at hq.safe,Real.norm_eq_abs]
  exact hm.short_comparison hp hq hR hf hd t

theorem next (h : Local F) (hg : RegularSites F) (k : ℕ) : Local (nextSites k F) := by
  constructor
  · intro r hr n
    obtain ⟨A,_,hj⟩ := h.jets hr n
    let C := 2^n * 1 * AtBound.compCost n A (pullCost n)
    exact ⟨max 1 C,le_max_left ..,fun N _ p hp x =>
      ((hg N x).next_bound hp.safe (fun t => hj (hp.shorter t) x) k).mono (le_max_right ..)⟩
  intro r hr
  obtain ⟨η,C,hη,hc,hd⟩ := h.approximate hr
  let β := min pathRate (η/2)
  have hc₀ := zero_le_one.trans hc
  refine ⟨β,2*C,lt_min pathRate_pos (half_pos hη),by linarith,?_⟩
  intro N M _ _ x y p q R hp hq hR hf hm
  change |mean (weight k * alongPath (F N x) p) - mean (weight k * alongPath (F M y) q)| ≤ _
  rw [← Real.norm_eq_abs,← map_sub,← mul_sub]
  refine (mean_le _).trans ((norm_mul_le ..).trans ((mul_le_of_le_one_left
    (norm_nonneg _) (weight_le k)).trans ?_))
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t => ?_
  rw [ContinuousMap.sub_apply,(hg N x).path_at hp.safe,(hg M y).path_at hq.safe,Real.norm_eq_abs]
  have hv := hd (hp.shorter t) (hq.shorter t) (by positivity : 0 ≤ R/2)
    (hf.shrink (half_le_self hR)) (exp_pos _).le (hm.pull_near hp.within hq.within hR t)
  rw [show -η*(R/2) = -(η/2)*R by ring] at hv
  exact hv.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (exp_rate hR (min_le_left pathRate (η/2)))
      (exp_rate hR (min_le_right pathRate (η/2)))) hc₀).trans_eq (by unfold β; ring))

end Local

def siteLayer (k : ℕ) (i : Fin 2) : SiteFn := fun N _ x => layers N k (x,i)

theorem layer_regular (k : ℕ) (i : Fin 2) : RegularSites (siteLayer k i) :=
  fun _ _ _ => layers_good _ _

theorem first_local (i : Fin 2) : Local (siteLayer 0 i) := by
  have he : siteLayer 0 i = firstSites (siteSeed i) := by
    funext N _ x
    exact layer_zero _
  rw [he]
  exact (seed_local i).first (fun _ _ _ => seed_good _)

end KS.Microscopic.Path
