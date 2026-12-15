import KSRefinement.RootInterpolation

/-!
# Uniform continuity of all rooted derivatives in a local background

Split the background variation into a uniformly small change and an
arbitrary change outside a box. Only the second one costs a loss of
half the exponential weight.
-/
noncomputable section
namespace KS.Flat
open Axial Cube Cover Smooth Wilson Trial Block Grid Real Filter Topology
open scoped Classical

variable {N T k n : ℕ} [NeZero N] [NeZero T] {B B' : Links} {μ D ε R u : ℝ}

def NearAt {N T : ℕ} [NeZero N] [NeZero T] (z : Center N T) (R u : ℝ) (B B' : Links) : Prop :=
  ∀ e : Edge, dist (position (project N T e.1)) z < R → gap (B' e * (B e)⁻¹) ≤ u

theorem NearAt.recenter {z z' : Center N T} {R' u' : ℝ} (h : NearAt z R u B B')
    (hr : R' + dist z' z ≤ R) (hu : u ≤ u') : NearAt z' R' u' B B' := by
  intro e he
  exact (h e ((dist_triangle _ z' z).trans_lt
    ((add_lt_add_right he _).trans_le hr))).trans hu

theorem small_exp (hm : 0 < μ) (D : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ D * exp (-μ*R) ≤ ε := by
  have ht : Tendsto (fun R : ℝ => D * exp (-μ*R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hm))).const_mul D
  obtain ⟨R,hR,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds he))).exists
  exact ⟨R,hR,h.le⟩

theorem derivative_difference {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g a b : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (ha : ContDiff ℝ n a) (hb : ContDiff ℝ n b)
    (hh : ∀ x, f x - a x = g x - b x) (m : Fin n → E) :
    iteratedFDeriv ℝ n f 0 m - iteratedFDeriv ℝ n g 0 m =
      iteratedFDeriv ℝ n a 0 m - iteratedFDeriv ℝ n b 0 m := by
  have h' : (fun x => f x + b x) = (fun x => g x + a x) := by
    funext x
    linarith only [hh x]
  have he := congrArg (fun F => iteratedFDeriv ℝ n F 0 m) h'
  simp only [iteratedFDeriv_add_apply' hf.contDiffAt hb.contDiffAt,
    iteratedFDeriv_add_apply' hg.contDiffAt ha.contDiffAt,ContinuousMultilinearMap.add_apply] at he
  linarith only [he]

theorem root_agreement (hm : 0 < μ) (n : ℕ) (D : ℝ) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B B' : Links,
      ∀ z, (∀ e : Edge, dist (position (project N T e.1)) (rootPos N T k z) < R → B e = B' e) →
      ∀ {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ m : Fin n → (Source N T k → ℝ),
        ‖iteratedFDeriv ℝ n (clippedRoot N T k μ t v B z) 0 m -
          iteratedFDeriv ℝ n (clippedRoot N T k μ t v B' z) 0 m‖ ≤ ε * ∏ i, ‖m i‖ := by
  obtain ⟨a,ha,hc⟩ := controlled n
  obtain ⟨_,_,hf⟩ := root_derivatives hm n (zero_le_one.trans ha)
  obtain ⟨C,_,ht⟩ := root_derivatives (half_pos hm) n (zero_le_one.trans ha)
  obtain ⟨R,hR,hε⟩ := small_exp (half_pos hm) (2*D*exp (μ/2)*C) he
  refine ⟨R,hR,?_⟩
  intro N T k _ _ B B' z hh v hv t h m
  obtain ⟨w,hw,hg⟩ := root_tail hm R hv
  let F := fun B => clippedRoot N T k μ t v B z
  let G := fun B => clippedRoot N T k (μ/2) t w B z
  have hs (B) : ContDiff ℝ n (F B) := (hf (hc N T k B) hv h (site z)).smooth
  have hb (B) : Bound n (G B) (D*(exp (μ/2)*exp (-(μ/2)*R))*C) 1 :=
    ht (hc N T k B) hw h (site z)
  have hh' (x) : F B x - G B x = F B' x - G B' x := by
    apply hg
    intro e h'
    have hd : dist (position (project N T (cell (2^k) e.1))) (rootPos N T k z) < R :=
      ((dist_project N T _ _).trans (Nat.cast_le.mpr (cell_dist (by positivity) _ _))).trans_lt h'
    simp only [clipped,reference,hh (cell (2^k) e.1,e.2) hd]
  have hu (B) := (ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ n (G B) 0) m).trans
    (mul_le_mul_of_nonneg_right ((hb B).estimate n le_rfl _) (by positivity))
  rw [derivative_difference (hs B) (hs B') (hb B).smooth (hb B').smooth hh']
  refine (norm_sub_le _ _).trans ((add_le_add (hu B) (hu B')).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hε (by positivity))

theorem root_locality (hm : 0 < μ) (n : ℕ) (hd : 0 ≤ D) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B B' z,
      NearAt (rootPos N T k z) R u B B' →
      ∀ {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ m : Fin n → (Source N T k → ℝ),
        ‖iteratedFDeriv ℝ n (clippedRoot N T k μ t v B z) 0 m -
          iteratedFDeriv ℝ n (clippedRoot N T k μ t v B' z) 0 m‖ ≤ ε * ∏ i, ‖m i‖ := by
  obtain ⟨u,hu,hg⟩ := root_interpolation hm n hd (half_pos he)
  obtain ⟨R,hR,hl⟩ := root_agreement hm n D (half_pos he)
  refine ⟨R,u,hR,hu,?_⟩
  intro N T k _ _ B B' z hh v hv t ht m
  let U : Links := fun e =>
    if dist (position (project N T e.1)) (rootPos N T k z) < R then B' e else B e
  have h₁ (e) : gap (U e * (B e)⁻¹) ≤ u := by
    unfold U
    split
    · exact hh _ ‹_›
    simpa using hu.le
  have h₂ (e : Edge) (h : dist (position (project N T e.1)) (rootPos N T k z) < R) :
      U e = B' e := if_pos h
  have hb := hg N T k B U h₁ hv ht z m
  rw [norm_sub_rev] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hb (hl N T k U B' z h₂ hv ht m)).trans_eq (by ring))

end KS.Flat
