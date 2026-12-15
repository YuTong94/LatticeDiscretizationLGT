import KSRefinement.HardSupport

/-!
# Lipschitz bounds on the hard map derivatives
-/
noncomputable section
namespace KS.Flat
open Finset Real Axial Decay Metric
open scoped Matrix Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {f : E → F}
    {s : Set E} {x y : E} {C : ℝ}

theorem iterated_change (hs : Convex ℝ s)
    (hf : ∀ v ∈ s, ContDiffAt ℝ (↑(n+1 : ℕ)) f v ∧ ‖iteratedFDeriv ℝ (n+1) f v‖ ≤ C)
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f x‖ ≤ C*‖y-x‖ := by
  refine hs.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) ?_ ?_ hx hy
  · intro v hv
    rw [← differentiableWithinAt_univ,← iteratedFDerivWithin_univ]
    exact ((hf v hv).1.contDiffWithinAt (s := Set.univ)).differentiableWithinAt_iteratedFDerivWithin
      (by exact_mod_cast Nat.lt_succ_self n) (by simpa using uniqueDiffOn_univ (𝕜 := ℝ) (E := E))
  intro v hv
  rw [norm_fderiv_iteratedFDeriv]
  exact (hf v hv).2

theorem hard_lipschitz (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x y : Source N T k → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
        let f := hard N T k B
        ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f x‖ ≤ M*‖y-x‖ := by
  obtain ⟨r,hr,h⟩ := hard_derivatives k
  refine ⟨r,hr,fun n => ?_⟩
  obtain ⟨M,hm,he⟩ := h (n+1)
  refine ⟨M,hm,?_⟩
  intro N T _ _ B hb x y hx hy
  exact iterated_change (convex_closedBall (0 : Source N T k → ℝ) r)
    (fun v hv => he N T B hb v (mem_closedBall_zero_iff.mp hv))
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)

theorem jacobian_change_rows (k : ℕ) :
    ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B, Axial.Regular r B → ∀ x y : Source N T k → ℝ, ‖x‖ ≤ r → ‖y‖ ≤ r →
        let H := hardMatrix N T k B y - hardMatrix N T k B x
        ExpRows (coarsePos N T) (finePos N T k) 1 (M*‖y-x‖) H ∧
        ExpRows (finePos N T k) (coarsePos N T) 1 (M*‖y-x‖) Hᵀ := by
  obtain ⟨r,hr,h⟩ := hard_derivatives k
  obtain ⟨M,hm,he⟩ := h 2
  obtain ⟨G,hg,hp⟩ := fine_growth k zero_lt_one
  obtain ⟨D,hd,hq⟩ := coarse_growth zero_lt_one
  refine ⟨r,exp ((1+1)*4) * max G D * M,hr,by positivity,?_⟩
  intro N T _ _ B hb x y hx hy
  let F := hard N T k B
  let H := hardMatrix N T k B y - hardMatrix N T k B x
  have hf (u : Source N T k → ℝ) (hu : ‖u‖ ≤ r) := he N T B hb u hu
  have hl := iterated_change (n := 1) (f := F) (convex_closedBall 0 r)
    (fun v hv => hf v (mem_closedBall_zero_iff.mp hv))
    (mem_closedBall_zero_iff.mpr hx) (mem_closedBall_zero_iff.mpr hy)
  have hv (i j) : |H i j| ≤ M*‖y-x‖ := by
    have hs := ContinuousMultilinearMap.le_of_opNorm_le hl (fun _ => unit j)
    have hh := (norm_le_pi_norm _ i).trans hs
    simpa only [ContinuousMultilinearMap.sub_apply,iteratedFDeriv_one_apply,Pi.sub_apply,
      unit_norm,prod_const_one,mul_one,Real.norm_eq_abs] using hh
  have hband : Band (coarsePos N T) (finePos N T k) 4 H :=
    (hard_band ((hf y hy).1.differentiableAt (by norm_num))).sub
      (hard_band ((hf x hx).1.differentiableAt (by norm_num)))
  have hp' : GrowthAt (finePos N T k) 1 (max G D) :=
    fun z => (hp N T z).trans (le_max_left ..)
  have hq' : GrowthAt (coarsePos N T) 1 (max G D) :=
    fun z => (hq N T z).trans (le_max_right ..)
  rw [mul_assoc _ M]
  exact ⟨hband.rows hp' (by positivity) hv zero_le_one,
    hband.transpose.rows hq' (by positivity) (fun i j => hv j i) zero_le_one⟩

end KS.Flat
