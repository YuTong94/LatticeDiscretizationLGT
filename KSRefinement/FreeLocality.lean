import KSRefinement.RootLocality

/-!
# Uniform local comparison of derivatives of the free energy

Only one direction must be local. The other directions can vary
arbitrarily throughout the period cell.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Smooth Trial Block Grid Real Filter Topology Finset
open scoped Classical

variable {N T k n : ℕ} [NeZero N] [NeZero T] {B B' : Links} {μ D ε R u : ℝ} {S : Schedule}

theorem local_root_decay (hm : 0 < μ) (n : ℕ) (hd : 0 ≤ D) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T k, ∀ [NeZero N] [NeZero T], ∀ B B' i,
      NearAt (finePos N T k i) R u B B' →
      ∀ {v : Jets}, (∀ d, ‖v d‖ ≤ D) → ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ z, ∀ m : Fin n → (Source N T k → ℝ), ∀ a : Fin n, m a = unit i →
        ‖iteratedFDeriv ℝ n (clippedRoot N T k μ t v B z) 0 m -
          iteratedFDeriv ℝ n (clippedRoot N T k μ t v B' z) 0 m‖ ≤
          ε * exp (-(μ/4)*dist (finePos N T k i) (rootPos N T k z)) * ∏ j, ‖m j‖ := by
  have hp : 0 < μ/4 := by positivity
  obtain ⟨C,hc,ht⟩ := root_decay hm n
  obtain ⟨L,hL,hl⟩ := small_exp hp (2*D*C) he
  obtain ⟨R,u,hR,hu,hr⟩ := root_locality hm n hd
    (show 0 < ε * exp (-(μ/4)*L) by positivity)
  refine ⟨R+L,u,add_pos hR hL,hu,?_⟩
  intro N T k _ _ B B' i hb v hv t ha z m a hi
  let d := dist (finePos N T k i) (rootPos N T k z)
  rcases le_total d L with h|h
  · have hn : NearAt (rootPos N T k z) R u B B' :=
      hb.recenter (by rw [dist_comm]; exact add_le_add_left h R) le_rfl
    exact (hr N T k B B' z hn hv ha m).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
        (neg_nonpos.mpr hp.le))) he.le) (by positivity))
  have hs (B) := (ht N T k B hv ha z).2 0 m a i hi
  have hw : (2*D*C) * exp (-(μ/4)*d) ≤ ε :=
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h
      (neg_nonpos.mpr hp.le))) (by positivity)).trans hl
  refine (norm_sub_le _ _).trans ((add_le_add (hs B) (hs B')).trans ?_)
  have hx := mul_le_mul_of_nonneg_right hw (exp_pos (-(μ/4)*d)).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [mul_assoc (2*D*C),← exp_add,show -(μ/4)*d + -(μ/4)*d = -(μ/2)*d by ring]
  unfold d
  ring

theorem free_sum (A : Interaction S) (hA : A.Regular) (m : ℕ) {t : ℝ} (ht : |t| ≤ 1)
    (B : Links) (v : Fin n → (Source N T k → ℝ)) :
    iteratedFDeriv ℝ n (freeEnergy A m t B) 0 v =
      ∑ z, iteratedFDeriv ℝ n (clippedRoot N T k S.μ t (A.atRatio m) B z) 0 v := by
  obtain ⟨_,_,hv⟩ := A.initial hA
  obtain ⟨_,_,hc⟩ := root_decay S.positive n
  let f := clippedRoot N T k S.μ t (A.atRatio m) B
  have he : freeEnergy A m t B =ᶠ[𝓝 (0 : Source N T k → ℝ)] fun x => ∑ z, f z x := by
    filter_upwards [Metric.ball_mem_nhds (0 : Source N T k → ℝ)
      (show 0 < (1:ℝ)/3 by norm_num)] with x hx
    simp only [f,freeEnergy,rootedTotal,Function.comp_apply,clippedRoot,
      clipped_inside B (mem_ball_zero_iff.mp hx)]
  have hs (z) (_ : z ∈ univ) : ContDiff ℝ n (f z) := (hc N T k B (hv m) ht z).1
  rw [iterated_eq he,iteratedFDeriv_sum hs,sum_apply,ContinuousMultilinearMap.sum_apply]

theorem free_locality (A : Interaction S) (hA : A.Regular) (k n : ℕ) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B B' i,
      NearAt (finePos N T k i) R u B B' → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ v : Fin n → (Source N T k → ℝ), ∀ a : Fin n, v a = unit i →
        ‖iteratedFDeriv ℝ n (freeEnergy A m t B) 0 v -
          iteratedFDeriv ℝ n (freeEnergy A m t B') 0 v‖ ≤ ε * ∏ j, ‖v j‖ := by
  obtain ⟨D,hd,hv⟩ := A.initial hA
  have hm := S.positive
  obtain ⟨G,hg,hx⟩ := root_growth k (by positivity : 0 < S.μ/4)
  obtain ⟨R,u,hR,hu,hl⟩ := local_root_decay hm n hd.le (by positivity : 0 < ε/G)
  refine ⟨R,u,hR,hu,?_⟩
  intro N T _ _ B B' i hb m t ht v a hi
  rw [free_sum A hA m ht,free_sum A hA m ht,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ => hl N T k B B' i hb
    (hv m) ht z v a hi).trans ?_)
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hx N T (finePos N T k i))
    (by positivity : 0 ≤ ε/G)).trans_eq (div_mul_cancel₀ _ hg.ne')) (by positivity)

theorem free_entry_locality (A : Interaction S) (hA : A.Regular) (k : ℕ) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B B' i,
      NearAt (finePos N T k i) R u B B' → ∀ m, ∀ {t : ℝ}, |t| ≤ 1 →
      ∀ j : Source N T k,
        |hessian (freeEnergy A m t B) 0 i j - hessian (freeEnergy A m t B') 0 i j| ≤ ε := by
  obtain ⟨R,u,hR,hu,hl⟩ := free_locality A hA k 2 he
  refine ⟨R,u,hR,hu,?_⟩
  intro N T _ _ B B' i hb m t ht j
  have h := hl N T B B' i hb m ht ![unit i,unit j] 0 rfl
  simpa only [hessian,iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.prod_univ_two,unit_norm,mul_one,Real.norm_eq_abs] using h

end KS.Flat
