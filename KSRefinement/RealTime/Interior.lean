import KSRefinement.RealTime.Cardinal

/-!
# Propagation from the nodes to a fixed interior disk

Remove the cardinal polynomial. Each resulting zero permits one
division by a linear factor. The maximum modulus principle controls each
division on the outer circle and recovers a factor 7/8 on the inner disk.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Finset Metric
variable {r δ M : ℝ} {N : ℕ} {f : ℂ → ℂ}

private theorem zeros (hr : 0 < r) (c : ℂ) (s : Finset ℂ)
    (hn : ∀ a ∈ s, dist a c ≤ 6*r) (hm : 0 ≤ M)
    (ha : AnalyticOnNhd ℂ f (closedBall c (15*r)))
    (hb : ∀ w ∈ closedBall c (15*r), ‖f w‖ ≤ M) (hz : ∀ w ∈ s, f w = 0)
    {w : ℂ} (hw : dist w c ≤ r) : ‖f w‖ ≤ M*(7/8:ℝ)^s.card := by
  induction s using Finset.induction_on generalizing f M with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact hb w (mem_closedBall.mpr (by linarith))
  | @insert a s hs ih =>
    have hnear := hn a (mem_insert_self ..)
    have hzero := hz a (mem_insert_self ..)
    let g := dslope f a
    have hg : AnalyticOnNhd ℂ g (closedBall c (15*r)) := ha.dslope a
    have he (v : ℂ) : (v-a)*g v = f v := by
      simpa only [hzero,sub_zero,smul_eq_mul] using sub_smul_dslope f a v
    have hbound (z : ℂ) (h : z ∈ closedBall c (15*r)) : ‖g z‖ ≤ M/(8*r) := by
      have hc : DiffContOnCl ℂ g (closedBall c (15*r)) :=
        ⟨hg.differentiableOn,by rw [isClosed_closedBall.closure_eq]; exact hg.continuousOn⟩
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hc ?_
        (subset_closure h)
      intro v hv
      have hv' := isClosed_closedBall.frontier_subset hv
      rw [frontier_closedBall _ (by positivity),mem_sphere] at hv
      have he' := hb v hv'
      rw [← he,norm_mul] at he'
      have hd : 8*r ≤ ‖v-a‖ := by
        rw [← dist_eq_norm_sub]
        linarith [dist_triangle v a c]
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans he'
    have hg₀ (v : ℂ) (hv : v ∈ s) : g v = 0 :=
      (mul_eq_zero.mp ((he v).trans (hz v (mem_insert_of_mem hv)))).resolve_left
        (sub_ne_zero.mpr (ne_of_mem_of_not_mem hv hs))
    have hrec := ih (fun v hv => hn v (mem_insert_of_mem hv)) (by positivity) hg hbound hg₀
    have hd : ‖w-a‖ ≤ 7*r := by
      rw [← dist_eq_norm_sub,show 7*r = r+6*r by ring]
      exact (dist_triangle_right ..).trans (add_le_add hw hnear)
    rw [← he,norm_mul,card_insert_of_notMem hs,pow_succ]
    exact (mul_le_mul hd hrec (norm_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem Nodes.small_disk (X : Nodes r δ N) (hr : 0 < r) (hm : 0 ≤ M)
    (ha : DifferentiableOn ℂ f (strip (32*r))) (hb : ∀ z ∈ strip (32*r), ‖f z‖ ≤ M)
    (hf : ∀ i, ‖f (X.point i)‖ ≤ M*exp (-(38*N))) {z : ℂ}
    (hz : dist z (↑(16*r:ℝ):ℂ) ≤ r) : ‖f z‖ ≤ (3*M)*exp (-(log (8/7)*N)) := by
  let c := (↑(16*r:ℝ):ℂ)
  have sub : closedBall c (15*r) ⊆ strip (32*r) := by
    intro v hv
    rw [mem_closedBall,dist_eq_norm_sub] at hv
    have h := (Complex.abs_re_le_norm _).trans hv
    rw [Complex.sub_re,show c.re = 16*r from rfl,abs_le] at h
    exact ⟨by linarith,by linarith⟩
  let s := univ.image X.point
  let g := fun z => f z - X.polynomial f z
  have hp : Differentiable ℂ (X.polynomial f) := by
    unfold Nodes.polynomial Nodes.cardinal
    fun_prop
  have ha' := (ha.sub hp.differentiableOn).analyticOnNhd
    (isOpen_Ioo.preimage Complex.continuous_re)
  have hb' (v : ℂ) (hv : v ∈ closedBall c (15*r)) : ‖g v‖ ≤ 2*M := by
    have he := (X.polynomial_le hr hm hf (mem_closedBall.mp hv)).trans
      (mul_le_of_le_one_right hm (exp_le_one_iff.mpr (by simp)))
    exact (norm_sub_le _ _).trans ((add_le_add (hb v (sub hv)) he).trans_eq (two_mul _).symm)
  have hm' : 0 ≤ 2*M := by positivity
  have hsmall := zeros hr c s (by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact X.near i) hm' (ha'.mono sub) hb' (by
        intro v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact sub_eq_zero.mpr (X.polynomial_value hr f i).symm) hz
  have hc : s.card = N := by simp [s,card_image_of_injective _ (X.injective hr)]
  have he : (7/8:ℝ)^N = exp (-(log (8/7)*N)) := by
    rw [mul_comm,← mul_neg,exp_natCast_mul,exp_neg,exp_log (by norm_num),inv_div]
  rw [hc,he] at hsmall
  have hl : log (8/7) ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 8/7 by norm_num)]
  have hx : exp (-(N:ℝ)) ≤ exp (-(log (8/7)*N)) := exp_le_exp.mpr
    (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _) hl))
  have hp' := (X.polynomial_le hr hm hf (show dist z c ≤ 15*r by change dist z c ≤ r at hz; linarith)).trans
    (mul_le_mul_of_nonneg_left hx hm)
  exact (norm_le_norm_sub_add (f z) (X.polynomial f z)).trans
    ((add_le_add hsmall hp').trans_eq (by ring))

end KS.RealTime.Sampling
