import KSRefinement.FiniteHeat

/-!
# A strongly continuous positive contraction semigroup

The finite combinations suffice for the maximum principle. Density
extends its conclusion to all continuous initial data, uniformly for
nonnegative times, including time zero.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real Set Topology Filter

variable {N : ℕ} [NeZero N] {G a s t : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem semigroup (hs : 0 ≤ s) (ht : 0 ≤ t) :
    B.S (s+t) = (B.S s).comp (B.S t) := by
  apply B.op_ext
  intro i
  rw [ContinuousLinearMap.comp_apply,B.diagonal_action (add_nonneg hs ht),
    B.diagonal_action ht,map_smul,B.diagonal_action hs,smul_smul,← Complex.ofReal_mul,
    ← exp_add,show -t * B.energy i + -s * B.energy i = -(s+t)*B.energy i by ring]

theorem contraction (ht : 0 ≤ t) (f : CF N) : ‖B.S t f‖ ≤ ‖f‖ := by
  refine B.induction_on f (isClosed_le (B.S t).continuous.norm continuous_norm) fun g hg => ?_
  obtain ⟨_,h⟩ := B.band_pair hg
  simpa only [initial] using h.solution.contraction hG ht

theorem positive (ht : 0 ≤ t) {f : CF N} (hf : ∀ U, 0 ≤ (f U).re) (U : Config N) :
    0 ≤ (B.S t f U).re := by
  have hc : Continuous (fun g : CF N => (B.S t g U).re) :=
    Complex.continuous_re.comp ((B.S t).continuous.eval continuous_const)
  have h (g : CF N) : -‖g-f‖ ≤ (B.S t g U).re := by
    refine B.induction_on g (isClosed_le
      (continuous_id.sub continuous_const).norm.neg hc) fun k hk => ?_
    obtain ⟨_,hs⟩ := B.band_pair hk
    apply hs.solution.lower hG (norm_nonneg _) _ ht U
    intro V
    rw [initial,id_eq]
    have hh := (neg_le_neg ((Complex.abs_re_le_norm ((k-f) V)).trans
      ((k-f).norm_coe_le_norm V))).trans (neg_abs_le _)
    rw [ContinuousMap.sub_apply,Complex.sub_re] at hh
    linarith only [hh,hf V]
  simpa only [sub_self,norm_zero,neg_zero] using h f

theorem dist_le (ht : 0 ≤ t) (f g : CF N) :
    dist (B.S t f) (B.S t g) ≤ dist f g := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact B.contraction ht _

theorem point_dist_le (ht : 0 ≤ t) (f g : CF N) (U : Config N) :
    dist (B.S t f U) (B.S t g U) ≤ dist f g := by
  refine le_trans ?_ (B.dist_le ht f g)
  rw [dist_eq_norm,dist_eq_norm]
  exact (B.S t f - B.S t g).norm_coe_le_norm _

theorem uniform_time {f : ℕ → CF N} {g : CF N} (hf : Tendsto f atTop (𝓝 g)) :
    TendstoUniformlyOn (fun n s => B.S s (f n)) (fun s => B.S s g) atTop (Ici 0) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with n hn t ht
  exact (B.dist_le ht _ _).trans_lt ((dist_comm _ _).trans_lt hn)

theorem strong (f : CF N) : ContinuousOn (fun s => B.S s f) (Ici 0) := by
  obtain ⟨x,hx,hg⟩ := mem_closure_iff_seq_limit.mp (B.dense f)
  apply (B.uniform_time hg).continuousOn
  exact Eventually.of_forall fun n => (B.band_pair (hx n)).choose_spec.solution.continuous

theorem continuous_eval (f : CF N) (U : Config N) :
    ContinuousOn (fun s => B.S s f U) (Ici 0) := (B.strong f).eval continuousOn_const

end KS.Hamiltonian.Poly.Family
