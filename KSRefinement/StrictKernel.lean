import KSRefinement.AnalyticHeat
import Mathlib.Analysis.NormedSpace.Connected

/-!
# Strict positivity without a heat-kernel lower bound

Composition and diagonal positivity propagate zeros backwards. Analyticity
then makes positivity at a fixed time transitive. Its classes are open
by continuity of the kernel. The product of unit spheres is connected.
-/

noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy MeasureTheory Set Module Filter Topology Real

theorem connected_SU2 : ConnectedSpace SU2 := by
  have hr : 1 < Module.rank ℝ (Quaternion ℝ) := by
    rw [Quaternion.linearIsometryEquivTuple.toLinearEquiv.rank_eq]
    apply Module.one_lt_rank_of_one_lt_finrank
    rw [finrank_euclideanSpace,Fintype.card_fin]
    decide
  have h : (unitary (Quaternion ℝ) : Set (Quaternion ℝ)) = Metric.sphere 0 1 := by
    ext q
    rw [Metric.mem_sphere,dist_zero_right]
    constructor
    · intro hq
      rw [norm_eq_sqrt_real_inner,Quaternion.inner_self,normSq_eq_one ⟨q,hq⟩,Real.sqrt_one]
    intro hq
    have hn : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
    constructor <;> simp [Quaternion.star_mul_self,Quaternion.self_mul_star,hn]
  have hc : IsConnected (unitary (Quaternion ℝ) : Set (Quaternion ℝ)) := by
    rw [h]
    exact isConnected_sphere hr 0 zero_le_one
  exact isConnected_iff_connectedSpace.mp hc

theorem connected_config (N : ℕ) : ConnectedSpace (Config N) := by
  letI := connected_SU2
  unfold Config
  infer_instance

namespace Family
variable {N : ℕ} [NeZero N] {G a s t : ℝ} {hG : 0 < G} (B : Family N hG a)

theorem positive_compose (hs : 0 < s) (ht : 0 < t) {U V W : Config N}
    (h₁ : 0 < B.k s U W) (h₂ : 0 < B.k t W V) : 0 < B.k (s+t) U V := by
  rw [B.compose hs ht]
  have hc : Continuous (fun X => B.k s U X * B.k t X V) :=
    ((B.continuous_k _).comp (continuous_const.prodMk continuous_id)).mul
      ((B.continuous_k _).comp (continuous_id.prodMk continuous_const))
  exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (fun X =>
      mul_nonneg (B.nonnegative hs U X) (B.nonnegative ht X V)) (x := W) (mul_pos h₁ h₂).ne'

theorem some_eigenfunction (U : Config N) : ∃ i, B.φ i U ≠ 0 := by
  by_contra! h
  have he : ∀ f : CF N, f U = 0 := by
    intro f
    refine B.induction_on f
      (isClosed_eq (continuous_id.eval continuous_const) continuous_const) fun g hg => ?_
    induction hg using Submodule.span_induction with
    | mem _ h' =>
      obtain ⟨i,rfl⟩ := h'
      exact h _
    | zero => rfl
    | add _ _ _ _ a b => simp only [id_eq] at a b ⊢; rw [ContinuousMap.add_apply,a,b,add_zero]
    | smul _ _ _ a => simp only [id_eq] at a ⊢; rw [ContinuousMap.smul_apply,a,smul_zero]
  exact one_ne_zero (he 1 : (1 : ℂ) = 0)

theorem some_positive (ht : 0 < t) (U : Config N) : ∃ V, 0 < B.k t U V := by
  by_contra! h
  have hz (V) : B.K t (U,V) = 0 := by
    rw [← B.real_k ht,le_antisymm (h V) (B.nonnegative ht U V),Complex.ofReal_zero]
  obtain ⟨i,hi⟩ := B.some_eigenfunction U
  have he := B.action ht (B.φ i) U
  rw [B.diagonal_action ht.le,ContinuousMap.smul_apply,smul_eq_mul] at he
  simp only [hz,zero_mul,integral_zero] at he
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (exp_pos _).ne') hi he

theorem positive_diagonal (ht : 0 < t) (U : Config N) : 0 < B.k t U U := by
  obtain ⟨V,hv⟩ := B.some_positive (half_pos ht) U
  have h := B.positive_compose (half_pos ht) (half_pos ht) hv
    (show 0 < B.k (t/2) V U by rw [B.symmetric (half_pos ht)]; exact hv)
  rwa [add_halves] at h

theorem zero_before {U V : Config N} (hz : B.k t U V = 0)
    (s : ℝ) (hs : 0 < s) (hst : s < t) : B.k s U V = 0 := by
  refine (B.nonnegative hs U V).eq_or_lt.resolve_right (fun hp => ?_) |>.symm
  have h := B.positive_compose hs (sub_pos.mpr hst) hp (B.positive_diagonal (sub_pos.mpr hst) V)
  rw [add_sub_cancel,hz] at h
  exact lt_irrefl _ h

theorem positive_trans (ht : 0 < t) {U V W : Config N}
    (h₁ : 0 < B.k t U W) (h₂ : 0 < B.k t W V) : 0 < B.k t U V := by
  apply (B.nonnegative ht U V).lt_of_ne
  intro he
  exact (B.positive_compose ht ht h₁ h₂).ne' (B.zero_double U V ht
    (B.zero_before he.symm))

theorem strict (ht : 0 < t) (U V : Config N) : 0 < B.k t U V := by
  letI := connected_config N
  let A := {W | 0 < B.k t U W}
  have ho (X : Config N) : IsOpen {Y | 0 < B.k t X Y} := isOpen_lt continuous_const
    ((B.continuous_k t).comp (continuous_const.prodMk continuous_id))
  have hc : IsClosed A := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro X hx
    refine mem_of_superset ((ho X).mem_nhds (B.positive_diagonal ht X)) ?_
    intro Y hy hp
    exact hx (B.positive_trans ht hp ((B.symmetric ht X Y) ▸ (show 0 < B.k t X Y from hy)))
  have hu : A = univ := IsClopen.eq_univ ⟨hc,ho U⟩ ⟨U,B.positive_diagonal ht U⟩
  exact show V ∈ A from hu.symm ▸ mem_univ V

end Family
end KS.Hamiltonian.Poly
