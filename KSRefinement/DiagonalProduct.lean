import KSRefinement.TensorCompose

/-!
# The exact depth estimate (17)

The number of descendants is counted only after composing the Gaussian
lifts. The constant is independent of the length of the interval and of
the starting refinement level. This produces the product estimate used
by the triangular induction.
-/

noncomputable section
namespace KS.Rooted.Hierarchy
open Iteration Finset Real

variable {ι Child L : Type} [Fintype Child] {r : L → ℕ} {μ s C : ℝ}
  (H : Hierarchy ι Child L r μ s C) {J : ℕ} (d : Degree J)

def diagonal (a : ι) (m : ℕ) : Coeff L d.k →L[ℝ] Coeff L d.k :=
  s ^ ((1:ℝ) - d.ell) • ∑ c : Child,
    H.along (lt_of_lt_of_le zero_lt_two d.minDeg) a m 0 (fun _ => c)

def D (a : ι) (m : ℕ) : Coeff L d.k →+ Coeff L d.k :=
  (H.diagonal d a m).toLinearMap.toAddMonoidHom

theorem D_apply (a : ι) (m : ℕ) (v : Coeff L d.k) :
    H.D d a m v = s ^ ((1:ℝ) - d.ell) • ∑ c : Child,
      H.along (lt_of_lt_of_le zero_lt_two d.minDeg) a m 0 (fun _ => c) v := by
  change H.diagonal d a m v = _
  rw [diagonal,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply]

private theorem split_paths {Y : Type} [AddCommMonoid Y] {l : ℕ}
    (F : (Fin (l+1) → Child) → Y) :
    (∑ w, F w) = ∑ c, ∑ w : Fin l → Child, F (Fin.cons c w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (l+1) => Child)).sum_comp F,Fintype.sum_prod_type]
  rfl

theorem exact_product (a : ι) (m l : ℕ) (v : Coeff L d.k) :
    evolution (H.D d a) m (m+(l+1)) v =
      (s^(l+1)) ^ ((1:ℝ) - d.ell) •
        ∑ w : Fin (l+1) → Child, H.along (lt_of_lt_of_le zero_lt_two d.minDeg) a m l w v := by
  induction l with
  | zero =>
    rw [pow_one,evolution_succ _ le_rfl,evolution_self,D_apply,split_paths]
    congr 1
    apply sum_congr rfl
    intro c _
    rw [Fintype.sum_unique]
    have he : (Fin.cons c (default : Fin 0 → Child) : Fin 1 → Child) = fun _ => c := by
      funext i
      have : i = 0 := Fin.ext (by omega)
      rw [this]
      rfl
    rw [he]
  | succ l ih =>
    have hs : 0 ≤ s := zero_le_two.trans H.grouping
    rw [show m + (l.succ+1) = (m+(l+1))+1 by omega,
      evolution_succ _ (Nat.le_add_right _ _),ih,D_apply,split_paths (l := l+1)]
    simp only [map_smul,map_sum,H.along_extend,← smul_sum,smul_smul]
    rw [pow_succ s (l+1),mul_comm (s^(l+1)),Real.mul_rpow hs (pow_nonneg hs _)]

include H in
theorem descendants (l : ℕ) :
    (Fintype.card (Fin l → Child) : ℝ) = (s^l)^3 := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,H.count,← pow_mul,
    ← pow_mul,Nat.mul_comm]

theorem depth (a : ι) (m l : ℕ) (v : Coeff L d.k) :
    ‖evolution (H.D d a) m (m+(l+1)) v‖ ≤
      (prefactor H.decay d.k * C^d.k) * (s^(l+1))^d.exponent * ‖v‖ := by
  have hs₀ := zero_lt_two.trans_le H.grouping
  let n := s^(l+1)
  have hn : 0 < n := pow_pos hs₀ _
  have hk := lt_of_lt_of_le zero_lt_two d.minDeg
  rw [exact_product,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hn.le _)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hn.le _)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun w _ => H.along_bound hk a m l w v) (Real.rpow_nonneg hn.le _)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul,H.descendants,← d.scaling_identity hn]
  unfold n
  exact le_of_eq (by ring)

theorem products : ProductEstimate s d (H.D d) := by
  let A := prefactor H.decay d.k * C^d.k
  have hA : 0 ≤ A := mul_nonneg (prefactor_nonneg _ _) (pow_nonneg H.constant _)
  refine ⟨1+A,by positivity,fun a m n hmn v => ?_⟩
  rcases hmn.eq_or_lt with rfl|h
  · rw [evolution_self,Nat.sub_self,pow_zero,Real.one_rpow,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right hA)
  let l := n - m - 1
  have he : n = m + (l+1) := by unfold l; omega
  rw [he,Nat.add_sub_cancel_left]
  exact (H.depth d a m l v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg (pow_nonneg (zero_le_two.trans H.grouping) _) _)) (norm_nonneg _))

end KS.Rooted.Hierarchy
