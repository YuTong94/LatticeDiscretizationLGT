import KSRefinement.KernelOperator

/-!
# A continuous heat kernel from the full energy basis

The series converges absolutely in uniform norm for every positive time.
Its integral operator acts diagonally on the eigenfunctions. At zero
time we separately set the operator equal to the identity.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Family
open Wilson Energy Real ComplexConjugate
open scoped InnerProductSpace

variable {N : ℕ} [NeZero N] {G a t : ℝ} {hG : 0 < G} (B : Family N hG a)

def term (i : ℕ) : CK N :=
  ⟨fun p => B.φ i p.1 * conj (B.φ i p.2),
    ((B.φ i).continuous.comp continuous_fst).mul
      (Complex.continuous_conj.comp ((B.φ i).continuous.comp continuous_snd))⟩

theorem term_apply (i : ℕ) (U V : Config N) :
    B.term i (U,V) = B.φ i U * conj (B.φ i V) := rfl

theorem term_le (i : ℕ) :
    ‖B.term i‖ ≤ B.C^2 * (1+B.energy i)^(order N * 2) := by
  have he := B.nonneg i
  rw [pow_mul,← mul_pow]
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  rintro ⟨U,V⟩
  rw [term_apply,norm_mul,Complex.norm_conj,sq]
  exact mul_le_mul (((B.φ i).norm_coe_le_norm U).trans (B.bound i))
    (((B.φ i).norm_coe_le_norm V).trans (B.bound i)) (norm_nonneg _)
    ((norm_nonneg _).trans (B.bound i))

def K (t : ℝ) : CK N :=
  ∑' i, (exp (-t * B.energy i) : ℂ) • B.term i

theorem majorant (ht : 0 < t) :
    Summable (fun i => exp (-t * B.energy i) * ‖B.term i‖) := by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (exp_pos _).le (norm_nonneg _)) _
    ((B.toBasis.summable_exp (growth N hG a) (order N * 2) ht).mul_left (B.C^2))
  intro i
  rw [mul_left_comm (B.C^2)]
  exact mul_le_mul_of_nonneg_left (B.term_le i) (exp_pos _).le

theorem series (ht : 0 < t) :
    HasSum (fun i => (exp (-t * B.energy i) : ℂ) • B.term i) (B.K t) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded (B.majorant ht)
  intro i
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

theorem value (ht : 0 < t) (U V : Config N) :
    HasSum (fun i => (exp (-t * B.energy i) : ℂ) * B.term i (U,V)) (B.K t (U,V)) :=
  (B.series ht).mapL (ContinuousMap.evalCLM ℂ (U,V))

theorem hermitian (ht : 0 < t) (U V : Config N) :
    B.K t (U,V) = conj (B.K t (V,U)) := by
  have h := (B.value ht V U).map Complex.conjCLE Complex.conjCLE.continuous
  apply (B.value ht U V).unique
  refine h.congr_fun fun i => ?_
  change _ = conj ((exp (-t * B.energy i) : ℂ) * B.term i (V,U))
  rw [map_mul,Complex.conj_ofReal,term_apply,term_apply,map_mul,starRingEnd_self_apply]
  ring

def S (t : ℝ) : CF N →L[ℂ] CF N :=
  if 0 < t then Kernel.op (B.K t) else ContinuousLinearMap.id _ _

@[simp] theorem initial (f : CF N) : B.S 0 f = f := by simp [S]

theorem at_pos (ht : 0 < t) : B.S t = Kernel.op (B.K t) := ite_eq_left ht

theorem action (ht : 0 < t) (f : CF N) (U : Config N) :
    B.S t f U = ∫ V, B.K t (U,V) * f V ∂spatialHaar N := by
  rw [at_pos _ ht,Kernel.integral]

theorem pair_term (U : Config N) (f : CF N) (i : ℕ) :
    Kernel.pair U f (B.term i) = B.φ i U * ⟪B.b i,liftC N f⟫_ℂ := by
  have he : (B.term i).curry U = B.φ i U • star (B.φ i) := by
    ext V : 1
    rfl
  rw [Kernel.pair_eq,he,smul_mul_assoc,map_smul,avg_inner,B.lift,smul_eq_mul]

theorem action_series (ht : 0 < t) (f : CF N) (U : Config N) :
    HasSum (fun i => (exp (-t*B.energy i) : ℂ) *
      (B.φ i U * ⟪B.b i,liftC N f⟫_ℂ)) (B.S t f U) := by
  rw [at_pos _ ht]
  have h := (B.series ht).mapL (Kernel.pair U f)
  exact h.congr_fun fun i => by rw [map_smul,smul_eq_mul,pair_term]

theorem diagonal_action (ht : 0 ≤ t) (j : ℕ) :
    B.S t (B.φ j) = (exp (-t*B.energy j) : ℂ) • B.φ j := by
  rcases ht.eq_or_lt with rfl|ht
  · simp
  ext U : 1
  have h := B.action_series ht (B.φ j) U
  rw [B.lift] at h
  apply h.unique
  refine (hasSum_ite_eq j _).congr_fun fun i => ?_
  by_cases hi : i = j
  · subst i
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,B.b.orthonormal.norm_eq_one]
    simp
  rw [ite_eq_right hi,B.b.orthonormal.inner_eq_zero hi,mul_zero,mul_zero]

end KS.Hamiltonian.Poly.Family
