import KSRefinement.ProjectedMass

/-!
# Trial polynomials localized at the trivial spatial field

The trial polynomial need not be gauge invariant. The comparison
with the constant function is made before projecting the heat kernel.
-/

noncomputable section
namespace KS.Micro
open Hamiltonian Wilson Energy Real Finset Hamiltonian.Poly Hamiltonian.Poly.Single

variable {N m : ℕ} [NeZero N] {G a : ℝ}

def trial (N m : ℕ) [NeZero N] : CF N := tensor (fun _ => peak m)

omit [NeZero N] in
theorem product_mem (m : ℕ) (s : Finset (Link N)) :
    (fun U : Config N => ∏ e ∈ s, peak m (U e.1 e.2)) ∈ space N (m*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,card_empty,Nat.mul_zero]
    exact one_mem 0
  | @insert e s he ih =>
    rw [Finset.card_insert_of_notMem he,Nat.mul_succ,add_comm (m*s.card)]
    simp only [prod_insert he]
    exact Hamiltonian.Poly.mul_mem (radial_link _ _ e m) ih

theorem trial_mem (N m : ℕ) [NeZero N] :
    (trial N m : Wave N) ∈ space N (m*edges N) := by
  simpa only [card_univ] using! product_mem m (univ : Finset (Link N))

theorem trial_apply (m : ℕ) (U : Config N) :
    trial N m U = ((∏ e : Link N, base (U e.1 e.2)^m : ℝ) : ℂ) := by
  simp only [trial,tensor,ContinuousMap.coe_mk,peak_eval,Complex.ofReal_prod]

theorem trial_nonneg (m : ℕ) (U : Config N) : 0 ≤ (trial N m U).re := by
  rw [trial_apply,Complex.ofReal_re]
  exact prod_nonneg (fun _ _ => pow_nonneg (base_nonneg _) m)

theorem trial_le (m : ℕ) (U : Config N) : (trial N m U).re ≤ 1 := by
  rw [trial_apply,Complex.ofReal_re]
  exact prod_le_one₀ (fun _ _ => pow_nonneg (base_nonneg _) m)
    (fun _ _ => pow_le_one₀ (base_nonneg _) (base_le _))

theorem trial_real (m : ℕ) (U : Config N) : (trial N m U).im = 0 := by
  rw [trial_apply,Complex.ofReal_im]

theorem trial_one (N m : ℕ) [NeZero N] : trial N m 1 = 1 := by
  rw [trial_apply]
  have h : base 1 = 1 := by change ((1:ℝ)+1)/2 = 1; norm_num
  simp [h]

theorem trial_norm (N m : ℕ) [NeZero N] :
    1 ≤ ‖liftC N (trial N m)‖^2 * (1+((m*edges N:ℕ):ℝ))^degrees N := by
  have hm := lift_mem (f := trial N m) (trial_mem N m)
  let p : core N := ⟨liftC N (trial N m),(mem_core _).mpr ⟨_,hm⟩⟩
  have he : rep p = trial N m := lift_inj _ (lift_rep p)
  have h := eval_sq p hm 1
  rw [he,trial_one,norm_one,one_pow] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact_mod_cast room_rank N (m*edges N)

end KS.Micro
