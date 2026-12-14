import KSRefinement.SingleGenerator

/-!
# Pure tensors of single-link tests

Every spatial coordinate word is one such tensor. Its electric
derivative is the sum of tensors with one differentiated factor.
-/

noncomputable section
namespace KS.Hamiltonian.Poly.Single
open Wilson Energy Function Finset
open scoped RealInnerProductSpace

variable {N : ℕ} [NeZero N]

def tensor (f : Link N → C(SU2,ℂ)) : CF N :=
  ⟨fun U => ∏ e : Link N, f e (U e.1 e.2),continuous_finset_prod _ fun e _ =>
    (f e).continuous.comp ((continuous_apply _).comp (continuous_apply _))⟩

def exceptAt (f : Link N → C(SU2,ℂ)) (e : Link N) (U : Config N) :=
  ∏ b ∈ univ.erase e, f b (U b.1 b.2)

theorem split_tensor (f : Link N → C(SU2,ℂ)) (e : Link N) (U : Config N) :
    tensor f U = exceptAt f e U * f e (U e.1 e.2) :=
  (prod_erase_mul _ (fun b : Link N => f b (U b.1 b.2)) (mem_univ e)).symm

theorem tensor_update (f : Link N → C(SU2,ℂ)) (e : Link N) (g : C(SU2,ℂ)) (U : Config N) :
    tensor (update f e g) U = exceptAt f e U * g (U e.1 e.2) := by
  rw [split_tensor _ e,update_self]
  congr 1
  exact prod_congr rfl fun b hb => by rw [update_of_ne (mem_erase.mp hb).1]

theorem exceptAt_turn (f : Link N → C(SU2,ℂ)) (e : Link N) (j : Fin 3) (t : ℝ) (U : Config N) :
    exceptAt f e (turn e j t U) = exceptAt f e U := by
  apply prod_congr rfl
  intro b hb
  rw [turn,Prod.mk.eta,if_neg (mem_erase.mp hb).1]

theorem D_factor (f : Link N → C(SU2,ℂ)) (e : Link N) (j : Fin 3) (g : SU2 → ℂ) :
    D e j (fun U => exceptAt f e U * g (U e.1 e.2)) =
      fun U => exceptAt f e U * d j g (U e.1 e.2) := by
  funext U
  have ht (t : ℝ) : turn e j t U e.1 e.2 = shift j t (U e.1 e.2) := by
    rw [turn,Prod.mk.eta,if_pos rfl]
    rfl
  simp only [D,exceptAt_turn,ht,deriv_const_mul_field,d]

theorem tensor_energy (G : ℝ) (f : Link N → C(SU2,ℂ)) (hf : ∀ e, Good (f e)) :
    electric G (tensor f) = ⇑(∑ e, tensor (update f e ((hf e).generator G))) := by
  funext U
  rw [electric_apply,ContinuousMap.sum_apply,Finset.smul_sum]
  apply sum_congr rfl
  intro e _
  have he : (tensor f : Wave N) = fun U => exceptAt f e U * f e (U e.1 e.2) :=
    funext (split_tensor f e)
  rw [tensor_update,he]
  simp only [casimir,D_factor,Good.generator,ContinuousMap.coe_mk,component,
    Complex.real_smul,← Finset.mul_sum]
  ring

def letter (v : Q) : C(SU2,ℂ) := ⟨fun u => (⟪v,(u:Q)⟫ : ℂ),
  Complex.continuous_ofReal.comp (continuous_const.inner continuous_subtype_val)⟩

theorem good_letter (v : Q) : Good (letter v) := ⟨1,X_mem (distinguished,v)⟩

theorem tensor_word (w : Word N) :
    ∃ f : Link N → C(SU2,ℂ), (∀ e, Good (f e)) ∧ wordCF w = tensor f := by
  induction w with
  | nil =>
    refine ⟨fun _ => 1,fun _ => good_one,ContinuousMap.ext fun U => ?_⟩
    simp [wordCF,mon,tensor]
  | cons l w ih =>
    obtain ⟨f,hf,hw⟩ := ih
    refine ⟨update f l.1 (letter l.2 * f l.1),fun e => ?_,ContinuousMap.ext fun U => ?_⟩
    · by_cases he : e = l.1
      · rw [he,update_self]
        exact (good_letter _).mul (hf _)
      rw [update_of_ne he]
      exact hf e
    change X l U * wordCF w U = _
    rw [hw,split_tensor f l.1,tensor_update,ContinuousMap.mul_apply]
    change letter l.2 (U l.1.1 l.1.2) * _ = _
    ring

end KS.Hamiltonian.Poly.Single
