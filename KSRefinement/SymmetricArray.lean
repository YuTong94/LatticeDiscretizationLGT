import KSRefinement.FormPolarization
import KSRefinement.FieldLift

/-!
# Faithfulness on symmetric arrays

A product of point probes reads any one coefficient. Polarization then
allows diagonal tests to characterize a symmetric array on the cover.
-/

noncomputable section
namespace KS.Rooted
open Finset Envelope

variable {L : Type} {r : L → ℕ} {μ : ℝ} {k : ℕ} {v w : Coeff L k}

def Symmetric (v : Coeff L k) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) x, v (x ∘ σ) = v x

theorem Symmetric.sub (h : Symmetric v) (h' : Symmetric w) : Symmetric (v-w) :=
  fun σ x => congrArg₂ (· - ·) (h σ x) (h' σ x)

theorem radius_perm (r : L → ℕ) (σ : Equiv.Perm (Fin k)) (x : Fin k → L) :
    radius r (x ∘ σ) = radius r x := by
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun i _ => le_radius r x (σ i)
  apply Finset.sup_le_iff.mpr
  intro i _
  simpa using le_radius r (x ∘ σ) (σ.symm i)

theorem Symmetric.form_symm (h : Symmetric v) (hμ : 0 < μ) (p : ℕ) (r : L → ℕ) :
    (form hμ p r k v).Symm := by
  intro σ z
  let e : (Fin k → L) ≃ (Fin k → L) := ⟨fun x => x ∘ σ,fun x => x ∘ σ.symm,
    fun x => by ext i; simp,fun x => by ext i; simp⟩
  have he (x : Fin k → L) : e x = x ∘ σ := rfl
  refine (e.hasSum_iff.mpr (form_sum hμ p r v (z ∘ σ))).unique
    ((form_sum hμ p r v z).congr_fun ?_)
  intro x
  simp only [Function.comp_apply,he,h σ x,weight,radius_perm]
  rw [Equiv.prod_comp σ (fun i => growth p r (x i) * z i (x i))]

theorem probe [DecidableEq L] (hμ : 0 < μ) (r : L → ℕ) (v : Coeff L k) (x : Fin k → L) :
    form hμ 0 r k v (fun i => lp.single ⊤ (x i) 1) =
      v x * (weight μ (radius r) x)⁻¹ := by
  refine (form_sum hμ 0 r v _).unique ((hasSum_ite_eq x _).congr_fun ?_)
  intro y
  by_cases he : y = x
  · subst y
    simp [growth,lp.single_apply_self]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [if_neg he,prod_eq_zero (mem_univ i) (by
    rw [lp.single_apply_ne _ _ _ hi,mul_zero]),mul_zero,mul_zero]

theorem form_injective (hμ : 0 < μ) (r : L → ℕ) (k : ℕ) :
    Function.Injective (form hμ 0 r k) := by
  classical
  intro v w h
  apply lp.ext
  funext x
  refine mul_right_cancel₀ (inv_ne_zero (weight_pos μ (radius r) x).ne') ?_
  rw [← probe hμ,← probe hμ,h]

theorem symmetric_ext (hμ : 0 < μ) (r : L → ℕ)
    (hv : (form hμ 0 r k v).Symm) (hw : (form hμ 0 r k w).Symm)
    (he : ∀ z, (form hμ 0 r k v).diag z = (form hμ 0 r k w).diag z) :
    v = w :=
  form_injective hμ r _ (hv.ext hw he)

end KS.Rooted
