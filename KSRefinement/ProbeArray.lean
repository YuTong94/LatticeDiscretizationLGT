import KSRefinement.PeriodicSupport

/-!
# From mixed derivatives to exponentially summable arrays

Average over permutations before encoding, so that a diagonal measurement
recovers a unique symmetric array. A fixed loss of exponential weight
pays for summation over all tuples of links, at any fixed order.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Envelope Decay Finset Real Filter
open scoped Classical
variable {n : ℕ} {μ : ℝ} {a : KernelCost} {F G : Form LogField n}

def symmetrize (F : Form LogField n) : Form LogField n :=
  (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ •
    ∑ σ : Equiv.Perm (Fin n), ContinuousMultilinearMap.domDomCongr σ F

theorem symmetrize_eval (F : Form LogField n) (x : Fin n → LogField) :
    symmetrize F x = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) := by
  simp only [symmetrize,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.sum_apply,ContinuousMultilinearMap.domDomCongr_apply,smul_eq_mul]
  rfl

theorem symmetrize_symm (F : Form LogField n) : (symmetrize F).Symm := by
  intro σ x
  rw [symmetrize_eval,symmetrize_eval]
  exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.mulLeft σ)
    (fun τ : Equiv.Perm (Fin n) => F (x ∘ τ)))

theorem symmetrize_diag (F : Form LogField n) (x : LogField) :
    symmetrize F (fun _ => x) = F (fun _ => x) := by
  have hp : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := by positivity
  rw [symmetrize_eval]
  change _ * ∑ _σ : Equiv.Perm (Fin n), F (fun _ => x) = _
  rw [sum_const,card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ hp]

def ProbeDecay (a : KernelCost) (F : Form LogField n) : Prop :=
  ∀ z : Fin n → Component, |F (freeBasis ∘ z)| ≤ a.size * exp (-a.rate * Rooted.radius Cover.radius z)

theorem ProbeDecay.symm (h : ProbeDecay a F) : ProbeDecay a (symmetrize F) := by
  intro z
  have hp : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by positivity
  rw [symmetrize_eval,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  refine (inv_mul_le_iff₀ hp).mpr ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  apply sum_le_sum
  intro σ _
  simpa only [radius_perm,Function.comp_assoc] using h (z ∘ σ)

def entries (μ : ℝ) (F : Form LogField n) (z : Fin n → Component) : ℝ :=
  weight μ (Rooted.radius Cover.radius) z * F (freeBasis ∘ z)

def tupleCost (a : KernelCost) (μ : ℝ) (n : ℕ) : ℝ :=
  a.size * (Cover.volume ((a.rate-μ)/(n+1)) * 3)^n

theorem ProbeDecay.mass (h : ProbeDecay a F) (hm : μ < a.rate) :
    Mass (fun z => |entries μ F z|) (tupleCost a μ n) := by
  let δ := (a.rate-μ) / (n+1)
  have hd : 0 < δ := div_pos (sub_pos.mpr hm) (by positivity)
  have hδ : (n:ℝ)*δ ≤ a.rate - μ := by
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have hh := Mass.product (k := n) (F := fun _ e => exp (-δ * Cover.radius e))
    (a := fun _ => Cover.volume δ * 3) (fun _ => SlabTime.component_mass hd)
  rw [prod_const,card_univ,Fintype.card_fin] at hh
  refine (hh.scale a.nonneg).smaller (fun _ => abs_nonneg _) ?_
  intro z
  let R : ℝ := Rooted.radius Cover.radius z
  have hR : 0 ≤ R := by unfold R; positivity
  have hs : ∑ j, δ * Cover.radius (z j) ≤ (a.rate-μ)*R := by
    refine (sum_le_sum (s := univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (show (Cover.radius (z j):ℝ) ≤ R by
        exact Nat.cast_le.mpr (le_radius Cover.radius z j)) hd.le)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ hR
  rw [entries,abs_mul,weight,abs_of_pos (exp_pos _),tensor,← exp_sum]
  refine (mul_le_mul_of_nonneg_left (h z) (exp_pos _).le).trans ?_
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ a.nonneg
  rw [exp_le_exp]
  simp only [neg_mul,Finset.sum_neg_distrib]
  change μ*R + -(a.rate*R) ≤ _
  linarith only [hs]

def ProbeDecay.array (h : ProbeDecay a F) (hm : μ < a.rate) : Coeff Component n :=
  ⟨entries μ F,memℓp_gen (by simpa using (h.mass hm).summable)⟩

theorem ProbeDecay.norm_le (h : ProbeDecay a F) (hm : μ < a.rate) :
    ‖h.array hm‖ ≤ tupleCost a μ n := by
  rw [norm_array]
  exact (h.mass hm).bound

theorem ProbeDecay.symmetric (h : ProbeDecay a F) (hm : μ < a.rate) (hs : F.Symm) :
    Rooted.Symmetric (h.array hm) := by
  intro σ z
  change entries μ F (z ∘ σ) = entries μ F z
  simp only [entries,weight,radius_perm,← Function.comp_assoc,hs σ]

theorem ProbeDecay.read (h : ProbeDecay a F) (hm : μ < a.rate) (hμ : 0 < μ)
    (z : Fin n → Component) :
    form hμ 0 Cover.radius n (h.array hm) (basisField ∘ z) = F (freeBasis ∘ z) := by
  refine (probe hμ Cover.radius (h.array hm) z).trans ?_
  change entries μ F z * _ = _
  rw [entries,mul_comm,mul_left_comm,mul_inv_cancel_left₀ (weight_pos _ _ _).ne']

theorem ProbeDecay.no_tree (h : ProbeDecay a F) (hm : μ < a.rate) (z : Fin n → Component)
    (j : Fin n) (hj : onTree (z j).1) : h.array hm z = 0 := by
  change entries μ F z = 0
  have he : (freeBasis ∘ z) j = 0 := if_pos hj
  rw [entries,ContinuousMultilinearMap.map_coord_zero F j he,mul_zero]

end KS.Axial
