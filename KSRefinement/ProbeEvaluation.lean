import KSRefinement.ProbeArray

/-!
# Evaluation of extracted Taylor arrays

Each local logarithm field admits a finite expansion in the unrestricted
basis and in its axial projection, with the same scalar coefficients.
Multilinearity then extends the probe formula to all local arguments.
-/
noncomputable section
namespace KS.Axial
open Cover Rooted Envelope Decay Finset Real Filter
open scoped Classical
variable {n : ℕ} {μ : ℝ} {a : KernelCost} {F G : Form LogField n}

theorem finite_components (r : ℝ) :
    {e : Component | (Cover.radius e : ℝ) ≤ r}.Finite := by
  have ht := (SlabTime.component_mass zero_lt_one).summable.tendsto_cofinite_zero
  have hf := mem_cofinite.mp (ht.eventually_lt_const (exp_pos (-r)))
  refine hf.subset ?_
  intro e he
  change ¬ exp (-1 * (Cover.radius e:ℝ)) < exp (-r)
  rw [exp_lt_exp,neg_one_mul,neg_lt_neg_iff]
  exact not_lt.mpr he

theorem LocalField.expand {x : LogField} (h : LocalField x) :
    ∃ t : Finset Component, (∑ e ∈ t, x e • basisField e) = x ∧
      (∑ e ∈ t, x e • freeBasis e) = x := by
  obtain ⟨hi,r,hr⟩ := h
  let t := (finite_components r).toFinset
  have he : (∑ e ∈ t, x e • basisField e) = x := by
    apply lp.ext
    funext i
    change Rooted.proj i _ = x i
    rw [map_sum]
    rw [sum_eq_single i]
    · change x i * (basisField i i) = x i
      simp [basisField,lp.single_apply_self]
    · intro j _ hj
      change x j * (basisField j i) = 0
      rw [basisField,lp.single_apply_ne _ _ _ (Ne.symm hj),mul_zero]
    intro hi'
    have hi'' : ¬ (Cover.radius i:ℝ) ≤ r := by simpa [t] using hi'
    rw [hr i (not_le.mp hi''),zero_smul,map_zero]
  refine ⟨t,he,Eq.trans (sum_congr rfl ?_) he⟩
  intro e _
  unfold freeBasis
  split
  · rename_i h
    rw [hi e h,zero_smul,zero_smul]
  rfl

theorem ProbeDecay.evaluate (h : ProbeDecay a F) (hm : μ < a.rate) (hμ : 0 < μ)
    {x : Fin n → LogField} (hx : ∀ i, LocalField (x i)) :
    form hμ 0 Cover.radius n (h.array hm) x = F x := by
  choose t ht hu using fun i => (hx i).expand
  have h₁ : (fun i => ∑ e ∈ t i, x i e • basisField e) = x := funext ht
  have h₂ : (fun i => ∑ e ∈ t i, x i e • freeBasis e) = x := funext hu
  let L := form hμ 0 Cover.radius n (h.array hm)
  refine (congrArg L h₁.symm).trans (Eq.trans ?_ (congrArg F h₂))
  rw [L.map_sum_finset (α := fun _ => Component) (fun i e => x i e • basisField e) t,
    F.map_sum_finset (α := fun _ => Component) (fun i e => x i e • freeBasis e) t]
  refine sum_congr rfl fun z _ => ?_
  exact (L.map_smul_univ (fun i => x i (z i)) (basisField ∘ z)).trans
    ((congrArg ((∏ i, x i (z i)) • ·) (h.read hm hμ z)).trans
      (F.map_smul_univ (fun i => x i (z i)) (freeBasis ∘ z)).symm)

theorem ProbeDecay.diagonal (h : ProbeDecay a F) (hm : μ < a.rate) (hμ : 0 < μ)
    {x : LogField} (hx : LocalField x) :
    form hμ 0 Cover.radius n (h.symm.array hm) (fun _ => x) = F (fun _ => x) :=
  (h.symm.evaluate hm hμ (fun _ => hx)).trans (symmetrize_diag F x)

end KS.Axial
