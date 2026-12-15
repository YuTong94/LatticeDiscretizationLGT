import KSRefinement.FiniteBarrier

/-!
# A short-interval maximum estimate for forcing affine in the maximum
-/
noncomputable section
namespace KS
open Set Filter Topology
open scoped Classical
variable {I : Type} [Finite I] {f : ℝ → I → ℝ} {a b s t B D : ℝ}
variable {C K : ℝ}

theorem affine_maximum (hab : a ≤ b) (hc : ∀ i, ContinuousOn (fun t => f t i) (Icc a b))
    (h₀ : ∀ i, f a i ≤ K) (hK : 0 ≤ K)
    (hd : ∀ t ∈ Ioc a b, ∀ i, (∀ j, f t j ≤ f t i) →
      ∃ v, HasDerivAt (fun t => f t i) v t ∧ v ≤ D + C * f t i)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (h₁ : b-a ≤ 1) (h₂ : C*(b-a) ≤ 1/2) (i : I) :
    f b i ≤ 2*(1+K+D) := by
  let M := 2*(1+K+D)
  have hm : 0 ≤ M := by unfold M; positivity
  have hi (j : I) : f a j < M := by unfold M; linarith [h₀ j]
  have he (u : ℝ) (hu : u ∈ Ioc a b)
      (he : ∀ t ∈ Icc a u, ∀ j, f t j ≤ M) (j : I) : f u j < M := by
    have ha (t : ℝ) (ht : t ∈ Ioc a u) (k : I) (hk : ∀ l, f t l ≤ f t k) :
        ∃ v, HasDerivAt (fun t => f t k) v t ∧ v ≤ D + C*M := by
      obtain ⟨v,hv,hv'⟩ := hd t ⟨ht.1,ht.2.trans hu.2⟩ k hk
      exact ⟨v,hv,hv'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (he t ⟨ht.1.le,ht.2⟩ k) hC))⟩
    apply (finite_maximum hu.1.le (fun k => (hc k).mono (Icc_subset_Icc_right hu.2))
      h₀ ha j).trans_lt
    have hle := sub_le_sub_right hu.2 a
    have hw := mul_le_mul_of_nonneg_left hle (add_nonneg hD (mul_nonneg hC hm))
    have hq := mul_le_mul_of_nonneg_right h₂ hm
    have hr := mul_le_mul_of_nonneg_left h₁ hD
    apply lt_of_le_of_lt (add_le_add le_rfl hw)
    rw [add_mul,mul_right_comm C]
    unfold M at *
    linarith only [hq,hr]
  exact (finite_barrier hc hi he b (right_mem_Icc.mpr hab) i).le

end KS
