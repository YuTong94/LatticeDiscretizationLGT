import KSRefinement.ClusterMaps

/-!
# Completeness of the diameter norm on the infinite cover

The elementary finite-sum characterization of the norm passes to a
pointwise limit. No finite-volume extension constant is needed.
-/

noncomputable section
namespace KS.Cluster
open Filter Topology Rooted
open scoped Classical

variable {X I : Type} [Fintype I] [Nonempty I] {D : Distance X} {μ A : ℝ}

omit [Nonempty I] in
theorem Bound.limit {u : ℕ → Array X I} {f : Array X I}
    (h : ∀ᶠ n in atTop, Bound D μ (u n) A)
    (he : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) : Bound D μ f A := by
  obtain ⟨_,h₀⟩ := h.exists
  refine ⟨h₀.nonneg,fun i a => Mass.of_sums (D.pin_nonneg _ _ _ _) fun s => ?_⟩
  have hh (x : I → X) :
      Tendsto (fun n => D.pin μ (u n) i a x) atTop (𝓝 (D.pin μ f i a x)) := by
    by_cases hx : x i = a
    · simp only [Distance.pin,ite_eq_left hx]
      exact tendsto_const_nhds.mul (he x).abs
    simp only [Distance.pin,ite_eq_right hx]
    exact tendsto_const_nhds
  apply le_of_tendsto (tendsto_finsetSum s (fun x _ => hh x))
  exact h.mono fun n hn => (hn.mass i a).finset s

namespace Kernel

private theorem cauchy_at {f : ℕ → Kernel D μ I} (hf : CauchySeq f) (x : I → X) :
    CauchySeq (fun n => (f n).val x) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hf _ (mul_pos (D.positive μ x) hε)
  refine ⟨N,fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ (D.positive μ x).le
  exact ((f m - f n).bounded.entry (Classical.choice ‹Nonempty I›) x).trans_lt
    ((dist_eq_norm _ _).symm.trans_lt (h m hm n hn))

instance : CompleteSpace (Kernel D μ I) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro f hf
  choose g hg using fun x => cauchySeq_tendsto_of_complete (cauchy_at hf x)
  have close (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, Bound D μ ((f n).val - g) ε := by
    obtain ⟨N,h⟩ := Metric.cauchySeq_iff.mp hf ε hε
    filter_upwards [eventually_ge_atTop N] with n hn
    refine Bound.limit (u := fun m => (f n - f m).val) ?_
      (fun x => tendsto_const_nhds.sub (hg x))
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (f n - f m).bounded.mono ((dist_eq_norm _ _).symm.trans_le (h n hn m hm).le)
  obtain ⟨n,hn⟩ := (close 1 one_pos).exists
  have hb := (f n).bounded.add (hn.scale (-1))
  rw [neg_one_smul,← sub_eq_add_neg,sub_sub_cancel] at hb
  refine ⟨mk g hb,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [close (ε/2) (half_pos hε)] with m hm
  rw [dist_eq_norm]
  exact (norm_le hm).trans_lt (half_lt_self hε)

end Kernel
end KS.Cluster
