import KSRefinement.LocalSeries

/-!
# Products of jets and evaluating a vanishing operator

If the operator vanishes at the evaluation point then the top
derivative of its input is multiplied by zero. We need smoothness
at that order but only a bound for the strictly lower orders.
-/
noncomputable section
namespace KS.Smooth
open Filter Topology Finset
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n : ℕ} {A B C D : ℝ} {x : E}

namespace AtBound
variable {f : E → F} {g : E → G} {L : E → F →L[ℝ] G}

theorem prod (hf : AtBound n f x A) (hg : AtBound n g x B) :
    AtBound n (fun y => (f y,g y)) x (max A B) := by
  have hs := hf.smooth.prodMk hg.smooth
  refine ⟨hf.nonneg.trans (le_max_left ..),hs,fun k hk =>
    Flat.multilinear_unit_bound (hf.nonneg.trans (le_max_left ..)) _ fun m hm => ?_⟩
  have h₁ : ‖iteratedFDeriv ℝ k
      ((ContinuousLinearMap.fst ℝ F G) ∘ fun y => (f y,g y)) x m‖ ≤ A := hf.apply hk hm
  have h₂ : ‖iteratedFDeriv ℝ k
      ((ContinuousLinearMap.snd ℝ F G) ∘ fun y => (f y,g y)) x m‖ ≤ B := hg.apply hk hm
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _ hs (by exact_mod_cast hk)] at h₁ h₂
  exact norm_prod_le_iff.mpr ⟨h₁.trans (le_max_left ..),h₂.trans (le_max_right ..)⟩

theorem linear (hf : AtBound n f x A) (T : F →L[ℝ] G) (ht : ‖T‖ ≤ B) :
    AtBound n (fun y => T (f y)) x (B*A) := by
  have hb := (norm_nonneg _).trans ht
  refine ⟨mul_nonneg hb hf.nonneg,T.contDiff.contDiffAt.comp _ hf.smooth,fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (T ∘ f) x‖ ≤ _
  rw [T.iteratedFDeriv_comp_left hf.smooth (by exact_mod_cast hk)]
  exact (T.norm_compContinuousMultilinearMap_le _).trans
    (mul_le_mul ht (hf.estimate k hk) (norm_nonneg _) hb)

theorem evaluate (hL : AtBound n L x A) (hf : ContDiffAt ℝ n f x) (hb : 0 ≤ B)
    (he : L x ≠ 0 → ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    (hd : ∀ j, j < n → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    AtBound n (fun y => L y (f y)) x (2^n * A * B) := by
  have ha := hL.nonneg
  have hg := hL.smooth.clm_apply hf
  refine ⟨by positivity,hg,fun k hk => ?_⟩
  obtain ⟨s,hs,h₁⟩ := hL.smooth.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,h₂⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨w,hw,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  have h1 := h₁.mono (show w ⊆ s from fun y hy => (hw hy).1)
  have h2 := h₂.mono (show w ⊆ t from fun y hy => (hw hy).2)
  have hu := ho.uniqueDiffOn (𝕜 := ℝ)
  have hkn : (k : WithTop ℕ∞) ≤ n := by exact_mod_cast hk
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hg.of_le hkn) hx]
  let J := ContinuousLinearMap.id ℝ (F →L[ℝ] G)
  refine (J.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one h1 h2 hu hx hkn
    ContinuousLinearMap.norm_id_le).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k+1), (k.choose i : ℝ) * A * B := by
      refine sum_le_sum fun i hi => ?_
      have hik := Nat.le_of_lt_succ (mem_range.mp hi)
      have hil := hik.trans hk
      have hki := (Nat.sub_le k i).trans hk
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (hL.lower hil).smooth hx,
        iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast hki)) hx]
      by_cases hz : i = 0 ∧ L x = 0
      · rw [hz.1,norm_iteratedFDeriv_zero,hz.2,norm_zero,mul_zero,zero_mul]
        positivity
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hL.estimate _ hil) (by positivity)) _
        (norm_nonneg _) (by positivity)
      rcases hki.eq_or_lt with hj|hj
      · rw [hj]
        exact he (fun h => hz ⟨by omega,h⟩)
      exact hd _ hj
    _ = 2^k * A * B := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      rfl
    _ ≤ _ := by gcongr; norm_num

theorem clm_apply (hL : AtBound n L x A) (hf : AtBound n f x B) :
    AtBound n (fun y => L y (f y)) x (2^n * A * B) :=
  hL.evaluate hf.smooth hf.nonneg (fun _ => hf.estimate _ le_rfl)
    (fun _ hj => hf.estimate _ hj.le)

theorem apply_vanishing (hL : AtBound n L x A) (h0 : L x = 0) (hf : ContDiffAt ℝ n f x)
    (hb : 0 ≤ B) (hd : ∀ j, j < n → ‖iteratedFDeriv ℝ j f x‖ ≤ B) :
    AtBound n (fun y => L y (f y)) x (2^n * A * B) :=
  hL.evaluate hf hb (fun h => (h h0).elim) hd

end AtBound
end KS.Smooth
