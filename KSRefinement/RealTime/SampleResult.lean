import KSRefinement.RealTime.SampleRate
import KSRefinement.RealTime.Increment
import KSRefinement.RealTime.TraceBounds

/-!
# Physical refinement by the common-sample construction
-/
noncomputable section
namespace KS.RealTime
open Filter Real Wilson
set_option synthInstance.maxSize 4096
variable {N m : ℕ} [NeZero N] (p : PhysicalParameters N) (γ : Fin m → Rectangle)

/-- The sample counts of §6 give the all-finer estimate for the physical
correlation with no extra hypotheses on time regularity. -/
theorem refinement : Refines N (value p γ) := by
  obtain ⟨T,hT,ht⟩ := p.short_eventually.exists
  let : NeZero T := ⟨hT.ne'⟩
  obtain ⟨R,_⟩ := p.trajectory_exists ht 0
  obtain ⟨u₀,h₀,hu,h⟩ := time_modulus R γ
  have hd := half_pos timeExponent_pos
  obtain ⟨D,A,hD,hA,hgrid⟩ := common_grid R γ m zero_le_two hd hu
    (by rw [mul_div_cancel₀ _ two_ne_zero]; exact h)
  intro H hH
  obtain ⟨C,c,hC,hc,hcmp⟩ := Sampling.ordered_samples (Fin m) m hD hH h₀ hA zero_lt_one hd
    (show 0 ≤ 3*(m:ℝ)*2+1 by positivity) (show (0:ℝ) < 1/128 by norm_num)
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hgrid,(level_top N).eventually hcmp] with n hn he n' hn' t ht
  obtain ⟨δ,hδ,hf,hdata⟩ := hn
  exact he δ _ _ hδ hf (hdata n' hn') _ (orderedList_length t) (orderedList_window ht)

end KS.RealTime
