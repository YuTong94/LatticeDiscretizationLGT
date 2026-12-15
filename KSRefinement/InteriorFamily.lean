import KSRefinement.InteriorSequence

/-!
# Uniform derivatives in a family of growing volumes

Each function may choose a different predecessor in the smaller
volume. Only exponential accuracy of the approximation is required.
The bound is uniform over the entire family and the volume index.
-/
noncomputable section
namespace KS.Smooth
open Decay Real Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : ℕ → ℝ} {r R : ℝ}

theorem interior_family (n : ℕ) (a : KernelCost) (hr : r < R) (hu : Subexponential u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : ℕ → (E → ℝ) → Prop,
      (∀ i f, P i f → ∀ x, ‖x‖ < R → AtBound (n+1) f x (u i)) →
      (∀ i f, P (i+1) f → ∃ g, P i g ∧ ∀ x, ‖x‖ < R →
        ‖f x - g x‖ ≤ a.size * exp (-a.rate*i)) →
      ∀ i f, P i f → ∀ x, ‖x‖ < r → AtBound n f x C := by
  obtain ⟨b,hb⟩ := interpolated_sequence (E := E) n a hr ((hu.shift 1).add hu)
  let v := fun i : ℕ => b.size * exp (-b.rate*i)
  have hs : Summable v := (Subexponential.const b.nonneg).summable _ b.pos
  have hv (i) : 0 ≤ v i := mul_nonneg b.nonneg (exp_pos _).le
  refine ⟨u 0 + ∑' i, v i,add_nonneg (hu.nonneg _) (tsum_nonneg hv),?_⟩
  intro P h hp i f hf x hx
  suffices H : AtBound n f x (u 0 + ∑ j ∈ range i, v j) from
    H.mono (add_le_add le_rfl (hs.sum_le_tsum _ (fun j _ => hv j)))
  induction i generalizing f with
  | zero => simpa using (h 0 f hf x (hx.trans hr)).lower (Nat.le_succ n)
  | succ i ih =>
    obtain ⟨g,hg,he⟩ := hp i f hf
    have hd := hb i (fun y => f y - g y)
      (fun y hy => (h (i+1) f hf y hy).sub (h i g hg y hy)) he x hx
    rw [sum_range_succ,← add_assoc,add_comm _ (v i)]
    simpa only [sub_add_cancel] using hd.add (ih g hg)

end KS.Smooth
