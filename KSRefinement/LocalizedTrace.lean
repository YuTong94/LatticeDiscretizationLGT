import KSRefinement.NonlinearMargin

/-!
# Grouped trace comparison using the proved nonlinear curvature gain
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid Filter
open scoped Classical
set_option synthInstance.maxSize 1024

theorem Block.Schedule.sufficient {c : ℝ} (hc : SlabTime.Short c) (k₀ : ℕ) :
    ∃ S : Schedule, S.c = c ∧ k₀ ≤ S.k ∧ SufficientGroup S.c S.k := by
  obtain ⟨k,⟨hk,hk'⟩,hg⟩ := (((eventually_gt_atTop (0:ℕ)).and (eventually_ge_atTop k₀)).and
    (sufficient_group hc.1)).exists
  have hp := SlabTime.exponent_pos hc.1
  exact ⟨⟨c,k,SlabTime.exponent c/4,hc,hk,by positivity,by linarith⟩,rfl,hk',hg⟩

namespace PhysicalParameters
variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem localized_trace {i₀ : ℕ} {C δ H : ℝ}
    (hf : F.Regular)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hk : SufficientGroup S.c S.k)
    (hC : 0 ≤ C) (hδ : 0 < δ) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = preliminaryWidth (charts F hf) c →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (first : ∀ i j, i₀ ≤ j → j < i → i < j+S.k →
      LocalStep N T i j 0 (charts F hf (i-j)) (p.G*p.L) c H)
    (full : ∀ j ≥ i₀, ∀ m,
      LocalStep N T (j+S.k) j m (charts F hf (j+S.k-j)) (p.G*p.L) c H)
    (hw : p.model.Success T γ F (p.G*p.L) c (preliminaryWidth (charts F hf) c) B q K D)
    (hc : 0 < c) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ :=
  p.grouped_trace hf hs ((charts F hf S.k).curvature_gain hf hs hk)
    hC hδ hH seed first full hw hc hB hq basis

end PhysicalParameters
end KS
