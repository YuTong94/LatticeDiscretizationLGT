import KSRefinement.UniformStep

/-!
# Trace refinement with the shell derivative estimates discharged
-/
noncomputable section
namespace KS.PhysicalParameters
open Tile Trial Block
set_option synthInstance.maxSize 1024

variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c b B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem uniform_trace {i₀ : ℕ} {C δ H : ℝ}
    (hf : F.Regular)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hC : 0 ≤ C) (hδ : 0 < δ) (hH : 0 ≤ H)
    (seed : ∀ n ≥ i₀, ∀ w, w = c ∨ w = b →
      Nonempty (SeedData p T n S.μ F.atRatio w C δ H))
    (first : ∀ i j, i₀ ≤ j → j < i → i < j+S.k →
      MarginAndLocalization N T i j 0 (charts F hf (i-j)) (p.G*p.L) b c H)
    (full : ∀ j ≥ i₀, ∀ m,
      MarginAndLocalization N T (j+S.k) j m (charts F hf (j+S.k-j)) (p.G*p.L) c c H)
    (hw : p.model.Success T γ F (p.G*p.L) c b B q K D)
    (hc : 0 < c) (hb : c ≤ b) (hB : 0 ≤ B) (hq : 0 < q)
    (basis : ∀ n, HilbertBasis ℕ ℂ (p.model.Space n)) :
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  obtain ⟨M,hM,n,hn⟩ := physical_perturbation N F hf (charts F hf) (charts_adequate F hf) hc
  refine p.concrete_trace (i₀ := max i₀ n) hf (charts F hf) hs hC hδ hM hH
    (fun i hi => seed i ((le_max_left ..).trans hi)) ?_ ?_ hw hc hb hB hq basis
  · intro i j hj hij hi
    obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
    exact (first i j hj' hij hi).step (hn j hj'' (i-j) (by omega) T 0)
  intro j hj m
  obtain ⟨hj',hj''⟩ := max_le_iff.mp hj
  exact (full j hj' m).step (hn j hj'' _ (by omega) T m)

end KS.PhysicalParameters
