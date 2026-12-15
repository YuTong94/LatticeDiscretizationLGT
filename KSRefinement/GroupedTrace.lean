import KSRefinement.PreliminaryMargin
import KSRefinement.UniformTrace

/-!
# Trace comparison with a single full-group curvature requirement

The shorter preliminary groups use the proved direct margin estimate.
The localization statement for a step involves only the output width.
-/
noncomputable section
namespace KS
open Tile Trial Flat Block Grid
open scoped Classical
set_option synthInstance.maxSize 1024

def Tile.LocalStep {S : Schedule} {A : Interaction S}
    (N T i j m : ℕ) [NeZero N] [NeZero T]
    (Q : ShellChart A (i-j)) (ρ c H : ℝ) : Prop :=
  ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
    Localized S.μ (localCoupling N ρ j) H (A.atRatio (m+(i-j))) U
      (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
        (Q.minimum m U) (Q.coeffs m U)) a

namespace PhysicalParameters
variable {N T : ℕ} [NeZero N] [NeZero T] (p : PhysicalParameters N)
  {S : Schedule} {F : Interaction S} {c B q K D : ℝ} {γ : List Wilson.Rectangle}

theorem grouped_trace {i₀ : ℕ} {C δ H : ℝ}
    (hf : F.Regular)
    (hs : ∀ m, ColorInvariant S.μ (F.atRatio m))
    (hg : (charts F hf S.k).CurvatureGain)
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
    RefinementBound (fun n => (p.model.traceRatio γ n (basis n)).re) p.L p.a₀ := by
  let Q := charts F hf
  obtain ⟨n,hn⟩ := preliminary_margin N Q hc
  obtain ⟨l,hl⟩ := repeated_margin N Q hc hg
  refine p.uniform_trace (i₀ := max i₀ (max n l)) hf hs hC hδ hH
    (fun i hi => seed i ((le_max_left ..).trans hi)) ?_ ?_ hw hc
    (preliminaryWidth_ge Q hc) hB hq basis
  · intro i j hj hij hi
    exact ⟨hn i j (by omega) hij.le hi T 0,first i j (by omega) hij hi⟩
  intro j hj m
  exact ⟨hl j (by omega) T m,full j (by omega) m⟩

end PhysicalParameters
end KS
