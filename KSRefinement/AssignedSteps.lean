import KSRefinement.AssignedSegments

/-!
# One bound for the preliminary and repeated groups

The short initial steps start from ratio one. The full group is also
tested at every later ratio. No matching condition is needed for the
unused combinations.
-/
noncomputable section
namespace KS.Tile
open Axial Trial Block Grid Finset Filter Topology
open scoped Classical
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k : ℕ} {ρ c : ℝ}

def ShellChart.Matches (Q : ShellChart A k) : Prop :=
  ∃ (Y : ShellChart.Assignment S) (s C : ℝ),
    Nonempty (Q.Balance Y) ∧ Nonempty (ShellChart.CoverControl Y) ∧ ShellChart.BackgroundBounds Y s C ∧
    ∀ m, m = 0 ∨ k = S.k → Y.Identifies m (A.atRatio (m+k))

theorem assigned_steps (N : ℕ) [NeZero N] (hA : A.Regular)
    (hs : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hy : ∀ k, 0 < k → k ≤ S.k → (charts A hA k).Matches)
    (hr : 0 < ρ) (hc : 0 < c) :
    ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ j ≥ n, ∀ i, j < i → i ≤ j+S.k →
      ∀ T, ∀ [NeZero T], ∀ m, m = 0 ∨ i-j = S.k → ∀ D ≥ B,
        LocalStep N T i j m (charts A hA (i-j)) ρ c D := by
  have hh (k : ℕ) (hp : 0 < k) (hk : k ≤ S.k) :
      ∃ (n : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ j ≥ n, ∀ i, j ≤ i → i-j = k →
      ∀ T, ∀ [NeZero T], ∀ m, m = 0 ∨ k = S.k → ∀ D ≥ B,
        ∃ a : Point (N*2^j) (T*2^j) → ℕ → ℝ,
          ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
          let Q := charts A hA k
          Localized S.μ (localCoupling N ρ j) D (A.atRatio (m+k)) U
            (Shell.rescaleEnergy (localCoupling N ρ i) (localCoupling N ρ j)
              (Q.minimum m U) (Q.coeffs m U)) a := by
    obtain ⟨Y,s,C,⟨b⟩,⟨H⟩,hb,hm⟩ := hy k hp hk
    obtain ⟨n,B,hB,h⟩ := hb.localized H b hA (charts_adequate A hA k) N hr hc
    exact ⟨n,B,hB,fun j hj i hij hi T _ m hstep => h j hj i hij hi T m (hs m) (hm m hstep)⟩
  choose! n B hB h using hh
  let I := range (S.k+1)
  have hI : I.Nonempty := ⟨S.k,mem_range.mpr (Nat.lt_succ_self _)⟩
  refine ⟨I.sup n,I.sup' hI B,(hB S.k S.steps le_rfl).trans
    (le_sup' B (mem_range.mpr (Nat.lt_succ_self _))),?_⟩
  intro j hj i hij hi T _ m hm D hD
  have he : i-j ∈ I := mem_range.mpr (by omega)
  exact h (i-j) (by omega) (by omega) j ((le_sup he).trans hj) i hij.le rfl T m hm D
    ((le_sup' B he).trans hD)

end KS.Tile
