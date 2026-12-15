import KSRefinement.RecoveryStep

/-!
# Uniform bounds for both types of physical grouped step
-/
noncomputable section
namespace KS.Tile
open Flat Axial Grid Trial Block Cube Wilson MeasureTheory ProbabilityTheory
open scoped Classical Matrix ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m i j : ℕ} [NeZero N] [NeZero T]
  {U : States N T j} {Q : ShellChart A k}
  {b c δ ε t z ρ d₀ s τ L : ℝ}

open Filter Topology

structure RecoveryBounds (N : ℕ) [NeZero N] (A : Interaction S) (hA : A.Regular) (ρ c : ℝ) where
  z : ℝ
  d₀ : ℝ
  L : ℝ
  first : ℕ
  box : 0 < z
  small : 0 < d₀
  cost : 0 ≤ L
  step : ∀ i j, first ≤ j → ∀ hij : j < i, ∀ m w,
    (i < j+S.k ∧ w = preliminaryWidth (charts A hA) c) ∨ (i = j+S.k ∧ w = c) →
    ∀ T, ∀ [NeZero T], KernelEstimate N T hij.le m (charts A hA (i-j))
      ρ (width N i w) (width N j c) z d₀ L

theorem recovery_bounds (N : ℕ) [NeZero N] (hA : A.Regular)
    (hcolor : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hk : SufficientGroup S.c S.k) (hr : 0 < ρ) (hc : 0 < c) :
    Nonempty (RecoveryBounds N A hA ρ c) := by
  let Q := charts A hA
  let b := preliminaryWidth Q c
  have hb : c ≤ b := preliminaryWidth_ge Q hc
  obtain ⟨p,hp⟩ := preliminary_margin N Q hc
  obtain ⟨r,hg⟩ := repeated_margin N Q hc ((Q S.k).curvature_gain hA hcolor hk)
  obtain ⟨z,hz,e,he⟩ := common_shell N S.k (fun k => (Q k).P) hr hc hb
  obtain ⟨s,τ,a,L,hs,hτ,ha,hL,h⟩ := common_recovery N hA Q (charts_adequate A hA) hr hz
  obtain ⟨u,hu⟩ := small_coupling N ρ hτ
  obtain ⟨d,hd⟩ := eventually_atTop.mp ((width_radius N S.k (fun k => (Q k).R) b).and
    (width_radius N S.k (fun k => (Q k).R) c))
  obtain ⟨f,hf⟩ := eventually_atTop.mp
    (((chordScale_zero N b).eventually (ge_mem_nhds hs)).and
      ((chordScale_zero N c).eventually (ge_mem_nhds hs)))
  refine ⟨⟨z,a,L,p+r+e+u+d+f,hz,ha,hL,?_⟩⟩
  intro i j hj hij m w hw T _
  have hi : i ≤ j+S.k := by rcases hw with h|h <;> omega
  have hi' : i-j ≤ S.k := by omega
  have hw' : w = b ∨ w = c := hw.imp And.right And.right
  have hpos : 0 < w := hc.trans_le (hw'.elim (fun h => hb.trans_eq h.symm) (fun h => h.ge))
  have hs' : chordScale N i w ≤ s ∧ 2*width N i w ≤ (Q (i-j)).R.σ^2 := by
    rcases hw' with rfl|rfl
    · exact ⟨(hf i (by omega)).1,(hd i (by omega)).1 _ hi'⟩
    exact ⟨(hf i (by omega)).2,(hd i (by omega)).2 _ hi'⟩
  refine ShellChart.kernel_estimate N T hij.le (Q (i-j)) (h _ hi') hi (hcolor m) hr
    (hu i (by omega)) (hf j (by omega)).2 hs'.1 hs'.2 ((hd j (by omega)).2 _ hi') ?_
  intro W hW
  refine ShellChart.step_window _ hc hpos (he i j (by omega) hij.le hi' w hw') hW ?_
  rcases hw with ⟨hi,rfl⟩|⟨rfl,rfl⟩
  · exact hp i j (by omega) hij.le hi T m W hW
  exact hg j (by omega) T m W hW

end KS.Tile
