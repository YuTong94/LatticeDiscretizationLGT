import KSRefinement.PreliminaryRadius

/-!
# The plaquette margin at the minimum for all preliminary steps

The proof uses only the rough energy estimate, allowing a fixed
enlargement at the microscopic end of the first grouped step.
-/
noncomputable section
namespace KS.Tile
open Flat Trial Block Grid Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T i j k : ℕ} [NeZero N] [NeZero T]
    {b c δ ε : ℝ}

theorem ShellChart.rough_margin (Q : ShellChart A k) (m : ℕ) (U : SpaceTime N T)
    (hd : 0 ≤ δ) (hs : δ ≤ Q.d.c) (hu : Axial.Regular δ (lift U))
    (he : Q.roughCost*δ ≤ ε/2) : Q.margin m U ε := by
  have hv := Q.center_valid m hd hs hu
  have hh : Axial.Regular δ (coarseField (readB U)) := by
    rw [readB,coarseField,(Torus.chart _ _).pack_read]
    exact hu
  apply (background_regular hh hd (hv.1.free_size Q.d.bound.le)).weaken
  refine le_trans ?_ he
  unfold roughCost
  exact le_of_eq (by ring)

theorem preliminary_margin (N : ℕ) [NeZero N] (Q : ∀ k, ShellChart A k) (hc : 0 < c) :
    ∃ n : ℕ, ∀ i j, n ≤ j → j ≤ i → i < j+S.k → ∀ T, ∀ [NeZero T], ∀ m,
      ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
        (Q (i-j)).margin m U (chordScale N i (preliminaryWidth Q c)) := by
  let K := range S.k
  have hK : K.Nonempty := ⟨0,mem_range.mpr S.steps⟩
  let s := K.inf' hK (fun k => (Q k).d.c)
  have hs : 0 < s := (lt_inf'_iff hK).mpr (fun k _ => (Q k).d.tolerance)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((chordScale_zero N c).eventually (ge_mem_nhds hs))
  refine ⟨n,?_⟩
  intro i j hj hji hij T _ m U hu
  have hl : i-j ∈ K := mem_range.mpr (by omega)
  have hh : s ≤ (Q (i-j)).d.c := inf'_le (fun k => (Q k).d.c) hl
  have hd := chordScale_pos N j hc
  exact (Q (i-j)).rough_margin m U hd.le ((hn j hj).trans hh)
    (Cube.belongs hd (chordScale_sq N j hc).le hu) (preliminary_scale Q hc hji hij)

/-- The full group must improve the curvature by at least the factor
needed for identical cost thresholds at the two physical scales. -/
def ShellChart.CurvatureGain (Q : ShellChart A k) :=
  ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
    ∀ δ : ℝ, 0 < δ → δ ≤ s → Axial.Regular δ (lift U) →
      Q.margin m U (δ / chordLoss k)

theorem repeated_margin (N : ℕ) [NeZero N] (Q : ∀ k, ShellChart A k) (hc : 0 < c)
    (hg : (Q S.k).CurvatureGain) :
    ∃ n : ℕ, ∀ j ≥ n, ∀ T, ∀ [NeZero T], ∀ m, ∀ U ∈ support (N*2^j) (T*2^j) (width N j c),
      (Q (j+S.k-j)).margin m U (chordScale N (j+S.k) c) := by
  obtain ⟨s,hs,h⟩ := hg
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((chordScale_zero N c).eventually (ge_mem_nhds hs))
  refine ⟨n,?_⟩
  intro j hj T _ m U hu
  have hd := chordScale_pos N j hc
  have he : chordScale N (j+S.k) c = chordScale N j c / chordLoss S.k := by
    rw [eq_div_iff (chordLoss_pos _).ne',mul_comm,chordScale_shift N j S.k hc]
  rw [Nat.add_sub_cancel_left,he]
  exact h _ _ m U _ hd (hn j hj) (Cube.belongs hd (chordScale_sq N j hc).le hu)

end KS.Tile
