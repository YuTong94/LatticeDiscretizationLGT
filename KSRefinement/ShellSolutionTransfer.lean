import KSRefinement.BoxSolution

/-!
# Comparison on the entire domain used by the shell

The equation for each argument comes from the classical energy well.
The smaller radius in the coarea chart gives the weighted contraction.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Cover Grid Cube Axial Decay Real Finset Block Box
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {A : Interaction S} {N T M P k m : ℕ}
  [NeZero N] [NeZero T] [NeZero M] [NeZero P] {U : SpaceTime N T} {W : SpaceTime M P}
  {z : Point N T} {y : Point M P} {R η C L : ℝ}
  {x : Source N T k → ℝ} {w : Source M P k → ℝ} (Q : ShellChart A k)

theorem inside_norm (hu : Q.near U) (hx : Q.Inside m U x) : ‖x‖ ≤ 2*Q.d.a := by
  have h := (Q.center_control hu m).1.minimum.interior
  have hd : ‖x-Q.center m U‖ < Q.d.a := lt_trans hx (Q.domain_lt.trans Q.d.window.inside)
  linarith [norm_sub_norm_le x (Q.center m U)]

theorem center_inside (m : ℕ) (U : SpaceTime N T) : Q.Inside m U (Q.center m U) := by
  rw [Inside,sub_self,norm_zero]
  exact Q.domainRadius_pos

theorem solution_eq (hu : Q.near U) (hx : Q.Inside m U x) :
    ‖Q.solution U x‖ ≤ Q.R.r ∧ Flat.hard N T k (lift U) (Q.solution U x) = 0 ∧
      hardKernel N T k (lift U) *ᵥ Q.solution U x = hardKernel N T k (lift U) *ᵥ x := by
  have hs := (Q.center_control hu m).1.solve x (Q.inside_norm hu hx)
  have ht := (Q.solution_small hu hx).trans Q.R.valid.size.outer
  refine ⟨ht,(Q.chart_lift hu).exact _ ht |>.mpr ?_,?_⟩
  · have he := hs.exact
    rw [readB,coarseField,(Torus.chart _ _).pack_read] at he
    rwa [solution,readB,coarseField,(Torus.chart _ _).pack_read]
  have he := hs.kernel
  rw [readB,coarseField,(Torus.chart _ _).pack_read] at he
  rwa [solution,readB,coarseField,(Torus.chart _ _).pack_read]

theorem solution_transfer (hu : Q.near U) (hv : Q.near W)
    (hU : BaseRows N T k C (lift U)) (hW : BaseRows M P k C (lift W)) (hc : 0 < C)
    (hx : Q.Inside m U x) (hw : Q.Inside m W w)
    (hz : Box.Fits N T R) (hy : Box.Fits M P R) (he : Agrees z y R (lift U) (lift W))
    (hη : 0 ≤ η) (hl : η ≤ 1) (hm : η ≤ Q.R.η) (hL : 0 ≤ L)
    (hi : InteriorError (finePos N T k) (Flat.position z) R η L
      (x - (fineMap k z y hz hy).mat *ᵥ w)) :
    InteriorError (finePos N T k) (Flat.position z) R η
      (solveCost η C Q.R.C (2*Q.d.a) Q.R.r L)
      (Q.solution U x - (fineMap k z y hz hy).mat *ᵥ Q.solution W w) := by
  obtain ⟨hx',ha,hb⟩ := Q.solution_eq hu hx
  obtain ⟨hw',ha',hb'⟩ := Q.solution_eq hv hw
  exact he.solve hz hy (repeats _) (repeats _) hU hW (Q.chart_lift hu) (Q.chart_lift hv)
    hη hl hm hc hL hx' hw' (Q.inside_norm hv hw) ha ha' hb hb' hi

end KS.Tile.ShellChart
