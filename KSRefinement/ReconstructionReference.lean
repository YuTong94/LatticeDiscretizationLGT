import KSRefinement.ReconstructionNoise

/-!
# Translating a common reference link in the logarithm chart
-/
noncomputable section
namespace KS
open Wilson Axial Filter Topology Metric Flat Grid Cover Cube
open scoped Classical

theorem Cube.move_lipschitz (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : SU2, ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r →
      ‖move g u - move g v‖ ≤ C * ‖u-v‖ := by
  let F := fun (p : Q × Color) (x : Color) (j : Fin 3) => component j ((rotate x : Q)*p.1)
  have hc : ContDiff ℝ 1 (Function.uncurry F) := by
    have hr : ContDiff ℝ 1 (fun v => (rotate v : Q)) :=
      contDiff_iff_contDiffAt.mpr (Flat.rotate_smooth 1)
    exact contDiff_pi.mpr fun j => (component_smooth j 1).comp
      ((hr.comp contDiff_snd).mul (contDiff_fst.comp contDiff_fst))
  have hd : Continuous (fun p => fderiv ℝ (F p) p.2) :=
    Continuous.fderiv hc continuous_snd le_rfl
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Q × Color) (max 1 r)).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max C 0,le_max_right ..,fun g u v hu hv => ?_⟩
  refine (convex_closedBall (0:Color) r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => move_deriv g x) ?_ (mem_closedBall_zero_iff.mpr hv) (mem_closedBall_zero_iff.mpr hu)
  intro x hx
  have h : ((g:Q),x) ∈ closedBall (0:Q × Color) (max 1 r) := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Block.norm_unit]
    exact max_le_max le_rfl (mem_closedBall_zero_iff.mp hx)
  exact (hC _ h).trans (le_max_left ..)

namespace Tile.Box
open ShellChart
variable {N T M P k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {z : Point N T} {y : Point M P} {R : ℝ} {U : SpaceTime N T} {W : SpaceTime M P}

theorem central_ref (h : Agrees z y R (lift U) (lift W)) (hr : 0 ≤ R)
    {i : Source N T k} (hi : pairRoot N T k i = z) :
    sampledRef N T k (lift U) i.1 =
      sampledRef M P k (lift W) (copyFree k z y i.1) := by
  have hw : pairRoot M P k (copyAxis k z y i) = y := by
    rw [pairRoot_copy,hi,copy_center]
  have hc : ∀ a, oriented U z a = oriented W y a := by
    intro a
    have he := h (0,a) (by change ((0:ℕ):ℝ) ≤ R; simpa using hr)
    simpa only [Binary.translate,shift_apply,add_zero,lift,project_site] using he
  have ho := (copyFine_parts k z y i.1.val.1).2
  unfold residueAt at ho
  have hu : project N T (cell (2^k) (site i.1.val.1)) = z := hi
  have hv : project M P (cell (2^k) (site (copyFine k z y i.1.val.1))) = y := hw
  simp only [sampledRef,Cube.reference,copyFree,crosses,ho,lift,hu,hv,hc]

end Tile.Box
end KS
