import KSRefinement.RealTime.TimeMatch

/-!
# Two fine slices and a common coarse field

For each offset the existing nonlinear comparison is used with the same
coarse time-zero data. The heat discrepancy is the sum of a temporal and a
spatial discrepancy. The factor three in the existing stencil budget covers
both costs.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k s : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {x : R.Inputs} {w : R.Fields} {C D B F : ℝ}
  {h : Kernels hA k ρ} {I : Type} [Fintype I]
open SpatialFlow SpatialHeat KS.Maximal

omit [NeZero T] in
theorem time_mismatch (h₁ : R.MatchAll i j w B) (h₂ : ∀ a d, R.TimeMatch i j s a d w B)
    (hF : 0 ≤ F) (hb : B+B ≤ F) :
    mismatch (R.meshRatio i j) (R.matchTime j) (R.timeData i s w) (R.planeData j w) ≤
      F * R.spacing j^(149/1000:ℝ) := by
  have := R.spacing_pos j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_
  let t := R.matchTime j
  let I := restrict (R.width j) (R.width i) (R.meshRatio i j)
  let f := R.spatialHeat i a.1 a.2 w t
  let g := heat (R.width i) t ((R.timeComponent i s a.1 a.2).pick (w i))
  have h : ‖I f - I g‖ ≤ B * R.spacing j^(149/1000:ℝ) := by
    rw [norm_sub_rev,← map_sub]
    exact (SpatialHeat.restrict_le ..).trans (h₂ a.1 a.2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (rpow_nonneg (R.spacing_pos _).le _))
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (I f) _).trans (add_le_add (h₁ a.1 a.2) h)

theorem time_pair_data (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m)) (hi : i ≤ j) (hj : j ≤ R.J)
    (hs : s ≤ R.meshRatio i j)
    (hy : 3*R.final ≤ level N (R.L j).i)
    (hz : Reconstruction.threshold (18*T/N) (1/2) 1 ≤ R.final)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hB : 0 ≤ B)
    {Q : Stencil (R.width i) I} {Q' : Stencil (R.width j) I}
    (hQ : Q.Bounded B) (hQ' : Q'.Bounded B) :
    WithFailure R.joint ((dataFailure I + 121) * rare 1 R.final) (fun x =>
      ∀ w : R.Fields, R.Controlled hA ρ D C w x →
        SpatialFlow.PairData Q Q' (R.meshRatio i j) (R.timeData i s w) (R.planeData j w)
          (h.dataCost D C B * R.amplitude)) := by
  have hF := R.stencilCost_bound h hD hC
  have hf := time_prepared h s hc (hi.trans hj) hF hC hB hQ
  have hg := prepared_uniform h hc hj hF hC hB hQ'
  have hm := match_uniform_power h hc hi hj hy hz hD hC
  have ht := time_match_uniform h hc hi hj hs hy hz hD hC
  refine (((hf.and hg).and (hm.and ht)).weaken (by unfold dataFailure; exact le_of_eq (by ring))).imp ?_
  rintro x ⟨⟨ha,hb⟩,hw,hu⟩ w he
  rw [Kernels.dataCost,mul_assoc,mul_assoc]
  refine ⟨width_factor hi hj,ha w he,hb w he,time_mismatch (hw w he) (hu w he)
    (zero_le_one.trans (hF.enlarge hB).1) ?_⟩
  exact le_trans (by linarith only [hF.one,hF.match_bound]) (hF.enlarge hB).2.1

end KS.Tile.Route
