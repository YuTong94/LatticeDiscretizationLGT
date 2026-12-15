import KSRefinement.SpatialLocalized

/-!
# Propagation of a profile wider than the current mesh

Rescale the exponent to the input mesh and use the monotonicity of
the single interpolation cost. This avoids paying once per level.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open SpatialHeat Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {r p C D : ℝ} {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular}
  {Q : Tile.ShellChart A k} {d : Decay.KernelCost} {v : Target N T → ℝ}


theorem liftCost_mono {b : ℝ} (S : Block.Schedule) (hr : r ≤ b)
    (hb : b < Slab.decayRate S.c) : liftCost S r ≤ liftCost S b := by
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
  apply mul_le_mul _ he (exp_pos _).le (Block.growthCost_nonneg S.short.1 _)
  unfold Block.growthCost
  refine mul_le_mul_of_nonneg_left ?_ ((Block.kernelCost_pos S.short.1).le.trans (le_max_left ..))
  exact (summable_volume (sub_pos.mpr (hr.trans_lt hb))).tsum_le_tsum
    (fun e => exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (sub_le_sub_left hr _)) (by unfold edgeRadius; positivity)))
    (summable_volume (sub_pos.mpr hb))

omit [NeZero N] [NeZero T] in
theorem Localized.mono (h : Localized v r p C) (he : C ≤ D) : Localized v r p D := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun e => (hz e).trans he⟩

omit [NeZero N] [NeZero T] in
theorem Localized.change_scale {b : ℝ} (hb : 0 < b) :
    Localized v (r*b/p) b C ↔ Localized v r p C := by
  have he (a : ℝ) : r*b/p*a/b = r*a/p := by
    rw [div_mul_eq_mul_div,div_right_comm,mul_right_comm,mul_div_cancel_right₀ _ hb.ne']
  simp only [Localized,he]

theorem Localized.regrid_keep (h : Localized v r p C) (hn : N = M) (ht : T = P) :
    Localized (KS.Reconstruction.regrid N T M P v) r p C := by
  subst M P
  rwa [regrid_self]

theorem Localized.prolong (S : Block.Schedule) (n : ℕ) (hl : l ≤ i)
    {v : Connection N T l} (hr : 0 < r) (hg : r < Slab.decayRate S.c)
    (hp : mesh (N*2^l) ≤ p) (hC : 0 ≤ C) (h : Localized v r p C) :
    Localized (KS.Reconstruction.interpolate S N T n i l v) r p
      (liftCost S r * C) := by
  have hb := mesh_pos (N*2^l)
  have ha := hb.trans_le hp
  have hw : r * mesh (N*2^l) / p ≤ r :=
    (div_le_iff₀ ha).mpr (mul_le_mul_of_nonneg_left hp hr.le)
  apply (Localized.change_scale hb).mp
  exact (((Localized.change_scale hb).mpr h).interpolate S n hl
    (by positivity) (hw.trans_lt hg) hC).mono
      (mul_le_mul_of_nonneg_right (liftCost_mono S hw hg) hC)

end KS.Reconstruction.Spatial
