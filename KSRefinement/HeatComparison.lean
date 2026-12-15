import KSRefinement.HeatBarrier
import KSRefinement.HeatRestriction

/-!
# Comparing the spatial heat flows on aligned meshes

This proves the restriction estimate of (H4) for every nonnegative
time. The constant is independent of the mesh ratio, the side counts
and the elapsed time.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson NormedSpace Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 80000
variable {N : ℕ} [NeZero N] {u v t : ℝ}

open Finset
variable {m : ℕ} {a : Vertex N}
variable {M : ℕ} [NeZero M] {L : ℝ} {f : SpatialHeat.Field N}

def bridge (M m : ℕ) [NeZero M] (t : ℝ) (f : SpatialHeat.Field N) (u : ℝ) :=
  heat M (t-u) (restrict M N m (heat N u f))

def source (M m : ℕ) [NeZero M] (t : ℝ) (f : SpatialHeat.Field N) (u : ℝ) :=
  -(heat M (t-u) (restrict M N m (discrepancy M m (heat N u f))))

theorem heat_reverse (N : ℕ) [NeZero N] (t u : ℝ) :
    HasDerivAt (fun s => heat N (t-s)) (-(heat N (t-u) * laplace N)) u := by
  have ht := (hasDerivAt_id' u).const_sub t
  simpa only [neg_smul,one_smul] using (heat_deriv N (t-u)).scomp u ht

theorem heat_apply_deriv (u : ℝ) (f : SpatialHeat.Field N) :
    HasDerivAt (fun s => heat N s f) (laplace N (heat N u f)) u := by
  have hh := evolve_apply_deriv [] u f
  simp only [rate,evolve_nil,ContinuousLinearMap.mul_apply] at hh
  exact hh

theorem bridge_deriv (hn : N = M*m) (t u : ℝ) (f : SpatialHeat.Field N) :
    HasDerivAt (bridge M m t f) (source M m t f u) u := by
  have he := (hasDerivAt_const u (restrict M N m)).clm_apply (heat_apply_deriv u f)
  rw [ContinuousLinearMap.zero_apply,zero_add] at he
  have hd := (heat_reverse M t u).clm_apply he
  rw [ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply] at hd
  rw [source,← restrict_laplace hn,map_sub,neg_sub,sub_eq_neg_add]
  exact hd

theorem source_bound (m : ℕ) (M : ℕ) [NeZero M] (f : SpatialHeat.Field N) (hu : u ≤ t) :
    ‖source M m t f u‖ ≤ ‖discrepancy M m (heat N u f)‖ := by
  rw [source,norm_neg]
  refine ((heat M (t-u)).le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (heat_contract M (sub_nonneg.mpr hu))).trans (restrict_le ..)

def comparisonCost := 8 * consistencyCost

theorem comparisonCost_pos : 0 < comparisonCost :=
  mul_pos (by norm_num) consistencyCost_pos

theorem Gradient.compare (h : Gradient f L) (hn : N = M*m) (ht : 0 ≤ t) :
    ‖restrict M N m (heat N t f) - heat M t (restrict M N m f)‖ ≤
      comparisonCost * L * mesh M := by
  have he := compare_path (F := bridge M m t f) (G := source M m t f) (mesh_pos M)
    (mul_nonneg consistencyCost_pos.le h.nonneg) ht (fun u _ => bridge_deriv hn t u f)
    (fun u hu => (mul_le_mul_of_nonneg_left (source_bound m M f hu.2)
      (length_pos N hu.1).le).trans (h.low hn hu.1))
    (fun u hu => (mul_le_mul_of_nonneg_left (source_bound m M f hu.2)
      (pow_nonneg (length_pos N hu.1).le _)).trans (h.high hn hu.1))
  simp only [bridge,sub_self,sub_zero,heat_zero,ContinuousLinearMap.one_apply] at he
  rw [comparisonCost,mul_assoc 8]
  exact he

theorem Gradient.compare_near (h : Gradient f L) (hn : N = M*m) (ht : 0 ≤ t)
    (g : SpatialHeat.Field M) :
    ‖restrict M N m (heat N t f) - heat M t g‖ ≤
      comparisonCost * L * mesh M + ‖restrict M N m f - g‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (heat M t (restrict M N m f)) _).trans ?_
  refine add_le_add (h.compare hn ht) ?_
  rw [← map_sub]
  exact ((heat M t).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (heat_contract M ht))

end KS.SpatialHeat
