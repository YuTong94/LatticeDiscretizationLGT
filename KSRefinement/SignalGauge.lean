import KSRefinement.TemperedInput

/-!
# Gauge cancellation at the integrated energy level

The coefficient bound on a single cube controls the full time curves.
This permits the exact change to linear tree coordinates separately at
each root, even for nonperiodic and nondecaying coarse values.
-/

noncomputable section
namespace KS.SlabTime
open Real
open Cover (Site Edge Field edgeRadius tree Tempered)
open Fiber (Dir Alias)

variable {N : ℕ} {c : ℝ} {A B : Field}

theorem channel_root (hc : Short c) (hN : 0 < N) (u : Alias N) (i : Dir) (b : Edge) :
    ‖channel N c b (site 0 u) i‖ ≤ curveCost c * exp (-exponent c * edgeRadius b) := by
  simpa only [weight,cell_site hN,sub_zero,edgeRadius] using channel_bound hc hN b (site 0 u) i

theorem channel_mass (hc : Short c) (hN : 0 < N) (u : Alias N) (i : Dir) (t : Time) :
    Summable (fun b => Rooted.weight (exponent c/2) edgeRadius b *
      |channel N c b (site 0 u) i t|) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Rooted.weight_pos _ _ _).le
    (abs_nonneg _)) (fun b => ?_) ((Cover.summable_volume
      (half_pos (exponent_pos hc.1))).mul_left (curveCost c))
  rw [← Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (((channel N c b (site 0 u) i).norm_coe_le_norm t).trans
    (channel_root hc hN u i b)) (Rooted.weight_pos _ _ _).le).trans_eq ?_
  rw [Rooted.weight,mul_left_comm,← exp_add,
    show exponent c/2 * edgeRadius b + -exponent c * edgeRadius b =
      -(exponent c/2) * edgeRadius b by ring]

theorem root_sum (hc : Short c) (hN : 0 < N) (ha : Tempered A)
    (u : Alias N) (i : Dir) : HasSum (fun b => A b • channel N c b (site 0 u) i)
      (signal N c A (site 0 u) i) := by
  refine Summable.hasSum (Summable.of_norm_bounded _
    ((ha.summable (exponent_pos hc.1)).mul_left (curveCost c)) fun b => ?_)
  refine (norm_smul (A b) (channel N c b (site 0 u) i)).le.trans ?_
  rw [Real.norm_eq_abs,Cover.damped,mul_left_comm (curveCost c)]
  exact mul_le_mul_of_nonneg_left (channel_root hc hN _ _ _) (abs_nonneg _)

theorem root_time (hc : Short c) (hN : 0 < N) (ha : Tempered A)
    (u : Alias N) (i : Dir) (t : Time) :
    HasSum (fun b => channel N c b (site 0 u) i t * A b)
      (signal N c A (site 0 u) i t) := by
  let L : Curve →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  refine ((root_sum hc hN ha u i).map L L.continuous).congr_fun fun b => ?_
  rw [mul_comm]
  rfl

theorem signal_tree (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A) (u : Alias N) :
    signal N c (tree A) (site 0 u) = signal N c A (site 0 u) := by
  funext i
  ext t
  have hp := root_time hc hN (Cover.tempered_of_bounded ha) u i t
  have ht := root_time hc hN (Cover.tree_tempered ha) u i t
  obtain ⟨M,hM,h⟩ := ha
  have hz := (channel_closed hc hN (site 0 u) i t).kill_path
    (half_pos (exponent_pos hc.1)) (channel_mass hc hN u i t) hM h
  apply ht.unique
  simpa only [tree,Pi.sub_apply,mul_sub,sub_zero] using hp.sub hz

theorem assigned_tree (hc : Short c) (hN : 0 < N) (ha : Slab.boundedField A) (z : Site) :
    assigned N c z A = assigned N c 0 (tree (A ∘ Cover.shift z)) := by
  rw [assigned_move hc hN]
  simp only [assigned,signal_tree hc hN (Cover.shifted_bounded ha z)]

theorem signal_sub (hc : Short c) (hN : 0 < N) (ha : Tempered A) (hb : Tempered B)
    (u : Alias N) (i : Dir) :
    signal N c (A-B) (site 0 u) i =
      signal N c A (site 0 u) i - signal N c B (site 0 u) i := by
  apply (root_sum hc hN (ha.sub hb) u i).unique
  simpa only [Pi.sub_apply,sub_smul] using (root_sum hc hN ha u i).sub (root_sum hc hN hb u i)

end KS.SlabTime
