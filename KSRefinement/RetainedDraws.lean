import KSRefinement.HeatPhysicalCut

/-!
# Crude field estimates at a retained level

A bound on all the normals in one shell controls its contribution
by the absolute row sum. This estimate is simultaneous in the time
coordinate as well as the two spatial coordinates.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields} {α : ℝ}

omit [NeZero N] [NeZero T] in
theorem project_twice (p : Fin R.J) (x : R.Inputs) :
    R.projectShell p (R.projectShell p x) = R.projectShell p x := by
  funext r
  by_cases hr : r = p
  · subst r
    exact projectShell_self _ _
  rw [projectShell_other hr,projectShell_other hr]

theorem project_limit (hx : x ∉ R.overflow) (p : Fin R.J) (a : R.Index) :
    |R.flatten (R.projectShell p x) a| ≤ R.limit p := by
  rcases a with ⟨r,e⟩
  change |R.projectShell p x r e| ≤ _
  by_cases hr : r = p
  · subst r
    rw [projectShell_self]
    exact (norm_le_pi_norm _ _).trans (below_limit hx _).le
  rw [projectShell_other hr,Pi.zero_apply,abs_zero]
  exact (R.limit_pos _).le

theorem part_size (h : Kernels hA k ρ) (hx : x ∉ R.overflow) (j : ℕ) (p : Fin R.J) :
    ‖R.linearPart hA ρ j p x‖ ≤ h.linear * R.strength p * R.limit p := by
  have hf := linear_part_family (R := R) h j p
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hf.nonneg (R.limit_pos _).le)).mpr
  intro e
  have he : R.linearPart hA ρ j p x = R.linearPart hA ρ j p (R.projectShell p x) := by
    rw [linearPart,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,project_twice]
  rw [he,input_expansion (R.projectShell p x),map_sum,Finset.sum_apply,Real.norm_eq_abs]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf.row e) (R.limit_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (project_limit hx p a) (abs_nonneg _)

theorem pair_size (h : Kernels hA k ρ) (hx : x ∉ R.overflow)
    (hj : j ≤ r.val) (p q : Fin R.J) :
    ‖R.pairPart hA ρ j r p q x x‖ ≤
      h.second * R.spacing r * R.strength p * R.strength q * R.limit p * R.limit q := by
  have hf := pair_part_family h hj p q
  have hp := (R.limit_pos p).le
  have hq := (R.limit_pos q).le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hf.nonneg hp) hq)).mpr
  intro e
  have he : R.pairPart hA ρ j r p q x x =
      R.pairPart hA ρ j r p q (R.projectShell p x) (R.projectShell q x) := by
    simp only [pairPart,ContinuousLinearMap.comp_apply,ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.bilinearComp_apply,project_twice]
  rw [he,Real.norm_eq_abs,coeff_sum]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf.row e) hp) hq)
  rw [Fintype.sum_prod_type,sum_mul,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (project_limit hx p a) (abs_nonneg _))
    (project_limit hx q b) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hp)

end KS.Tile.Route
