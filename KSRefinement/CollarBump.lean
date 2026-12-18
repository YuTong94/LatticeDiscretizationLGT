import KSRefinement.SlabCutError

/-!
# A smooth collar on one link

The argument is the squared chord in the ambient quaternion space.
Only the single-link estimates use compactness.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

namespace Collar
omit [NeZero N]
variable {b : ℝ}

def bump (b : ℝ) (q : Q) := smoothTransition (2 - ‖q-1‖^2/(2*b))

theorem smooth (b : ℝ) (n : ℕ) : ContDiff ℝ n (bump b) :=
  smoothTransition.contDiff.comp (contDiff_const.sub
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _))

def axis (j : Fin 3) (q : Q) : Q := ((1/2 : ℝ) • axisQ j) * q

def jet (j : Fin 3) (F : Q → ℝ) (q : Q) : ℝ := fderiv ℝ F q (axis j q)

theorem smooth_jet (j : Fin 3) {F : Q → ℝ} (h : ∀ n : ℕ, ContDiff ℝ n F)
    (n : ℕ) : ContDiff ℝ n (jet j F) :=
  ((h (n+1)).fderiv_right (m := n) (by simp)).clm_apply (contDiff_const.mul contDiff_id)

theorem turn_jet (j : Fin 3) {F : Q → ℝ} (h : ContDiff ℝ 1 F) (q : Q) :
    HasDerivAt (fun t => F (circle j t * q)) (jet j F q) 0 := by
  have ht := (circle_deriv j).mul_const q
  have hf := (h.differentiable (by simp) (circle j 0 * q)).hasFDerivAt
  have hd := hf.comp_hasDerivAt (𝕜 := ℝ) (0 : ℝ) ht
  rw [show circle j 0 * q = q by simp [circle]] at hd
  exact hd

theorem flat {q : Q} {F : Q → ℝ} {x : ℝ} (h : F =ᶠ[𝓝 q] fun _ => x) (j : Fin 3) :
    jet j F q = 0 ∧ jet j (jet j F) q = 0 := by
  have he : jet j F =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h] with y hy
    rw [jet,Filter.EventuallyEq.fderiv_eq hy,fderiv_const_apply]
    rfl
  rw [he.eq_of_nhds,jet,he.fderiv_eq,fderiv_const_apply]
  exact ⟨rfl,rfl⟩

theorem inner (hb : 0 < b) {q : SU2} (h : Axial.cost q ≤ b) : bump b q = 1 := by
  apply smoothTransition.one_of_one_le
  have H : Axial.gap q ^ 2 / (2*b) ≤ 1 := by
    rw [Axial.gap_sq,div_le_iff₀ (by positivity)]
    linarith
  unfold Axial.gap at H
  linarith

theorem outer (hb : 0 < b) {q : SU2} (h : 2*b ≤ Axial.cost q) : bump b q = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀ (by positivity)]
  change _ ≤ Axial.gap q ^ 2
  rw [Axial.gap_sq]
  linarith

theorem outside (hb : 0 < b) {q : SU2}
    (h : Axial.cost q < b ∨ 2*b < Axial.cost q) (j : Fin 3) :
    jet j (bump b) q = 0 ∧ jet j (jet j (bump b)) q = 0 := by
  have hc : Continuous (fun y : Q => ‖y-1‖^2) := by fun_prop
  rcases h with h|h
  · have hh : Axial.gap q ^ 2 < 2*b := by rw [Axial.gap_sq]; linarith
    apply flat (x := 1) _ j
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hh)] with y hy
    apply smoothTransition.one_of_one_le
    linarith [div_le_one_of_le₀ (le_of_lt hy) (show 0 ≤ 2*b by positivity)]
  · have hh : 2*(2*b) < Axial.gap q ^ 2 := by rw [Axial.gap_sq]; linarith
    apply flat (x := 0) _ j
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    apply smoothTransition.zero_of_nonpos
    rw [sub_nonpos,le_div_iff₀ (by positivity)]
    exact le_of_lt hy

theorem bound (b : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : Fin 3) (q : SU2),
    |jet j (bump b) q| ≤ K ∧ |jet j (jet j (bump b)) q| ≤ K := by
  let F := fun p : Fin 3 × SU2 =>
    |jet p.1 (bump b) p.2| + |jet p.1 (jet p.1 (bump b)) p.2|
  have hc : Continuous F := by
    rw [continuous_prod_of_discrete_left]
    intro j
    exact (((smooth_jet j (smooth b) 0).continuous.comp continuous_subtypeVal).abs).add
      (((smooth_jet j (smooth_jet j (smooth b)) 0).continuous.comp continuous_subtypeVal).abs)
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0,le_max_right _ _,fun j q => ?_⟩
  have h := (le_abs_self (F (j,q))).trans ((hK (j,q) (mem_univ _)).trans (le_max_left K 0))
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans h,
    (le_add_of_nonneg_left (abs_nonneg _)).trans h⟩

end Collar
end KS.Microscopic
