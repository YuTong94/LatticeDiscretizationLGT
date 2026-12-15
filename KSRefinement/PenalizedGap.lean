import KSRefinement.EnergySpectrum

/-!
# Replacing the projection by a finite-range penalty for gap comparisons

At the flat background, the normal right inverse and the positive
semidefinite physical form turn the projected lower bound into a lower
bound on the full free space. In the reverse direction only the
right-inverse identity is needed.
-/
noncomputable section
namespace KS.Decay
open Finset Real
open scoped Matrix

variable {X Y Z : Type} [Fintype X] [Fintype Y] [PseudoMetricSpace Z]
    {p : X → Z} {q : Y → Z} {A C b η w : ℝ} {L : Matrix Y X ℝ} {H : Matrix X X ℝ}

def penalized (w : ℝ) (L : Matrix Y X ℝ) (H : Matrix X X ℝ) := H + w • (Lᵀ * L)

theorem penalized_quad (w : ℝ) (L : Matrix Y X ℝ) (H : Matrix X X ℝ) (v : X → ℝ) :
    quad (penalized w L H) v = quad H v + w * mass (L *ᵥ v) := by
  have hg := gram_mass Lᵀ v
  rw [Matrix.transpose_transpose] at hg
  rw [← hg,penalized]
  simp only [quad,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,mul_add,add_mul,
    sum_add_distrib,mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [Fintype X] in
theorem penalized_symm (hs : Hᵀ = H) : (penalized w L H)ᵀ = penalized w L H := by
  simp only [penalized,Matrix.transpose_add,Matrix.transpose_smul,Matrix.transpose_mul,
    Matrix.transpose_transpose,hs]

omit [Fintype X] in
theorem ExpRows.smul {R : Matrix X Y ℝ} (h : ExpRows p q η A R) (hw : 0 ≤ w) :
    ExpRows p q η (w*A) (w • R) := by
  intro i
  simpa only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hw,
    mul_left_comm _ w,← mul_sum] using mul_le_mul_of_nonneg_left (h i) hw

theorem penalized_rows (h : ExpRows p p η A H)
    (hl : ExpRows q p η C L) (ht : ExpRows p q η C Lᵀ)
    (hc : 0 ≤ C) (he : 0 ≤ η) (hw : 0 ≤ w) :
    ExpRows p p η (A+w*(C*C)) (penalized w L H) := by
  exact h.add ((ht.mul hl he hc).smul hw)

theorem ExpRows.quad_le (h : ExpRows p p η A H) (he : 0 ≤ η) (hs : Hᵀ = H)
    (x : X → ℝ) : quad H x ≤ A * mass x := by
  have hu := compare_forms (A := H) (B := 0) (fun i j => |H i j|)
    (fun i j => congrArg abs (congrFun (congrFun hs j) i))
    (fun _ _ => by simp) (h.plain he) x
  simpa [quad] using hu

theorem quad_sub_bound (hp : ∀ x, 0 ≤ quad H x) (x y : X → ℝ) :
    quad H (x-y) ≤ 2 * quad H x + 2 * quad H y := by
  have he : quad H (x-y) + quad H (x+y) = 2 * quad H x + 2 * quad H y := by
    simp only [quad,Pi.sub_apply,Pi.add_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  exact (le_add_of_nonneg_right (hp (x+y))).trans_eq he

variable [DecidableEq X] [DecidableEq Y]

theorem penalized_gap (h : Gap b (flatHessian L H)) (hp : ∀ x, 0 ≤ quad H x)
    (hu : ExpRows p p η A H) (hs : Hᵀ = H) (he : 0 ≤ η) (ha : 0 ≤ A)
    (hr : ExpRows p q η C (normal L)) (ht : ExpRows q p η C (normal L)ᵀ)
    (hc : 0 ≤ C) :
    Gap (b/2) (penalized ((A+1/2)*(C*C)) L H) := by
  intro v
  let y := flatProjection L *ᵥ v
  have hm : mass y ≤ C*C*mass (L *ᵥ v) := by
    have hm := hr.mass_bound ht he hc (L *ᵥ v)
    rwa [Matrix.mulVec_mulVec,normal_projection] at hm
  have hg := h v
  rw [flatHessian_quad,Matrix.sub_mulVec,Matrix.one_mulVec] at hg
  rw [penalized_quad]
  have hq := hu.quad_le he hs y
  change b*mass v ≤ quad H (v-y) + mass y at hg
  linarith only [hg,quad_sub_bound hp v y,hq,mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*A+1 by positivity)]

theorem projected_gap (h : Gap b (penalized w L H)) {R : Matrix X Y ℝ} (hr : L*R = 1) :
    Gap (min b 1) (flatHessian L H) := by
  intro v
  obtain ⟨hz,hm⟩ := flat_orthogonal L R hr v
  have hu := h ((1-flatProjection L) *ᵥ v)
  rw [penalized_quad,hz,show mass (0 : Y → ℝ) = 0 by simp [mass],mul_zero,add_zero] at hu
  rw [flatHessian_quad,hm,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left ..) (mass_nonneg _)).trans hu)
    (mul_le_of_le_one_left (mass_nonneg _) (min_le_right ..))

end KS.Decay
