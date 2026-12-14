import KSRefinement.CubeDeviation

/-!
# Real coordinates with the half-angle Lie algebra convention

The exponential is defined on all three-component vectors. We prove
both inverse identities in a fixed chart and bounds in the supremum norm.
-/
noncomputable section
namespace KS.Cube
open Wilson Axial Hamiltonian NormedSpace

abbrev Color := Fin 3 → ℝ

def embed : Color →L[ℝ] Q :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).smulRight (gen i)

theorem embed_apply (a : Color) : embed a = ∑ i, a i • gen i := by
  simp [embed,ContinuousLinearMap.sum_apply]

theorem embed_skew (a : Color) : star (embed a) = -embed a := by
  rw [embed_apply]
  simp only [Fin.sum_univ_three,gen,axisQ]
  ext <;> simp

theorem embed_norm (a : Color) : ‖embed a‖ ≤ 3 * ‖a‖ := by
  rw [embed_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖a‖) ?_).trans_eq ?_)
  · intro i _
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (gen_norm _)).trans (norm_le_pi_norm a i)
  simp

theorem embed_coord (a : Color) (i : Fin 3) : tangentCoord i (embed a) = a i := by
  fin_cases i <;>
    simp [tangentCoord,embed_apply,Fin.sum_univ_three,gen,axisQ,Quaternion.inner_def,
      Quaternion.mul_re] <;> ring

def angle (p : SU2) : Color := fun i => component i p

def rotate (a : Color) : SU2 := Binary.linkExp 1 (embed a) (embed_skew a)

theorem rotate_val (a : Color) : (rotate a : Q) = exp ℝ (embed a) := by
  change exp ℝ ((1:ℝ) • embed a) = _
  rw [one_smul]

@[simp] theorem rotate_zero : rotate 0 = 1 := by
  apply Subtype.ext
  rw [rotate_val,map_zero,exp_zero]
  rfl

@[simp] theorem angle_one : angle 1 = 0 := by
  funext i
  exact component_one i

theorem angle_embed (p : SU2) : embed (angle p) = logQ p := by
  have he := congrArg (fun z : Q => z.re) (logQ_skew p)
  simp only [Quaternion.star_re,Quaternion.neg_re] at he
  have hr : (logQ p).re = 0 := by linarith only [he]
  rw [embed_apply]
  ext <;> simp [Fin.sum_univ_three,angle,component,gen,axisQ,Quaternion.inner_def,
    Quaternion.mul_re,hr] <;> ring

theorem rotate_angle {p : SU2} (hp : gap p < Chart.width/4) : rotate (angle p) = p := by
  apply Subtype.ext
  rw [rotate_val,angle_embed]
  exact exp_logQ hp

theorem angle_rotate :
    ∃ r : ℝ, 0 < r ∧ ∀ a : Color, ‖a‖ < r → angle (rotate a) = a := by
  obtain ⟨r,hr,h⟩ := Binary.log_chart
  refine ⟨r/3,by positivity,fun a ha => ?_⟩
  have he := h 1 (embed a) (embed_skew a) (by
    rw [abs_one,one_mul]
    exact (embed_norm _).trans_lt (by linarith))
  rw [one_smul] at he
  funext i
  change tangentCoord i (logQ (Binary.linkExp 1 (embed a) (embed_skew a))) = a i
  rw [he,embed_coord]

theorem angle_le (p : SU2) : ‖angle p‖ ≤ coordCost * gap p := by
  have := coordCost_nonneg
  have := gap_nonneg p
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (Real.norm_eq_abs _).trans_le (component_le i p)

theorem rotate_gap (a : Color) : gap (rotate a) ≤ 3 * ‖a‖ := by
  refine (Binary.linkExp_gap 1 (embed_skew a)).trans ?_
  rw [abs_one,one_mul]
  exact embed_norm _

end KS.Cube
