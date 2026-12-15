import KSRefinement.InteriorJet

/-!
# Exponential comparison of two scalar directional derivatives

The initial points and directions can live on different tori.
The comparison hypothesis concerns the two line segments only.
-/
noncomputable section
namespace KS.Smooth
open Real Set
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x u : E} {y v : F}
  {f : E → ℝ} {g : F → ℝ} {η C D R : ℝ}

theorem paired_slopes (hr : 0 ≤ R) (hη : 0 ≤ η) (hd : 0 ≤ D)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, AtBound 2 f (x+t • u) D)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, AtBound 2 g (y+t • v) D)
    (he : ∀ t ∈ Icc (0:ℝ) 1, |f (x+t • u) - g (y+t • v)| ≤ C*exp (-η*R)) :
    |fderiv ℝ f x u - fderiv ℝ g y v| ≤ (2*C+(D+D))*exp (-(η/2)*R) := by
  let s := exp (-(η/2)*R)
  have hs : 0 < s := exp_pos _
  have ht : Icc (0:ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc_right
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hr))
  have a (t : ℝ) (h : t ∈ Icc 0 s) := hf t (ht h)
  have b (t : ℝ) (h : t ∈ Icc 0 s) := hg t (ht h)
  have hh := local_line hs (add_nonneg hd hd)
    (fun t h => (line_dir x u ((a t h).smooth.differentiableAt (by norm_num))).sub
      (line_dir y v ((b t h).smooth.differentiableAt (by norm_num))))
    (fun t h => (line_dir x u (((a t h).fixedDir_le hu).smooth.differentiableAt (by norm_num))).sub
      (line_dir y v (((b t h).fixedDir_le hv).smooth.differentiableAt (by norm_num))))
    (fun t h => he t (ht h))
    (fun t h => (abs_sub _ _).trans (add_le_add
      ((Real.norm_eq_abs _).symm.trans_le (((a t h).fixedDir_le hu).fixedDir_le hu).value)
      ((Real.norm_eq_abs _).symm.trans_le (((b t h).fixedDir_le hv).fixedDir_le hv).value)))
  simp only [zero_smul,add_zero] at hh
  refine hh.trans_eq ?_
  have heq : exp (-η*R) = s^2 := by
    unfold s
    rw [sq,← exp_add]
    congr 1
    ring
  rw [heq]
  change 2 * (C*s^2) / s + (D+D)*s = (2*C+(D+D))*s
  field_simp
  ring

end KS.Smooth
