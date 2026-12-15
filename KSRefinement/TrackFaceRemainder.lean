import KSRefinement.TrackMagnetic

/-!
# Quadratic remainder of the Wilson energy on the whole product of spheres

Expand each of the two two-link products and charge every quadratic
error to its four edges with multiplicity. This works also on the
one-site torus. No closeness assumption is made on the competitor.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

private theorem pair_error {A B a b : Quat} (ha : ‖a‖ = 1) (hB : ‖B‖ = 1) :
    ‖a*b-A*B‖ ≤ ‖a-A‖ + ‖b-B‖ := by
  rw [show a*b-A*B = (a-A)*B+a*(b-B) by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,ha,hB,one_mul,mul_one])

private theorem cross_terms (A B C D a b c d : Quat) :
    ⟪a*b,d*c⟫ - ⟪A*B,D*C⟫ - variation A B C D (a-A) (b-B) (c-C) (d-D) =
      ⟪(a-A)*(b-B),D*C⟫ + ⟪A*B,(d-D)*(c-C)⟫ + ⟪a*b-A*B,d*c-D*C⟫ := by
  have he : variation A B C D (a-A) (b-B) (c-C) (d-D) =
      ⟪(a-A)*B,D*C⟫ + ⟪A*(b-B),D*C⟫ + (⟪D*(c-C),A*B⟫ + ⟪(d-D)*C,A*B⟫) := by
    rw [variation,right_pair (a-A),left_pair A (b-B),left_pair D (c-C),right_pair (d-D)]
  rw [he,real_inner_comm (A*B) (D*(c-C)),real_inner_comm (A*B) ((d-D)*C)]
  simp only [sub_mul,mul_sub,inner_sub_left,inner_sub_right]
  ring

private theorem four_error {A B C D a b c d : Quat}
    (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hC : ‖C‖ = 1) (hD : ‖D‖ = 1)
    (ha : ‖a‖ = 1) (hd : ‖d‖ = 1) :
    ⟪a*b,d*c⟫ - ⟪A*B,D*C⟫ - variation A B C D (a-A) (b-B) (c-C) (d-D) ≤
      (3/2:ℝ) * (‖a-A‖^2 + ‖b-B‖^2 + ‖c-C‖^2 + ‖d-D‖^2) := by
  rw [cross_terms]
  have h₁ := real_inner_le_norm ((a-A)*(b-B)) (D*C)
  have h₂ := real_inner_le_norm (A*B) ((d-D)*(c-C))
  have h₃ := (real_inner_le_norm (a*b-A*B) (d*c-D*C)).trans
    (mul_le_mul (pair_error ha hB) (pair_error hd hC) (norm_nonneg _) (by positivity))
  rw [norm_mul,norm_mul,hD,hC,one_mul,mul_one] at h₁
  rw [norm_mul,norm_mul,hA,hB,one_mul,one_mul] at h₂
  linarith only [h₁,h₂,h₃,sq_nonneg (‖a-A‖-‖b-B‖),sq_nonneg (‖c-C‖-‖d-D‖),
    sq_nonneg (‖a-A‖-‖c-C‖),sq_nonneg (‖a-A‖-‖d-D‖),sq_nonneg (‖b-B‖-‖c-C‖),
    sq_nonneg (‖b-B‖-‖d-D‖)]

theorem magnetic_remainder (hx : ∀ e, ‖X e‖ = 1) (hy : ∀ e, ‖Y e‖ = 1) :
    magnetic X - magnetic Y - innerSum (staple X) (Y-X) ≤ 3 * ∑ e, ‖Y e-X e‖^2 := by
  let w := fun e : Link N => ‖Y e-X e‖^2
  let v := fun x : Vertex N => w (x,0) + w (x+axis 0,1) + w (x+axis 1,0) + w (x,1)
  have hv : ∑ x, v x = 2 * ∑ e, w e := by
    have h₁ := sum_translate (fun x => w (x,1)) (-(axis 0 : Vertex N))
    have h₂ := sum_translate (fun x => w (x,0)) (-(axis 1 : Vertex N))
    simp only [sub_neg_eq_add] at h₁ h₂
    simp only [v,sum_add_distrib,← h₁,← h₂,Fintype.sum_prod_type w,Fin.sum_univ_two]
    ring
  rw [magnetic,magnetic,← regroup,← sum_sub_distrib,← sum_sub_distrib]
  calc
    _ ≤ ∑ x, (3/2:ℝ) * v x := by
      apply sum_le_sum
      intro x _
      rw [sub_sub_sub_cancel_left]
      exact four_error (hx (x,0)) (hx (x+axis 0,1)) (hx (x+axis 1,0))
        (hx (x,1)) (hy (x,0)) (hy (x,1))
    _ = _ := by rw [← mul_sum,hv]; unfold w; ring

end KS.Microscopic.Path
