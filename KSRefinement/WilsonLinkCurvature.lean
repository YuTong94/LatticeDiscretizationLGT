import KSRefinement.WilsonVelocity

/-!
# A physical curvature bound from short links and their first differences
-/
noncomputable section
namespace KS.WilsonHeat
open Wilson SpatialHeat
variable {N : ℕ} [NeZero N] {U : Config N} {A B : ℝ}

theorem plaquette_gap (a b d c : SU2) :
    ‖(a : Quat)*b*star ((d : Quat)*c)-1‖ = ‖(a : Quat)*b-(d : Quat)*c‖ := by
  have he : (d : Quat)*c*star ((d : Quat)*c) = 1 :=
    Unitary.mul_star_self_of_mem (d*c).property
  rw [← he,← sub_mul,norm_mul,norm_star,norm_mul (d:Quat),Block.norm_unit,Block.norm_unit,
    one_mul,mul_one]

theorem plaquette_estimate (a b d c : SU2) (ha : ‖(a : Quat)-1‖ ≤ A)
    (hd : ‖(d : Quat)-1‖ ≤ A) (hb : ‖(b : Quat)-d‖ ≤ B) (hc : ‖(c : Quat)-a‖ ≤ B) :
    ‖(a : Quat)*b*star ((d : Quat)*c)-1‖ ≤ 2*B+2*A^2 := by
  rw [plaquette_gap]
  have he : (a : Quat)*b-(d : Quat)*c =
      (a : Quat)*((b : Quat)-d) - (d : Quat)*((c : Quat)-a) +
      (((a : Quat)-1)*((d : Quat)-1) - ((d : Quat)-1)*((a : Quat)-1)) := by
    simp only [mul_sub,sub_mul,one_mul,mul_one]
    abel
  rw [he]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) (norm_sub_le ..)).trans ?_)
  simp only [norm_mul,Block.norm_unit,one_mul]
  rw [sq,two_mul,two_mul]
  exact add_le_add (add_le_add hb hc)
    (add_le_add (mul_le_mul ha hd (norm_nonneg _) ((norm_nonneg _).trans ha))
      (mul_le_mul hd ha (norm_nonneg _) ((norm_nonneg _).trans hd)))

theorem LinkSlope.curvature (h : LinkSlope U B) (hu : ShortLinks U A) :
    ‖curv U‖ ≤ 2*B + 2*A^2 := by
  refine curv_le_iff.mpr fun x => ?_
  rw [square_eq]
  refine (plaquette_estimate _ _ _ _ (hu x 0) (hu x 1) (h x 1 0) (h x 0 1)).trans_eq ?_
  rw [mesh,div_eq_mul_inv,← inv_pow]
  ring

end KS.WilsonHeat
