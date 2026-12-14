import KSRefinement.LinearBlock

/-!
# Evaluation of the spatial block on one alias

The normalization is 1/P⁷. Two independent three-dimensional offsets
produce the vertex weight and one independent longitudinal offset
produces the remaining directional box.
-/

noncomputable section
namespace KS.Block
open Fiber Strip Finset Real
open Cover (Site Edge anchor)
open scoped ComplexConjugate

variable {P : ℕ} {c : ℝ}

theorem sum_axis (hP : 0 < P) (rev : Bool) (z : Point) (m : Alias P) (i : Dir) :
    ∑ j : Fin P, Strip.wave rev z m i ^ j.val = (P:ℂ) * box rev z m i := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Strip.wave rev z m i ^ j),box,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hP.ne')]

theorem cube_sum (hP : 0 < P) (rev : Bool) (z : Point) (m : Alias P) :
    ∑ a : Alias P, ∏ i, Strip.wave rev z m i ^ (a i).val =
      (P:ℂ)^3 * ∏ i, box rev z m i := by
  rw [← Fintype.prod_sum (fun i (j : Fin P) => Strip.wave rev z m i ^ j.val)]
  simp only [sum_axis hP,prod_mul_distrib,prod_const,card_univ,Dir,Fintype.card_fin]

theorem anchor_sum (hP : 0 < P) (z : Point) (m : Alias P) :
    ∑ a : Alias P, plane z m (anchor a) =
      (P:ℂ)^3 * ∏ i, box false z m i := by
  simp only [plane,anchor,zpow_natCast,cube_sum hP]

theorem reflected_sum (hP : 0 < P) (z : Point) (m : Alias P) :
    ∑ a : Alias P, plane z m (-anchor a) =
      (P:ℂ)^3 * ∏ i, box true z m i := by
  simp only [plane,anchor,Pi.neg_apply,zpow_neg,zpow_natCast,← inv_pow,wave_inv,cube_sum hP]

theorem offset_sum (hP : 0 < P) (z : Point) (m : Alias P) (i : Dir) :
    ∑ s : Sample P, plane z m (offset i s) = (P:ℂ)^7 * link false z m i := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,offset,plane_add,plane_axis,zpow_natCast]
  rw [show (∑ u : Alias P, ∑ w : Alias P, ∑ j : Fin P,
      plane z m (anchor u) * plane z m (-anchor w) * Strip.wave false z m i ^ j.val) =
      (∑ u : Alias P, plane z m (anchor u)) * (∑ w : Alias P, plane z m (-anchor w)) *
        ∑ j : Fin P, Strip.wave false z m i ^ j.val by
          simp only [← mul_sum,← sum_mul]]
  rw [anchor_sum hP,reflected_sum hP,sum_axis hP,link,vertex,prod_mul_distrib]
  ring

theorem mean_offset (hP : 0 < P) (z : Point) (m : Alias P) (i : Dir) :
    mean P (fun s => plane z m (offset i s)) = link false z m i := by
  have hp : (P:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  rw [mean,offset_sum hP,mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]

theorem block_plane (hP : 0 < P) (θ : Momentum) (m : Alias P)
    (v : Dir → ℂ) (a : Edge) :
    block P (fun e => plane (center θ) m e.1 * v e.2) a =
      character (center θ) a.1 * (Tent.link P (Tent.shifted θ m) a.2 * v a.2) := by
  unfold block
  simp only [sample,plane_add,plane_coarse hP]
  have h (s : Sample P) : character (center θ) a.1 * plane (center θ) m (offset a.2 s) * v a.2 =
      plane (center θ) m (offset a.2 s) * (character (center θ) a.1 * v a.2) := by ring
  simp only [h,mean_mul,mean_offset hP,link_real]
  ring

theorem block_reconstruct (hP : 0 < P) (hc : 0 < c) (θ : Momentum) (v : Vector) (a : Edge) :
    block P (fun e => reconstruct P c e.1 e.2 v (center θ)) a = Cover.probe θ v a := by
  unfold Strip.reconstruct
  rw [block_sum P a univ (fun m e =>
    plane (center θ) m e.1 * lift P c (center θ) v (m,e.2))]
  have hh (m : Alias P) := block_plane hP θ m (fun i => lift P c (center θ) v (m,i)) a
  simp only [hh,← mul_sum]
  rw [← L_apply,Strip.constraints hc hP]
  rfl

end KS.Block
