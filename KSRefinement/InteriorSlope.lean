import KSRefinement.ClassicalTransfer

/-!
# From comparison of function values to a transfer of Jacobians

Take the supremum over the entire coordinate cube after interpolation.
Testing a row against its signs gives its absolute sum, independently
of the number of input coordinates.
-/
noncomputable section
namespace KS.Decay
open Smooth Real Finset Set
open scoped Classical Matrix

variable {I J Z : Type} [Fintype J] [PseudoMetricSpace Z] {p : I → Z}
  {z : Z} {R η C D δ : ℝ}

theorem InteriorRows.of_apply {A : Matrix I J ℝ}
    (h : ∀ v : J → ℝ, ‖v‖ ≤ 1 → InteriorError p z R η C (A *ᵥ v)) :
    InteriorRows p z R η C A := by
  intro i
  let v := fun j => if 0 ≤ A i j then (1:ℝ) else -1
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    unfold v
    split <;> simp
  have he : (A *ᵥ v) i = ∑ j, |A i j| := by
    refine sum_congr rfl fun j _ => ?_
    dsimp only [v]
    split
    next h => rw [mul_one,abs_of_nonneg h]
    next h => rw [mul_neg_one,abs_of_neg (lt_of_not_ge h)]
  have hh := h v hv i
  rwa [he,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at hh

def slopeCost (δ C D : ℝ) := 2*C/δ + D*δ

theorem slope_nonneg (hδ : 0 < δ) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    0 ≤ slopeCost δ C D := by unfold slopeCost; positivity

theorem InteriorError.slope [Fintype I] {F G : ℝ → I → ℝ}
    (he : 0 ≤ η) (hδ : 0 < δ) (hd : 0 ≤ D)
    (hf : ∀ t ∈ Icc (0:ℝ) δ, HasDerivAt F (G t) t)
    (hg : ∀ t ∈ Icc (0:ℝ) δ, DifferentiableAt ℝ G t ∧ ‖deriv G t‖ ≤ D)
    (hv : ∀ t ∈ Icc (0:ℝ) δ, InteriorError p z R η C (F t)) :
    InteriorError p z R (η/2) (slopeCost δ C D) (G 0) := by
  intro i
  let b := clearance z R (p i)
  let e := exp (-(η/2)*b)
  have hb : 0 ≤ b := clearance_nonneg ..
  have hp : 0 < e := exp_pos _
  have hl : e ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb)
  have hs : 0 < δ*e := mul_pos hδ hp
  have ht : Icc 0 (δ*e) ⊆ Icc 0 δ := Icc_subset_Icc_right
    (mul_le_of_le_one_right hδ.le hl)
  have h₂ := Smooth.local_line (F := fun t => F t i) (G := fun t => G t i)
    (H := fun t => deriv G t i) (A := C*exp (-η*b)) hs hd
    (fun t h => hasDerivAt_pi.mp (hf t (ht h)) i)
    (fun t h => hasDerivAt_pi.mp (hg t (ht h)).1.hasDerivAt i)
    (fun t h => (hv t (ht h)).error i)
    (fun t h => (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm _ _).trans (hg t (ht h)).2))
  have hw : innerWeight z R (η/2) (p i) = e⁻¹ := by
    rw [innerWeight,show e = exp (-(η/2)*b) from rfl,neg_mul,exp_neg,inv_inv]
  have heq : exp (-η*b) = e^2 := by
    rw [sq,show e = exp (-(η/2)*b) from rfl,← exp_add]
    congr 1
    ring
  rw [hw,inv_mul_le_iff₀ hp]
  refine h₂.trans_eq ?_
  rw [heq,slopeCost]
  field_simp
  ring

end KS.Decay
