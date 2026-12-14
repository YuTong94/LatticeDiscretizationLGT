import KSRefinement.TrialPeak

/-!
# Absorbing the magnetic energy by the radial electric derivative

The single-link inequality holds at both endpoints of the trace
interval. In particular no logarithmic derivative is taken at zeros.
-/

noncomputable section
namespace KS.Micro
open Hamiltonian Wilson Energy Real Finset Hamiltonian.Poly Hamiltonian.Poly.Single

variable {N m : ℕ} [NeZero N] {G a : ℝ}

theorem trial_link (hg : 0 < G) (hm : 2 ≤ m) (e : Link N) (U : Config N) :
    (exceptAt (fun _ => peak m) e U * component G (peak m) (U e.1 e.2)).re ≤
      (3*G*m/16 - G*(m:ℝ)^2/16 * localCost 1 U e.1 e.2) * (trial N m U).re := by
  let P := ∏ b ∈ univ.erase e, base (U b.1 b.2)^m
  have hp : 0 ≤ P := prod_nonneg (fun _ _ => pow_nonneg (base_nonneg _) m)
  have he : exceptAt (fun _ => peak m) e U = (P:ℂ) := by
    simp only [exceptAt,peak_eval,P,Complex.ofReal_prod]
  rw [trial,split_tensor _ e,he,peak_eval]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero,localCost,q,Pi.one_apply,inv_one,one_mul]
  exact (mul_le_mul_of_nonneg_left (peak_le hg hm (U e.1 e.2)) hp).trans_eq (by ring)

theorem trial_electric (hg : 0 < G) (hm : 2 ≤ m) (U : Config N) :
    (electric G (trial N m) U).re ≤
      (3*G*m/16 * edges N - G*(m:ℝ)^2/16 * shiftCost 1 U) * (trial N m U).re := by
  have he : ∀ _ : Link N, Single.Good (peak m) := fun _ => radial_good _ _ _
  have hh := sum_le_sum (s := (univ : Finset (Link N))) fun e _ => trial_link hg hm e U
  rw [trial,tensor_energy _ _ he,ContinuousMap.sum_apply,Complex.re_sum]
  simp only [tensor_update,Single.Good.generator,ContinuousMap.coe_mk]
  refine hh.trans_eq ?_
  rw [← sum_mul,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_comm (Fintype.card (Link N) : ℝ)]
  rfl

theorem magnetic_le (hg : 0 < G) (hb : 4/(G*a^2) * 16 ≤ G*(m:ℝ)^2/16) (U : Config N) :
    potential G a U ≤ G*(m:ℝ)^2/16 * shiftCost 1 U := by
  have h := energy_le U 1
  have hs : shiftCost U 1 = shiftCost 1 U := sum_congr rfl fun _ _ => q_symm _ _
  rw [energy_one,mul_zero,zero_add,hs] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4/(G*a^2))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (shift_nonneg _ _)

theorem trial_graph (hg : 0 < G) (hm : 2 ≤ m) (hb : 4/(G*a^2)*16 ≤ G*(m:ℝ)^2/16) :
    ∃ g : CF N, Graph G a (trial N m) g ∧
      ∀ U, (g U).re ≤ 3*G*m/16 * edges N * (trial N m U).re := by
  refine ⟨_,(electric_graph (trial_mem N m) G).insertPotential a,fun U => ?_⟩
  change (electric G (trial N m) U + (potential G a U:ℂ) * trial N m U).re ≤ _
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  have h := mul_le_mul_of_nonneg_right (magnetic_le hg hb U) (trial_nonneg m U)
  linarith only [h,trial_electric hg hm U]

end KS.Micro
