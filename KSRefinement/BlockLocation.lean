import KSRefinement.BlockGauge

/-!
# Location of the microscopic samples of a single output link

Both the tent average and the short telescoping walk are included.
All displacements below are measured in input cells.
-/

noncomputable section
namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge cell size anchor)

variable {M N : ℕ} {c α : ℝ}

private theorem cell_bound (hM : 0 < M) (hN : 0 < N) (x u : ℤ) (hu : u.natAbs ≤ 4*M) :
    (((M:ℤ)*x + u) / ((M*N:ℕ):ℤ) - x / (N:ℤ)).natAbs ≤ 6 := by
  have hm : (0:ℤ) < M := by exact_mod_cast hM
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  have hp := mul_pos hm hn
  let X := (M:ℤ)*x+u
  have he : ((M:ℤ)*N) * (X / ((M:ℤ)*N) - x / N) =
      (M:ℤ)*(x % N) + u - X % ((M:ℤ)*N) := by
    have hs := Int.mul_ediv_add_emod X ((M:ℤ)*N)
    have hr := Int.mul_ediv_add_emod x (N:ℤ)
    unfold X at *
    linear_combination hs - (M:ℤ)*hr
  have hr := mul_lt_mul_of_pos_left (Int.emod_lt_of_pos x hn) hm
  have hr' := mul_nonneg hm.le (Int.emod_nonneg x hn.ne')
  have hs := Int.emod_lt_of_pos X hp
  have hs' := Int.emod_nonneg X hp.ne'
  have hh : (M:ℤ) ≤ (M:ℤ)*N := le_mul_of_one_le_right hm.le (by omega)
  have h₁ := le_of_mul_le_mul_left (show ((M:ℤ)*N) *
      (X / ((M:ℤ)*N) - x / N) ≤ (M:ℤ)*N * 6 by rw [he]; omega) hp
  have h₂ := le_of_mul_le_mul_left (show ((M:ℤ)*N) * (-6) ≤ (M:ℤ)*N *
      (X / ((M:ℤ)*N) - x / N) by rw [he]; omega) hp
  rw [Nat.cast_mul]
  change (X / ((M:ℤ)*N) - x / (N:ℤ)).natAbs ≤ 6
  omega

theorem location (hM : 0 < M) (hN : 0 < N) (a : Edge) (j : Dir) (s : Sample M)
    {k : ℕ} (hk : k ≤ M) :
    size (cell (M*N) (walk (sample a s).1 j k) - cell N a.1) ≤ 6 := by
  refine Finset.sup_le_iff.mpr fun i _ => ?_
  have ho : (offset a.2 s i).natAbs ≤ 3*M := by
    have h₀ := (s.1 i).isLt
    have h₁ := (s.2.1 i).isLt
    have h₂ := s.2.2.isLt
    simp only [offset,Pi.add_apply,Pi.neg_apply,anchor,Pi.single_apply]
    split <;> omega
  have he : (offset a.2 s i + (Pi.single j (k:ℤ) : Site) i).natAbs ≤ 4*M := by
    rw [Pi.single_apply]; split <;> omega
  change ((walk (sample a s).1 j k i) / ((M*N:ℕ):ℤ) - a.1 i / (N:ℤ)).natAbs ≤ 6
  have h : walk (sample a s).1 j k i =
      (M:ℤ) * a.1 i + (offset a.2 s i + (Pi.single j (k:ℤ) : Site) i) := by
    simp only [walk,sample,Pi.add_apply,Pi.smul_apply,add_assoc]
    rw [nsmul_eq_mul]
  rw [h]
  exact cell_bound hM hN _ _ he

theorem move_decay (hα : 0 < α) {x z : Site} (hz : size (z-x) ≤ 6) (y : Site) :
    exp (-α * size (y-z)) ≤ exp (6*α) * exp (-α * size (y-x)) := by
  have hn : size (y-x) ≤ size (y-z) + 6 := by
    rw [show y-x = (y-z)+(z-x) by abel]
    exact (Cover.size_add _ _).trans (Nat.add_le_add_left hz _)
  have hh : (size (y-x):ℝ) ≤ (size (y-z):ℝ)+6 := by exact_mod_cast hn
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hh hα.le]

end KS.Block
