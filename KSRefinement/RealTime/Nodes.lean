import KSRefinement.RealTime.Grid

/-!
# Interior samples common to both lattices

Use a disk of radius 15r about 16r, with r = D/32. Rounding the nodes
to the shared grid preserves half the intended separation.
-/
noncomputable section
namespace KS.RealTime.Sampling
open Real Metric Finset Set
variable {r δ : ℝ} {N : ℕ}

structure Nodes (r δ : ℝ) (N : ℕ) where
  step : Fin N → ℕ
  interior : ∀ i, 32*r/3 ≤ step i*δ ∧ step i*δ ≤ 2*(32*r)/3
  apart : ∀ i j, i < j →
    (j.val - (i.val:ℝ))*(32*r) ≤ 6*N*(step j * δ - step i * δ)

theorem nodes_exist (hr : 0 < r) (hd : 0 < δ) (hn : 0 < N)
    (hf : N*δ ≤ 32*r/6) : Nonempty (Nodes r δ N) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let t (i : Fin N) := 32*r/3 + (i.val+1)*(32*r/3)/N
  have h (i : Fin N) : ∃ j : ℕ, j*δ ≤ t i ∧ t i-j*δ < δ := by
    obtain ⟨_,⟨j,rfl⟩,_,ha,hb⟩ := grid_floor hd (show 0 ≤ t i by unfold t; positivity)
    exact ⟨_,ha,hb⟩
  choose k hk he using h
  have hx (i : Fin N) : N*t i = N*(32*r/3)+(i.val+1)*(32*r/3) := by
    unfold t
    rw [mul_add,mul_div_cancel₀ _ hN.ne']
  refine ⟨k,?_,?_⟩
  · intro i
    have hi : (i.val:ℝ)+1 ≤ N := by exact_mod_cast i.isLt
    have hb : (i.val+1)*(32*r/3)/N ≤ 32*r/3 :=
      (div_le_iff₀ hN).mpr (by
        rw [mul_comm (32*r/3)]
        exact mul_le_mul_of_nonneg_right hi (by positivity))
    constructor
    · apply le_of_mul_le_mul_left _ hN
      linarith only [mul_lt_mul_of_pos_left (he i) hN,hf,hx i,
        show (0:ℝ) ≤ (i.val:ℝ)*r by positivity,hr]
    specialize hk i
    unfold t at hk
    linarith
  intro i j hij
  have h₁ : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,hf,hx i,hx j,
    mul_le_mul_of_nonneg_left (hk i) hN.le,mul_lt_mul_of_pos_left (he j) hN]

namespace Nodes
variable (X : Nodes r δ N)

def point (i : Fin N) := (↑(X.step i*δ : ℝ) : ℂ)

theorem near (i : Fin N) : dist (X.point i) (↑(16*r:ℝ):ℂ) ≤ 6*r := by
  rw [point,dist_eq_norm_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
  obtain ⟨ha,hb⟩ := X.interior i
  constructor <;> linarith

theorem separation (i j : Fin N) :
    |(j.val:ℝ)-i.val| * (32*r) ≤ 6*N*‖X.point i-X.point j‖ := by
  rw [point,point,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rcases lt_trichotomy i j with h|h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le)),abs_sub_comm]
    exact (X.apart i j h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · subst j
    simp
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.le))]
  exact (X.apart j i h).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

theorem injective (hr : 0 < r) : Function.Injective X.point := by
  intro i j he
  have h := X.separation i j
  rw [he,sub_self,norm_zero,mul_zero] at h
  have hz := abs_nonpos_iff.mp (nonpos_of_mul_nonpos_left h (by positivity))
  exact Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hz).symm)

end Nodes
end KS.RealTime.Sampling
