import KSRefinement.BlockNesting
import KSRefinement.DyadicKernel

/-!
# Changing the microscopic spacing in any induced derivative

Pair the derivative samples at the two microscopic spacings. A common
site estimate and a displacement by at most three fine mesh units
suffice. The constant is independent of both ratios.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Real Cover

variable {N : ℕ} {c : ℝ} {y : Site}

def stepCost (c : ℝ) := pointCost c + 2 * Slab.holderCost c

theorem stepCost_pos (hc : 0 < c) : 0 < stepCost c :=
  add_pos (pointCost_pos hc) (mul_pos zero_lt_two (Slab.holderCost_pos hc))

theorem short_distance (hN : 0 < N) (hy : size y ≤ 3) :
    quarter N * √(Strip.distance (2*N) y) ≤ 2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  apply le_of_sq_le_sq _ zero_le_two
  rw [mul_pow,quarter_sq,sq_sqrt (Strip.distance_nonneg _ _),Strip.distance,Nat.cast_mul,
    Nat.cast_ofNat,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hs : √(N:ℝ) ≤ (N:ℝ) := Real.sqrt_le_iff.mpr
    ⟨hn.le, le_self_pow₀ (by exact_mod_cast hN) (by decide)⟩
  have ht : (size y:ℝ) ≤ 3 := by exact_mod_cast hy
  exact (mul_le_mul hs ht (Nat.cast_nonneg _) hn.le).trans (by linarith only [hn])

theorem nearby (hc : 0 < c) (hN : 2 ≤ N) (x : Site) (hy : size y ≤ 3)
    (i j : Dir) (b : Edge) :
    quarter N * |Slab.increment N c (x,i) j b -
      Slab.increment (2*N) c ((2:ℕ) • x + y,i) j b| ≤ stepCost c := by
  have hp : 0 < N := by omega
  have h2 := Nat.mul_pos (by decide : 0 < 2) hp
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _
    (Slab.increment (2*N) c ((2:ℕ) • x,i) j b) _) (quarter_pos hp).le).trans ?_
  rw [mul_add,stepCost,abs_sub_comm (Slab.increment (2*N) c ((2:ℕ) • x,i) j b)]
  apply add_le_add (increment_error hc hp x i j b)
  refine (mul_le_mul_of_nonneg_left
    (Slab.holder hc h2 _ (hy.trans (by omega)) i j b) (quarter_pos hp).le).trans ?_
  have hd := Slab.holderCost_pos hc
  have he (z : Site) : exp (-Slab.decayRate c * size z) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Slab.decayRate_pos hc).le) (Nat.cast_nonneg _))
  rw [← mul_assoc]
  refine (mul_le_of_le_one_right (mul_nonneg (quarter_pos hp).le
    (mul_nonneg hd.le (sqrt_nonneg _))) (he _)).trans ?_
  rw [mul_comm (Slab.holderCost c),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (short_distance hp hy) hd.le

end KS.Dyadic

namespace KS.Block
open Fiber Real Finset
open Cover (Site Edge size anchor)
open KS.Dyadic (quarter quarter_pos stepCost)

variable {M N : ℕ} {c : ℝ}

theorem position_two (a : Edge) (j : Dir) (s : Path 2) :
    ∃ y : Site, size y ≤ 3 ∧ position a j s = ((2:ℕ) • a.1 + y,a.2) := by
  refine ⟨offset a.2 s.1 + Pi.single j (s.2.val:ℤ),?_,?_⟩
  · apply Finset.sup_le_iff.mpr
    intro i _
    have h₁ := (s.1.1 i).isLt
    have h₂ := (s.1.2.1 i).isLt
    have h₃ := s.1.2.2.isLt
    have h₄ := s.2.isLt
    simp only [offset,Pi.add_apply,Pi.neg_apply,anchor,Pi.single_apply]
    split_ifs <;> omega
  simp only [position,along,walk,sample,add_assoc]

theorem derivative_avg (hM : 0 < M) (N : ℕ) (c : ℝ) (a : Edge) (j : Dir) (b : Edge) :
    derivative M N c a j b =
      pathAvg M (fun s => Slab.increment (M*N) c (position a j s) j b) := by
  rw [derivative_eq hM,pathAvg_eq]
  rfl

theorem derivative_split (hM : 0 < M) (N : ℕ) (c : ℝ) (a : Edge) (j : Dir) (b : Edge) :
    derivative (2*M) N c a j b = pathAvg M (fun s => pathAvg 2
      (fun t => Slab.increment (2*(M*N)) c (position (position a j s) j t) j b)) := by
  rw [Nat.mul_comm 2 M,derivative_avg (Nat.mul_pos hM (by decide)),pathAvg_split]
  simp only [position_join,show M * 2 * N = 2 * (M*N) by ring]

theorem derivative_step (hc : 0 < c) (hM : 0 < M) (hN : 2 ≤ N)
    (a : Edge) (j : Dir) (b : Edge) :
    |derivative M N c a j b - derivative (2*M) N c a j b| ≤ stepCost c / quarter (M*N) := by
  have hn : 2 ≤ M*N := hN.trans (Nat.le_mul_of_pos_left _ hM)
  rw [derivative_avg hM,derivative_split hM,pathAvg_sub]
  apply pathAvg_bound hM
  intro s
  rw [← pathAvg_const (by decide : 0 < 2) (Slab.increment _ _ _ _ _),pathAvg_sub]
  apply pathAvg_bound (by decide)
  intro t
  obtain ⟨y,hy,he⟩ := position_two (position a j s) j t
  rw [he,le_div_iff₀ (quarter_pos (by omega)),mul_comm]
  exact Dyadic.nearby hc hn _ hy _ _ b

end KS.Block
