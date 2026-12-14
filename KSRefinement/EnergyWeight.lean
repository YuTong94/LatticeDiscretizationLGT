import KSRefinement.SlabVelocity

/-!
# Exponential weights centered at a coarse source

A step of one microscopic link changes at most one coarse cell.
The exponent is reduced if needed to make the weight ratio at most 3.
-/

noncomputable section
namespace KS.SlabTime
open Cover (Site Edge size cell step)
open Fiber (Dir)
open Real

variable {c : ℝ} {N : ℕ} {x y : Site}

def exponent (c : ℝ) := min (log 3) (Slab.decayRate c)
def weight (N : ℕ) (c : ℝ) (b : Edge) (x : Site) :=
  exp (-exponent c * size (b.1 - cell N x))

theorem exponent_pos (hc : 0 < c) : 0 < exponent c :=
  lt_min (log_pos (by norm_num)) (Slab.decayRate_pos hc)

theorem weight_pos (N : ℕ) (c : ℝ) (b : Edge) (x : Site) : 0 < weight N c b x :=
  exp_pos _

theorem weight_le (hc : 0 < c) (N : ℕ) (b : Edge) (x : Site) : weight N c b x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exponent_pos hc).le)
    (Nat.cast_nonneg _))

theorem weight_dom (N : ℕ) (c : ℝ) (b : Edge) (x : Site) :
    exp (-Slab.decayRate c * size (b.1 - cell N x)) ≤ weight N c b x :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))

theorem size_unit (i : Dir) : size (Pi.single i 1) ≤ 1 := by
  apply Finset.sup_le_iff.mpr
  intro j _
  rw [Pi.single_apply]
  split <;> simp

theorem cell_step (hN : 0 < N) (x : Site) (hy : size y ≤ 1) :
    size (cell N (x+y) - cell N x) ≤ 1 := by
  have hn : (0:ℤ) < N := by exact_mod_cast hN
  apply Finset.sup_le_iff.mpr
  intro i _
  have hh := (Cover.coord_le y i).trans hy
  have hu := Int.ediv_le_ediv hn (show x i + y i ≤ x i + (1:ℤ) * N by omega)
  have hl := Int.ediv_le_ediv hn (show x i + (-1:ℤ) * N ≤ x i + y i by omega)
  rw [Int.add_mul_ediv_right _ _ hn.ne'] at hu hl
  simp only [Pi.sub_apply,cell,Pi.add_apply]
  omega

theorem weight_step (hc : 0 < c) (hN : 0 < N) (b : Edge) (x : Site)
    (hy : size y ≤ 1) : weight N c b (x+y) ≤ 3 * weight N c b x := by
  have he : size (b.1 - cell N x) ≤ size (b.1 - cell N (x+y)) + 1 := by
    rw [show b.1 - cell N x = b.1 - cell N (x+y) + (cell N (x+y) - cell N x) by abel]
    exact (Cover.size_add _ _).trans (Nat.add_le_add_left (cell_step hN x hy) _)
  have he' : (size (b.1 - cell N x):ℝ) ≤ (size (b.1 - cell N (x+y)):ℝ) + 1 := by
    exact_mod_cast he
  have hl : exponent c ≤ log 3 := min_le_left _ _
  rw [weight,weight,← exp_log (by norm_num : (0:ℝ) < 3),← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he' (exponent_pos hc).le,hl]

theorem weight_control (hc : 0 < c) (hN : 0 < N) (b : Edge) : Weight (weight N c b) := by
  refine ⟨fun _ => (weight_pos _ _ _ _).le,fun x i => weight_step hc hN b x (size_unit i),?_⟩
  intro x i
  rw [back,sub_eq_add_neg]
  exact weight_step hc hN b x (by rw [Cover.size_neg]; exact size_unit i)

theorem difference_bound (hc : 0 < c) (hN : 0 < N) (b : Edge) (x : Site)
    (hy : size y ≤ 1) (i j : Dir) :
    |Slab.increment N c (x+y,i) j b - Slab.increment N c (x,i) j b| ≤
      Slab.holderCost c / √(N:ℝ) * weight N c b x := by
  refine (Slab.holder hc hN x (hy.trans hN) i j b).trans ?_
  have he : √(Strip.distance N y) ≤ 1 / √(N:ℝ) := by
    rw [Strip.distance,sqrt_div (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (sqrt_le_one.mpr (by exact_mod_cast hy)) (sqrt_nonneg _)
  have hh := Slab.holderCost_pos hc
  have hh' := (mul_le_mul_of_nonneg_left he hh.le).trans_eq
    (show Slab.holderCost c * (1 / √(N:ℝ)) = Slab.holderCost c / √(N:ℝ) by ring)
  exact mul_le_mul hh' (weight_dom N c b x) (exp_pos _).le (by positivity)

end KS.SlabTime
