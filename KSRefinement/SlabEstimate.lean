import KSRefinement.SlabLocalization

/-!
# Estimate (G3) for bounded fields on the cover

The infinite-cover sums are absolutely convergent, which also allows
periodic input fields. Bounds use one weighted sum at the starting cell.
-/

noncomputable section
namespace KS.Slab
open Fiber Cover Real

variable {N : ℕ} {c : ℝ} {y : Site} {B : Field}

def boundedField (B : Field) := ∃ M : ℝ, 0 ≤ M ∧ ∀ e, |B e| ≤ M

def localWeight (c : ℝ) (z : Site) (B : Field) (b : Edge) :=
  exp (-decayRate c * size (b.1-z)) * |B b|

def localMass (c : ℝ) (z : Site) (B : Field) := ∑' b, localWeight c z B b

def extend (N : ℕ) (c : ℝ) (B : Field) : Field :=
  fun a => ∑' b, physical N c a b * B b

def derivative (N : ℕ) (A : Field) (a : Edge) (j : Dir) :=
  (N:ℝ)*(A (step a.1 j,a.2) - A a)

theorem weight_sum (hc : 0 < c) (hb : boundedField B) (z : Site) :
    Summable (localWeight c z B) := by
  obtain ⟨M,_,hm⟩ := hb
  have hs := (centered_mass (decayRate_pos hc) z).summable
  exact Summable.of_nonneg_of_le (fun b => mul_nonneg (exp_pos _).le (abs_nonneg _))
    (fun b => mul_le_mul_of_nonneg_left (hm b) (exp_pos _).le) (hs.mul_right M)

theorem weighted_bound (hc : 0 < c) (hb : boundedField B) (z : Site) {k : Edge → ℝ} {D : ℝ}
    (hk : ∀ b, |k b| ≤ D * exp (-decayRate c * size (b.1-z))) :
    Summable (fun b => k b * B b) ∧ |∑' b, k b * B b| ≤ D * localMass c z B := by
  have hw := (weight_sum hc hb z).mul_left D
  have hl (b : Edge) : ‖k b * B b‖ ≤ D * localWeight c z B b := by
    rw [Real.norm_eq_abs,abs_mul,localWeight,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk b) (abs_nonneg _)
  have hs := Summable.of_norm_bounded _ hw hl
  refine ⟨hs,?_⟩
  rw [← Real.norm_eq_abs,localMass,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs.norm).trans (hs.norm.tsum_le_tsum hl hw)

theorem extend_sum (hc : 0 < c) (hN : 0 < N) (hb : boundedField B) (a : Edge) :
    HasSum (fun b => physical N c a b * B b) (extend N c B a) :=
  (weighted_bound hc hb (cell N a.1) (k := physical N c a) (kernel_bound hc hN a.1 a.2)).1.hasSum

theorem derivative_sum (hc : 0 < c) (hN : 0 < N) (hb : boundedField B) (a : Edge) (j : Dir) :
    HasSum (fun b => increment N c a j b * B b) (derivative N (extend N c B) a j) := by
  have hh := ((extend_sum hc hN hb (step a.1 j,a.2)).sub (extend_sum hc hN hb a)).mul_left (N:ℝ)
  simpa only [increment,derivative,sub_mul,mul_assoc] using hh

theorem G3 (hc : 0 < c) (hN : 0 < N) (hb : boundedField B) (x : Site) (i j : Dir) :
    |extend N c B (x,i)| ≤ kernelCost c * localMass c (cell N x) B ∧
    |derivative N (extend N c B) (x,i) j| ≤ gradientCost c * localMass c (cell N x) B ∧
    ∀ y : Site, size y ≤ N →
      |derivative N (extend N c B) (x+y,i) j - derivative N (extend N c B) (x,i) j| ≤
        holderCost c * √(Strip.distance N y) * localMass c (cell N x) B := by
  refine ⟨(weighted_bound hc hb (cell N x) (k := physical N c (x,i)) (kernel_bound hc hN x i)).2,?_,?_⟩
  · rw [← (derivative_sum hc hN hb (x,i) j).tsum_eq]
    exact (weighted_bound hc hb (cell N x) (k := increment N c (x,i) j)
      (gradient_bound hc hN x i j)).2
  intro y hy
  have he := (derivative_sum hc hN hb (x+y,i) j).sub (derivative_sum hc hN hb (x,i) j)
  rw [← he.tsum_eq]
  simp only [← sub_mul]
  exact (weighted_bound hc hb (cell N x) (k := fun b =>
    increment N c (x+y,i) j b - increment N c (x,i) j b) (holder hc hN x hy i j)).2

end KS.Slab
