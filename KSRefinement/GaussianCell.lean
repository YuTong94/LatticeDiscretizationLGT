import KSRefinement.SlabExponent

/-!
# Estimate (G3) on enlarged cells

We compare both evaluation points to one fixed cell. For points further
apart than a cell the gradient bound alone pays for the difference.
The same argument works for an arbitrary intermediate spacing.
-/

noncomputable section
namespace KS.Slab
open Cover Fiber Real

variable {N D : ℕ} {c γ : ℝ} {u z : Site} {B : Field}

/-- Joint bound for the field, first differences and their Hölder quotient
on a cell with D layers of neighboring cells. The last inequality is in
product form, including coincident sites. -/
def CellBound (N D : ℕ) (z : Site) (γ K : ℝ) (A : Field) : Prop :=
  ∀ x : Site, size (cell N x-z) ≤ D → ∀ i j : Dir,
    |A (x,i)| ≤ K ∧ |derivative N A (x,i) j| ≤ K ∧
    ∀ y : Site, size (cell N y-z) ≤ D →
      |derivative N A (y,i) j - derivative N A (x,i) j| ≤ K * (Strip.distance N (y-x))^γ

theorem mass_nonneg (c : ℝ) (z : Site) (B : Field) : 0 ≤ localMass c z B :=
  tsum_nonneg fun _ => mul_nonneg (exp_pos _).le (abs_nonneg _)

theorem shift_mass (hc : 0 < c) (hb : boundedField B) (hu : size (u-z) ≤ D) :
    localMass c u B ≤ exp (D * decayRate c) * localMass c z B := by
  unfold localMass
  rw [← tsum_mul_left]
  refine (weight_sum hc hb u).tsum_le_tsum ?_ ((weight_sum hc hb z).mul_left _)
  intro b
  unfold localWeight
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [← exp_add,exp_le_exp]
  have hn : size (b.1-z) ≤ size (b.1-u) + D := by
    rw [show b.1-z = b.1-u+(u-z) by abel]
    exact (size_add _ _).trans (Nat.add_le_add_left hu _)
  have hh : (size (b.1-z):ℝ) ≤ (size (b.1-u):ℝ)+D := by exact_mod_cast hn
  linarith only [mul_le_mul_of_nonneg_left hh (decayRate_pos hc).le]

/-- One constant for all three estimates. -/
def collarCost (c : ℝ) (D : ℕ) (F G H : ℝ) := (F + 2*G + H) * exp (D * decayRate c)

theorem cell_estimate (hc : 0 < c) (h₀ : 0 < γ) (hN : 0 < N)
    (hb : boundedField B) (D : ℕ) (z : Site) {A : Field} {F G H : ℝ}
    (hf : 0 ≤ F) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (ha : ∀ (x : Site) (i j : Dir),
      |A (x,i)| ≤ F * localMass c (cell N x) B ∧
      |derivative N A (x,i) j| ≤ G * localMass c (cell N x) B ∧
      ∀ y : Site, size y ≤ N →
        |derivative N A (x+y,i) j - derivative N A (x,i) j| ≤
          H * (Strip.distance N y)^γ * localMass c (cell N x) B) :
    CellBound N D z γ (collarCost c D F G H * localMass c z B) A := by
  intro x hx i j
  let L := exp (D * decayRate c) * localMass c z B
  have hl : 0 ≤ L := mul_nonneg (exp_pos _).le (mass_nonneg _ _ _)
  have hx' : localMass c (cell N x) B ≤ L := shift_mass hc hb hx
  have bound {w : Site} (hw : size (cell N w-z) ≤ D) :
      |derivative N A (w,i) j| ≤ G * L :=
    (ha w i j).2.1.trans (mul_le_mul_of_nonneg_left (shift_mass hc hb hw) hg)
  rw [collarCost,mul_assoc]
  refine ⟨(ha x i j).1.trans (mul_le_mul (by linarith) hx' (mass_nonneg _ _ _)
    (by positivity)), (bound hx).trans (mul_le_mul_of_nonneg_right (by linarith) hl), ?_⟩
  intro y hy
  have hd := Real.rpow_nonneg (Strip.distance_nonneg N (y-x)) γ
  by_cases h : size (y-x) ≤ N
  · have he := (ha x i j).2.2 (y-x) h
    rw [show x + (y-x) = y by abel,mul_right_comm H] at he
    exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) hx'
      (mass_nonneg _ _ _) (by positivity)) hd)
  have hr : 1 ≤ (Strip.distance N (y-x))^γ := by
    apply Real.one_le_rpow _ h₀.le
    rw [Strip.distance, le_div_iff₀ (by positivity : (0:ℝ) < N), one_mul]
    exact_mod_cast (le_of_not_ge h)
  refine (abs_sub _ _).trans ((add_le_add (bound hy) (bound hx)).trans ?_)
  rw [← add_mul]
  exact (mul_le_mul_of_nonneg_right (show G+G ≤ F+2*G+H by linarith) hl).trans
    (le_mul_of_one_le_right (mul_nonneg (by positivity) hl) hr)

theorem G3_cell (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1) (hN : 0 < N)
    (hb : boundedField B) (D : ℕ) (z : Site) :
    CellBound N D z γ (collarCost c D (kernelCost c) (gradientCost c) (exponentCost c γ) *
      localMass c z B) (extend N c B) :=
  cell_estimate hc h₀ hN hb D z (kernelCost_pos hc).le (gradientCost_pos hc).le
    (exponentCost_pos hc hγ).le (G3_exponent hc h₀ hγ hN hb)

end KS.Slab

namespace KS.Block
open Cover Fiber Real
open Slab (boundedField localMass weighted_bound)

variable {M N : ℕ} {c γ : ℝ} {B : Field}

def interpolate (M N : ℕ) (c : ℝ) (B : Field) : Field :=
  fun a => ∑' b, induced M N c a b * B b

theorem interpolate_sum (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hb : boundedField B) (a : Edge) :
    HasSum (fun b => induced M N c a b * B b) (interpolate M N c B a) :=
  (weighted_bound hc hb (cell N a.1) (k := induced M N c a)
    (field_bound hc hM hN a)).1.hasSum

theorem interpolate_diff (hc : 0 < c) (hM : 0 < M) (hN : 0 < N)
    (hb : boundedField B) (a : Edge) (j : Dir) :
    HasSum (fun b => derivative M N c a j b * B b)
      (Slab.derivative N (interpolate M N c B) a j) := by
  have hh := ((interpolate_sum hc hM hN hb (step a.1 j,a.2)).sub
    (interpolate_sum hc hM hN hb a)).mul_left (N:ℝ)
  simpa only [derivative,Slab.derivative,sub_mul,mul_assoc] using hh

theorem G3_cell (hc : 0 < c) (h₀ : 0 < γ) (hγ : γ < 1) (hM : 0 < M) (hN : 0 < N)
    (hb : boundedField B) (D : ℕ) (z : Site) :
    Slab.CellBound N D z γ (Slab.collarCost c D (kernelCost c) (gradientCost c)
      (exponentCost c γ) * localMass c z B) (interpolate M N c B) := by
  apply Slab.cell_estimate hc h₀ hN hb D z (kernelCost_pos hc).le (gradientCost_pos hc).le
    (mul_pos (Slab.exponentCost_pos hc hγ) (exp_pos _)).le
  intro x i j
  refine ⟨(weighted_bound hc hb (cell N x) (k := induced M N c (x,i))
    (field_bound hc hM hN (x,i))).2, ?_, ?_⟩
  · rw [← (interpolate_diff hc hM hN hb (x,i) j).tsum_eq]
    exact (weighted_bound hc hb (cell N x) (k := derivative M N c (x,i) j)
      (derivative_bound hc hM hN (x,i) j)).2
  intro y hy
  have he := (interpolate_diff hc hM hN hb (x+y,i) j).sub
    (interpolate_diff hc hM hN hb (x,i) j)
  rw [← he.tsum_eq]
  simp only [← sub_mul]
  exact (weighted_bound hc hb (cell N x) (k := fun b =>
    derivative M N c (x+y,i) j b - derivative M N c (x,i) j b)
    (holder_exponent hc h₀ hγ hM hN x hy i j)).2

end KS.Block
