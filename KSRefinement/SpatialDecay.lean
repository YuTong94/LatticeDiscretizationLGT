import KSRefinement.SpatialParent

/-!
# From three-dimensional row decay to two-dimensional mass

The spatial envelope is shared by every time slice. Its normalized
sum is bounded independently of the number of time coordinates.
-/
noncomputable section
namespace KS.Reconstruction.Spatial
open Flat KS.Grid Cover Wilson Decay Finset Real Tile Tile.Box Tile.ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T M P s n i j l k : ℕ} [NeZero N] [NeZero T] [NeZero M] [NeZero P]
  {μ r a b C D : ℝ}

def kernel (μ : ℝ) (x y : Vertex N) :=
  exp (-(μ/2) * cyclic y.1 x.1) * exp (-(μ/2) * cyclic y.2 x.2)

def kernelCost (μ : ℝ) := (2 / (1 - exp (-(μ/2))))^2

theorem kernelCost_nonneg (μ : ℝ) : 0 ≤ kernelCost μ := sq_nonneg _

omit [NeZero N] in
theorem kernel_nonneg (μ : ℝ) (x y : Vertex N) : 0 ≤ kernel μ x y :=
  mul_nonneg (exp_pos _).le (exp_pos _).le

theorem kernel_sum (hμ : 0 < μ) (y : Vertex N) :
    ∑ x, kernel μ x y ≤ kernelCost μ := by
  rw [Fintype.sum_prod_type,kernelCost,sq]
  simp only [kernel,← mul_sum,← sum_mul]
  have h := cyclic_sum (half_pos hμ) y.1
  have hh := sum_nonneg (s := univ) (fun x _ => (exp_pos (-(μ/2)*cyclic y.1 x)).le)
  exact mul_le_mul h (cyclic_sum (half_pos hμ) y.2) (sum_nonneg fun _ _ => (exp_pos _).le)
    (hh.trans h)

omit [NeZero N] [NeZero T] in
theorem kernel_dom (hμ : 0 ≤ μ) (z w : Center N T) :
    exp (-(μ * dist z w)) ≤ kernel μ (foot z) (foot w) := by
  have h₁ : cyclic w.second z.second ≤ dist z w :=
    (cyclic_comm _ _).trans_le ((le_max_left ..).trans (le_max_right ..))
  have h₂ : cyclic w.third z.third ≤ dist z w :=
    (cyclic_comm _ _).trans_le ((le_max_right ..).trans (le_max_right ..))
  rw [kernel,← exp_add]
  apply exp_le_exp.mpr
  unfold foot
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left h₁ hμ,mul_le_mul_of_nonneg_left h₂ hμ]

structure Envelope (f : Vertex N → ℝ) (C : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  total : ∑ x, f x ≤ (N:ℝ)^2*C

def average (μ : ℝ) (f : Vertex N → ℝ) (x : Vertex N) :=
  ∑ y, kernel μ x y * f y

variable {f : Vertex N → ℝ}

theorem average_nonneg (h : Envelope f C) (μ : ℝ) (x : Vertex N) :
    0 ≤ average μ f x :=
  sum_nonneg fun y _ => mul_nonneg (kernel_nonneg ..) (h.nonneg y)

theorem Envelope.averaged (h : Envelope f C) (hμ : 0 < μ) :
    Envelope (average μ f) (kernelCost μ * C) := by
  refine ⟨average_nonneg h _,?_⟩
  unfold Spatial.average
  rw [sum_comm,mul_left_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.total (kernelCost_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (kernel_sum hμ y) (h.nonneg _)

omit [NeZero T] in
theorem Envelope.point (h : Envelope f C) (hμ : 0 ≤ μ) (z w : Center N T) :
    f (foot w) ≤ average μ f (foot z) * exp (μ * dist z w) := by
  have hs : kernel μ (foot z) (foot w) * f (foot w) ≤ average μ f (foot z) :=
    single_le_sum (f := fun y => kernel μ (foot z) y * f y)
      (fun _ _ => mul_nonneg (kernel_nonneg ..) (h.nonneg _)) (mem_univ _)
  rw [← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,mul_comm]
  exact (mul_le_mul_of_nonneg_right (kernel_dom hμ z w) (h.nonneg _)).trans hs

theorem Envelope.refine (h : Envelope f C) (hm : M = N*s) (hs : 0 < s) :
    Envelope (fun x : Vertex M => f (parent N s x)) C := by
  refine ⟨fun _ => h.nonneg _,(sum_parent hm hs h.nonneg).trans ?_⟩
  apply (mul_le_mul_of_nonneg_left h.total (sq_nonneg (s:ℝ))).trans_eq
  rw [hm,Nat.cast_mul]
  ring

end KS.Reconstruction.Spatial
