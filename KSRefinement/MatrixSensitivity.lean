import KSRefinement.LogJet
import KSRefinement.HessianJet

/-!
# Decay from a differentiated input to a matrix row

The estimate may be independent of the column label. Multiplication
on the left uses a weighted row bound. Multiplication on the right
only needs the unweighted column bound.
-/
noncomputable section
namespace KS.Decay
open Flat Smooth Finset Real Filter Topology
open scoped Matrix

variable {I : Type} [PseudoMetricSpace I] {a b : KernelCost} {k : I}
  {A B : Matrix I I ℝ}

def Marked (a : KernelCost) (k : I) (A : Matrix I I ℝ) :=
  ∀ i j, |A i j| ≤ a.weight i k

def KernelCost.chain (a b : KernelCost) : KernelCost :=
  ⟨min a.rate b.rate,a.size*b.size,lt_min a.pos b.pos,mul_nonneg a.nonneg b.nonneg⟩

namespace Marked

theorem neg (h : Marked a k A) : Marked a k (-A) := by
  intro i j
  rw [Matrix.neg_apply,abs_neg]
  exact h i j

theorem add (h : Marked a k A) (g : Marked b k B) : Marked (a.add b) k (A+B) := by
  intro i j
  rw [Matrix.add_apply]
  exact (abs_add_le _ _).trans ((add_le_add (h i j) (g i j)).trans (a.weight_add b _ _))

theorem sub (h : Marked a k A) (g : Marked b k B) : Marked (a.add b) k (A-B) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem scale (h : Marked a k A) {t : ℝ} (ht : |t| ≤ 1) : Marked a k (t • A) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h i j)

variable [Fintype I]

theorem left (h : Marked a k A) (hb : Rows b.rate b.size B) : Marked (a.chain b) k (B*A) := by
  let θ := min a.rate b.rate
  have ht : 0 ≤ θ := le_min a.pos.le b.pos.le
  have ha := a.nonneg
  intro i j
  have hr := hb.restrict (show θ ≤ b.rate from min_le_right ..) i
  change |(B*A) i j| ≤ a.size*b.size*exp (-θ*dist i k)
  rw [Matrix.mul_apply,mul_right_comm a.size]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hr (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [abs_mul,mul_comm,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((h l j).trans ?_) (abs_nonneg _)
  rw [KernelCost.weight,mul_assoc,← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) ha
  have hθ : θ ≤ a.rate := min_le_left ..
  linarith [mul_le_mul_of_nonneg_left (dist_triangle i l k) ht,
    mul_le_mul_of_nonneg_right hθ (dist_nonneg (x := l) (y := k))]

theorem right (h : Marked a k A) (hb : Rows b.rate b.size Bᵀ) : Marked (a.chain b) k (A*B) := by
  intro i j
  have hr := ExpRows.plain (p := id) (q := id) hb b.pos.le j
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (le_trans (mul_le_mul_of_nonneg_left hr (a.weight_nonneg i k)) ?_))
  · rw [mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [abs_mul,Matrix.transpose_apply]
    exact mul_le_mul_of_nonneg_right (h i l) (abs_nonneg _)
  · simp only [KernelCost.weight,KernelCost.chain]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) dist_nonneg))
      (mul_nonneg a.nonneg b.nonneg)

end Marked

variable [Fintype I] [DecidableEq I] {x : I → ℝ} {M : (I → ℝ) → Matrix I I ℝ}

def RowResponse (a : KernelCost) (M : (I → ℝ) → Matrix I I ℝ) (x : I → ℝ) :=
  ∀ k, Marked a k (matDir M (unit k) x)

theorem RowResponse.jacobian {g : (I → ℝ) → I → ℝ}
    (hg : ContDiffAt ℝ 2 g x) (h : MatrixJet 1 id id a (Flat.jacobian g) x) :
    RowResponse a (Flat.jacobian g) x := by
  intro k i j
  change |fixedDir (fun y => Flat.jacobian g y i j) (unit k) x| ≤ _
  rw [← d2_entry hg, hg.isSymmSndFDerivAt (by norm_num) (unit k) (unit j),
    d2_entry hg,← Real.norm_eq_abs]
  exact ((h i k).fixedDir_le (unit_norm j).le).value

theorem RowResponse.congr {N : (I → ℝ) → Matrix I I ℝ} (h : RowResponse a M x)
    (he : N =ᶠ[𝓝 x] M) : RowResponse a N x := by
  intro k
  rw [matDir_congr he]
  exact h k

theorem RowResponse.velocity (h : DifferentiableAt ℝ (entries ∘ M) x)
    (he : ∀ i j k, exp (a.rate/2*dist i j + a.rate*dist i k) *
      |matrixVelocity M x (unit k) i j| ≤ a.size) : RowResponse a M x := by
  intro k i j
  have hd := hasFDerivAt_pi'.mp h.hasFDerivAt (i,j)
  have hu : matDir M (unit k) x i j = matrixVelocity M x (unit k) i j :=
    DFunLike.congr_fun hd.fderiv (unit k)
  rw [hu,KernelCost.weight,neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (le_add_of_nonneg_left
    (mul_nonneg (half_pos a.pos).le dist_nonneg))) (abs_nonneg _)).trans (he i j k)

end KS.Decay
