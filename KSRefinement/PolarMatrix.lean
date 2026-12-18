import KSRefinement.ColorMatrix

/-!
# A matrix for a pointwise convergent sum of quadratic forms

Polarization is performed on pairs of basis vectors. Only finitely
many scalar sums are needed to identify the matrix. No differentiation
through a series is used.
-/
noncomputable section
namespace KS.Flat
open Stencil Finset
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] {f g F : (I → ℝ) → ℝ}

def unit (i : I) : I → ℝ := Pi.single i 1

def polar (F : (I → ℝ) → ℝ) : Matrix I I ℝ :=
  fun i j => F (unit i + unit j) - F (unit i) - F (unit j)

def Quadratic (F : (I → ℝ) → ℝ) := ∀ v, Decay.quad (polar F) v = 2 * F v

omit [Fintype I] in
theorem polar_symm (F : (I → ℝ) → ℝ) : (polar F)ᵀ = polar F := by
  ext i j
  rw [Matrix.transpose_apply,polar,add_comm (unit j),sub_right_comm]
  rfl

theorem expansion (h : Form I f) (x : I → ℝ) : ∑ i, x i * f (unit i) = f x := by
  induction h with
  | zero => simp
  | read i => simp [unit,Pi.single_apply]
  | add _ _ a b => simp only [mul_add,sum_add_distrib,a,b]
  | mul c _ a => simpa only [mul_sum,mul_left_comm c] using congrArg (c * ·) a

theorem quad_tensor (h : Form I f) (k : Form I g) (x : I → ℝ) :
    Decay.quad (fun i j => f (unit i) * g (unit j)) x = f x * g x := by
  rw [← expansion h x,← expansion k x,sum_mul_sum]
  unfold Decay.quad
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Quadratic.product (h : Form I f) (k : Form I g) :
    Quadratic (fun x => f x * g x) := by
  intro x
  have he : polar (fun x => f x * g x) =
      (fun i j => f (unit i) * g (unit j)) + (fun i j => g (unit i) * f (unit j)) := by
    ext i j
    simp only [polar,h.plus,k.plus,Pi.add_apply]
    ring
  rw [he]
  simp only [Decay.quad,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  refine (congrArg₂ (· + ·) (quad_tensor h k x) (quad_tensor k h x)).trans ?_
  ring

theorem Quadratic.const_mul (h : Quadratic f) (c : ℝ) : Quadratic (fun x => c * f x) := by
  intro x
  rw [mul_left_comm,← h]
  simp only [Decay.quad,polar,← mul_sub,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem Quadratic.sum {J : Type} {P : J → (I → ℝ) → ℝ}
    (s : Finset J) (h : ∀ j, Quadratic (P j)) :
    Quadratic (fun x => ∑ j ∈ s, P j x) := by
  intro x
  rw [mul_sum]
  simp only [← fun j => h j x,Decay.quad,polar,← sum_sub_distrib,mul_sum,sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Quadratic.series {J : Type} {P : J → (I → ℝ) → ℝ} (h : ∀ j, Quadratic (P j))
    (hs : ∀ x, HasSum (fun j => P j x) (F x)) : Quadratic F := by
  intro x
  have he (i j : I) : HasSum (fun a => x i * polar (P a) i j * x j)
      (x i * polar F i j * x j) :=
    ((((hs (unit i + unit j)).sub (hs (unit i))).sub (hs (unit j))).mul_left _).mul_right _
  have hp : HasSum (fun a => Decay.quad (polar (P a)) x) (Decay.quad (polar F) x) :=
    hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ => he i j
  exact hp.unique (((hs x).mul_left 2).congr_fun fun a => h a x)

end KS.Flat
