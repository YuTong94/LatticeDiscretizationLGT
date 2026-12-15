import KSRefinement.LoopRoots
import KSRefinement.ShellRows

/-!
# Centered coordinate estimates at the shell origin

Each differentiated coordinate has its own exponential weight. Only the
values of the derivatives at zero enter the estimate. Finite bounds away
from the origin justify the radial differentiation identities.
-/
noncomputable section
namespace KS.Shell
open Real Finset RegularTest

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {z y : Z} {θ η C D : ℝ} {n k : ℕ} {F G : Row I → ℝ}

def SpatialJet (p : I → Z) (z : Z) (η : ℝ) : ℕ → (Row I → ℝ) → ℝ → Prop
  | 0,F,C => RegularTest 0 F ∧ |F 0| ≤ C
  | k+1,F,C => RegularTest (k+1) F ∧ |F 0| ≤ C ∧
      ∀ i, SpatialJet p z η k (partialD i F) (C * exp (-η * dist z (p i)))

namespace SpatialJet

theorem test (h : SpatialJet p z η k F C) : RegularTest k F := by
  cases k <;> exact h.1

theorem bound (h : SpatialJet p z η k F C) : |F 0| ≤ C := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.2.1

theorem nonneg (h : SpatialJet p z η k F C) : 0 ≤ C :=
  (abs_nonneg _).trans h.bound

theorem part (h : SpatialJet p z η (k+1) F C) (i : I) :
    SpatialJet p z η k (partialD i F) (C * exp (-η * dist z (p i))) :=
  h.2.2 i

theorem lower (h : SpatialJet p z η k F C) (hn : n ≤ k) :
    SpatialJet p z η n F C := by
  induction n generalizing k F C with
  | zero => exact ⟨h.test.lower hn,h.bound⟩
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact ⟨h.test.lower hn,h.bound,fun i => ih (h.part i) (by omega)⟩

theorem weaken (h : SpatialJet p z η k F C) (hc : C ≤ D) (hθ : θ ≤ η) :
    SpatialJet p z θ k F D := by
  induction k generalizing F C D with
  | zero => exact ⟨h.test,h.bound.trans hc⟩
  | succ k ih =>
    refine ⟨h.test,h.bound.trans hc,fun i => ih (h.part i) ?_⟩
    exact mul_le_mul hc (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hθ) dist_nonneg))
      (exp_pos _).le (h.nonneg.trans hc)

theorem shift (h : SpatialJet p z η k F C) (hη : 0 ≤ η) (y : Z) :
    SpatialJet p y η k F (C * exp (k * η * dist z y)) := by
  induction k generalizing F C with
  | zero => exact ⟨h.test,by simpa using h.bound⟩
  | succ k ih =>
    refine ⟨h.test,h.bound.trans (le_mul_of_one_le_right h.nonneg (one_le_exp (by positivity))),
      fun i => (ih (h.part i)).weaken ?_ le_rfl⟩
    rw [mul_assoc,mul_assoc C,← exp_add,← exp_add]
    apply mul_le_mul_of_nonneg_left _ h.nonneg
    rw [exp_le_exp,Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_left (dist_triangle y z (p i)) hη
    rw [dist_comm y z] at ht
    linarith

theorem add (h : SpatialJet p z η k F C) (g : SpatialJet p z η k G D) :
    SpatialJet p z η k (fun x => F x + G x) (C+D) := by
  induction k generalizing F G C D with
  | zero => exact ⟨h.test.add g.test,(abs_add_le _ _).trans (add_le_add h.bound g.bound)⟩
  | succ k ih =>
    refine ⟨h.test.add g.test,(abs_add_le _ _).trans (add_le_add h.bound g.bound),fun i => ?_⟩
    have he : partialD i (fun x => F x + G x) = fun x => partialD i F x + partialD i G x := by
      funext x
      rw [partialD,((h.test.diff x).hasFDerivAt.add (g.test.diff x).hasFDerivAt).fderiv]
      rfl
    rw [he,add_mul]
    exact ih (h.part i) (g.part i)

theorem mul (h : SpatialJet p z η k F C) (g : SpatialJet p z η k G D) :
    SpatialJet p z η k (fun x => F x * G x) (2^k * C * D) := by
  induction k generalizing F G C D with
  | zero =>
    have ht := h.test.mul g.test
    refine ⟨ht,?_⟩
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul h.bound g.bound (abs_nonneg _) h.nonneg
  | succ k ih =>
    have ht := h.test.mul g.test
    refine ⟨ht,?_,fun i => ?_⟩
    · rw [abs_mul]
      exact mul_le_mul (h.bound.trans (le_mul_of_one_le_left h.nonneg
        (one_le_pow₀ (by norm_num)))) g.bound (abs_nonneg _) (by have := h.nonneg; positivity)
    have he : partialD i (fun x => F x * G x) =
        fun x => F x * partialD i G x + G x * partialD i F x := by
      funext x
      rw [partialD,((h.test.diff x).hasFDerivAt.mul (g.test.diff x).hasFDerivAt).fderiv]
      simp only [partialD,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [he]
    exact ((ih (h.lower (Nat.le_succ _)) (g.part i)).add
      (ih (g.lower (Nat.le_succ _)) (h.part i))).weaken (by rw [pow_succ]; exact le_of_eq (by ring))
        le_rfl

theorem average (h : SpatialJet p z η k F C) (m : ℕ) :
    SpatialJet p z η k (ray m F) C := by
  induction k generalizing F m C with
  | zero =>
    have ht := h.test.average m
    refine ⟨ht,?_⟩
    rw [ray_zero,abs_mul,abs_inv,abs_of_pos (by positivity : 0 < (m:ℝ)+1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans h.bound
  | succ k ih =>
    have ht := h.test.average m
    refine ⟨ht,?_,fun i => ?_⟩
    · rw [ray_zero,abs_mul,abs_inv,abs_of_pos (by positivity : 0 < (m:ℝ)+1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by simp))).trans h.bound
    rw [h.test.ray_part]
    exact ih (h.part i) _


open Flat

theorem coordinate (h : CoordinateBound p η C k F) (hf : ContDiff ℝ k F)
    {r : ℕ} (w : Fin n → I) (a : Fin n) (hr : n+r ≤ k)
    (ht : RegularTest r (coordinateValue F w)) :
    SpatialJet p (p (w a)) η r (coordinateValue F w) (C * wordWeight p η (w a) w) := by
  induction r generalizing n with
  | zero => exact ⟨ht,h n (by omega) w a 0⟩
  | succ r ih =>
    have he := (coordinate_diff (hf.of_le (by exact_mod_cast (by omega : n+1 ≤ k))) w).2
    refine ⟨ht,h n (by omega) w a 0,fun i => ?_⟩
    have ht' := ht.part i
    rw [he] at ht' ⊢
    simpa only [Fin.cons_succ,wordWeight_cons,mul_right_comm C (wordWeight p η (w a) w),
      mul_assoc] using ih (Fin.cons i w) a.succ (by omega) ht'

theorem first (h : CoordinateBound p η C (k+1) F) (hf : ContDiff ℝ (↑(k+1:ℕ)) F)
    (i : I) (ht : RegularTest k (partialD i F)) :
    SpatialJet p (p i) η k (partialD i F) C := by
  have he := coordinate h hf (fun _ : Fin 1 => i) 0 (r := k) (by omega) (by rwa [coordinate_one])
  simpa only [coordinate_one,wordWeight,dist_self,mul_zero,exp_zero,prod_const_one,mul_one] using he

end SpatialJet
end KS.Shell
