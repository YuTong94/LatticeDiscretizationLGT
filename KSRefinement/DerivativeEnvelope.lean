import KSRefinement.SmoothWords
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Volume-independent derivative bounds for parameterized words

The domain has an arbitrary real norm. The zeroth order and the rate of
growth in derivative order are kept separate, so multiplication of
unit-norm words adds their rates.
-/
noncomputable section
namespace KS.Smooth
open Finset

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Bound (n : ℕ) (f : E → F) (A a : ℝ) : Prop where
  amplitude : 0 ≤ A
  rate : 0 ≤ a
  smooth : ContDiff ℝ n f
  estimate : ∀ i : ℕ, i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ A * a^i

variable {n : ℕ} {A B a b : ℝ} {f : E → F}

theorem Bound.mono (h : Bound n f A a) (hA : A ≤ B) (ha : a ≤ b) : Bound n f B b :=
  ⟨h.amplitude.trans hA,h.rate.trans ha,h.smooth,fun i hi x =>
    (h.estimate i hi x).trans (mul_le_mul hA (pow_le_pow_left₀ h.rate ha _)
      (pow_nonneg h.rate i) (h.amplitude.trans hA))⟩

theorem Bound.const (n : ℕ) (c : F) : Bound n (fun _ : E => c) ‖c‖ 0 := by
  refine ⟨norm_nonneg _,le_rfl,contDiff_const,?_⟩
  intro i _ x
  rcases i with _|i
  · simp
  simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]

theorem Bound.mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {u v : E → R}
    (hu : Bound n u A a) (hv : Bound n v B b) : Bound n (fun x => u x * v x) (A*B) (a+b) := by
  refine ⟨mul_nonneg hu.amplitude hv.amplitude,add_nonneg hu.rate hv.rate,hu.smooth.mul hv.smooth,?_⟩
  intro i hi x
  refine (norm_iteratedFDeriv_mul_le hu.smooth hv.smooth x (n := i) (by exact_mod_cast hi)).trans ?_
  rw [add_pow,mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hj' : j ≤ i := Nat.le_of_lt_succ (mem_range.mp hj)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hu.estimate j (hj'.trans hi) x)
    (Nat.cast_nonneg _)) (hv.estimate _ (by omega) x) (norm_nonneg _) ?_).trans_eq ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hu.amplitude (pow_nonneg hu.rate _))
  ring

theorem Bound.comp {g : F → G} (hf : Bound n f 1 a) (hg : ContDiff ℝ n g) (hB : 0 ≤ B)
    (h : ∀ i : ℕ, i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ B) :
    Bound n (g ∘ f) (n.factorial * B) a := by
  refine ⟨by positivity,hf.rate,hg.comp hf.smooth,?_⟩
  intro i hi x
  have he (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ i) : ‖iteratedFDeriv ℝ j f x‖ ≤ a^j := by
    simpa only [one_mul] using hf.estimate j (hj.trans hi) x
  refine (norm_iteratedFDeriv_comp_le hg hf.smooth (by exact_mod_cast hi) x
    (fun j hj => h j (hj.trans hi) x) he).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.factorial_le hi)) hB) (pow_nonneg hf.rate _)

theorem compact_bounds {K : Set E} (hK : IsCompact K) (h : ContDiff ℝ n f) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ j : ℕ, j ≤ n → ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ C := by
  choose M hM using fun i : Fin (n+1) =>
    hK.exists_bound_of_continuousOn (h.continuous_iteratedFDeriv (m := i.val)
      (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).continuousOn
  have hp (i : Fin (n+1)) := abs_nonneg (M i)
  refine ⟨1 + ∑ i, |M i|,le_add_of_nonneg_right (sum_nonneg fun i _ => hp i),?_⟩
  intro j hj x hx
  let i : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact (hM i x hx).trans ((le_abs_self _).trans
    ((single_le_sum (fun i _ => hp i) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)))

end KS.Smooth
