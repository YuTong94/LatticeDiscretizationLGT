import KSRefinement.HeatPointwise
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Differentiating the heat kernel in physical time

The time derivatives are ordinary derivatives on the entire real line.
The bounds will be used only from zero to one.
-/
noncomputable section
namespace KS.SpatialHeat
open Wilson Decay Real Finset Reconstruction.Walk
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N] {x y : Vertex N} {u t r p U V C D : ℝ}
  {F G : Op N}

def timeWord (k : ℕ) (l : List (Vertex N)) (u : ℝ) :=
  laplace N ^ k * evolve l u

theorem timeWord_zero (l : List (Vertex N)) (u : ℝ) :
    timeWord 0 l u = evolve l u := by rw [timeWord,pow_zero,one_mul]

theorem timeWord_succ (k : ℕ) (l : List (Vertex N)) (u : ℝ) :
    timeWord (k+1) l u = -(timeWord k (second 0 l) u + timeWord k (second 1 l) u) := by
  unfold timeWord
  have h (A B : Op N) : A * -B = -(A*B) := mul_neg A B
  rw [pow_succ,mul_assoc,← rate,rate_eq,h,mul_add]

theorem timeWord_deriv (k : ℕ) (l : List (Vertex N)) (u : ℝ) :
    HasDerivAt (timeWord k l) (timeWord (k+1) l u) u := by
  have h := (evolve_deriv l u).const_mul (laplace N ^ k)
  rw [rate,← mul_assoc,← pow_succ] at h
  exact h

theorem iterated_timeWord (k : ℕ) (l : List (Vertex N)) :
    iteratedDeriv k (evolve l) = timeWord k l := by
  induction k with
  | zero =>
    rw [iteratedDeriv_zero]
    exact funext fun u => (timeWord_zero l u).symm
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun u => (timeWord_deriv k l u).deriv

theorem iterated_evolve_apply (k : ℕ) (l : List (Vertex N)) (f : Field N) (x : Vertex N) :
    iteratedDeriv k (fun v => evolve l v f x) = fun v => iteratedDeriv k (evolve l) v f x := by
  rw [iterated_timeWord]
  induction k with
  | zero => simp only [iteratedDeriv_zero,timeWord_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext v
    have h : HasDerivAt (fun t => timeWord k l t f) (timeWord (k+1) l v f) v := by
      simpa only [map_zero,add_zero] using (timeWord_deriv k l v).clm_apply (hasDerivAt_const v f)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Vertex N => ℝ) x).hasFDerivAt.comp_hasDerivAt v h).deriv

theorem iterated_entry (k : ℕ) (l : List (Vertex N)) (x y : Vertex N) :
    iteratedDeriv k (fun t => matrix (evolve l t) x y) = fun t => matrix (timeWord k l t) x y := by
  rw [← iterated_timeWord]
  exact iterated_evolve_apply k l (Pi.single y 1) x

theorem matrix_timeWord_succ (k : ℕ) (l : List (Vertex N)) (u : ℝ) (x y : Vertex N) :
    matrix (timeWord (k+1) l u) x y = -(matrix (timeWord k (second 0 l) u) x y +
      matrix (timeWord k (second 1 l) u) x y) := by
  rw [timeWord_succ]
  rfl

end KS.SpatialHeat
