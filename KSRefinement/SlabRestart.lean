import KSRefinement.SlabJets

/-!
# Restarting the assigned evolution at an arbitrary common resolution

The scalar kernels, the quadratic array, and the diagonal maps depend only
on the ratio to the microscopic mesh. This also applies after restricting
the coarse input to the independent coordinates of its tree.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted Cover
variable {ι : Type} (G : Geometry ι)

namespace Geometry

def ratio (a : ι × Bool) (m : ℕ) := 2^G.d a * G.s^m

private theorem equal_coefficient (M N : ℕ) (hM : 0 < M) (hN : 0 < N) (h : M = N) :
    SlabTime.coefficient G.short hM G.positive G.decay =
    SlabTime.coefficient G.short hN G.positive G.decay := by
  subst N
  rfl

theorem equal_gaussian {a b : ι × Bool} {m n : ℕ} (h : G.ratio a m = G.ratio b n)
    (d : Degree 5) (hd : d.Gaussian) :
    G.gaussian d hd a m = G.gaussian d hd b n :=
  congrArg (changeDegree hd.2) (G.equal_coefficient _ _ _ _ h)

theorem equal_lift {a b : ι × Bool} {m n : ℕ} (h : G.ratio a m = G.ratio b n)
    (l : ℕ) (w : Fin (l+1) → Child G.s) :
    G.H.lift a m l w = G.H.lift b n l w := by
  change independent (color (rooted (move (box (l+1) w)
    (angles (G.ratio a m) (G.s^(l+1)) G.c)))) = independent (color (rooted
      (move (box (l+1) w) (angles (G.ratio b n) (G.s^(l+1)) G.c))))
  rw [h]

private theorem equal_op {P Q : Component → Component → ℝ} {μ s C : ℝ} {k : ℕ}
    (hp : LiftBound radius μ s C P) (hq : LiftBound radius μ s C Q)
    (hk : 0 < k) (h : P = Q) :
    (hp.rows hk).op = (hq.rows hk).op := by
  subst Q
  rfl

theorem equal_D {a b : ι × Bool} {m n : ℕ} (h : G.ratio a m = G.ratio b n)
    (d : Degree 5) (v : Space Component d) :
    G.H.D d a m v = G.H.D d b n v := by
  rw [Hierarchy.D_apply,Hierarchy.D_apply]
  apply congrArg (fun u : Coeff Component d.k => (G.s:ℝ)^((1:ℝ)-d.ell) • u)
  apply Finset.sum_congr rfl
  intro c _
  exact DFunLike.congr_fun (equal_op (G.H.estimate a m 0 (fun _ => c))
    (G.H.estimate b n 0 (fun _ => c)) (zero_lt_two.trans_le d.minDeg)
    (G.equal_lift h 0 (fun _ => c))) v

end Geometry

namespace Inputs
variable {G} (P Q : Inputs G)

/-- The starting jets need only agree outside the quadratic sector. -/
theorem restart (a b : ι × Bool) (l : ℕ)
    (h : G.ratio a 0 = G.ratio b l)
    (h₀ : ∀ d, ¬d.Gaussian → P.start d a = Q.x d b l)
    (hs : ∀ d, ¬d.Gaussian → ∀ m, P.source d a m = Q.source d b (l+m)) (m : ℕ) :
    ∀ d, P.x d a m = Q.x d b (l+m) := by
  have eq (n : ℕ) : G.ratio a n = G.ratio b (l+n) := by
    simp only [Geometry.ratio,pow_zero,mul_one] at h
    rw [Geometry.ratio,Geometry.ratio,pow_add,h,mul_assoc]
  induction m with
  | zero =>
    intro d
    by_cases hd : d.Gaussian
    · rw [P.gaussian d hd,Q.gaussian d hd]
      exact G.equal_gaussian (eq 0) d hd
    rw [P.start_eq d hd,h₀ d hd,Nat.add_zero]
  | succ m ih =>
    intro d
    by_cases hd : d.Gaussian
    · rw [P.gaussian d hd,Q.gaussian d hd]
      exact G.equal_gaussian (eq _) d hd
    rw [← Nat.add_assoc l m 1,P.step d hd,Q.step d hd,G.equal_D (eq m),ih,hs d hd]
    exact congrArg (_ + ·) (congrArg (Q.source d b (l+m)) (funext fun e => ih e.val))

end Inputs
end KS.Block
