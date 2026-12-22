import KSRefinement.GaussianHierarchy

/-!
# Building the two Taylor trajectories from the nonlinear initial data and sources

The initial array and source at the Gaussian degree are ignored. The
remaining degrees are propagated by the physical Gaussian hierarchy.
The definition proceeds in depth and uses strictly earlier inputs in
the nonlinear part of each step.
-/

noncomputable section
namespace KS.Block
open Iteration Rooted
open Cover (Component)
open scoped Classical

variable {ι : Type} {G : Geometry ι}

abbrev Jets := ∀ d : Degree 5, Space Component d
abbrev Earlier (d : Degree 5) := EarlierJet (Space Component) d

structure Inputs (G : Geometry ι) where
  start : ∀ d : Degree 5, ι × Bool → Space Component d
  source : ∀ d : Degree 5, ι × Bool → ℕ → Earlier d → Space Component d

namespace Inputs
variable (P : Inputs G)

def advance (a : ι × Bool) (m : ℕ) (X : Jets) : Jets := fun d =>
  if hd : d.Gaussian then G.gaussian d hd a (m+1)
  else G.H.D d a m (X d) + P.source d a m (fun e => X e.val)

def run (a : ι × Bool) : ℕ → Jets
  | 0 => fun d => if hd : d.Gaussian then G.gaussian d hd a 0 else P.start d a
  | m+1 => P.advance a m (run a m)

def x (d : Degree 5) (a : ι × Bool) (m : ℕ) := P.run a m d

theorem gaussian (d : Degree 5) (hd : d.Gaussian) : P.x d = G.gaussian d hd := by
  funext a m
  cases m <;> simp only [x,run,advance,dite_eq_left hd]

theorem start_eq (d : Degree 5) (hd : ¬ d.Gaussian) (a : ι × Bool) :
    P.x d a 0 = P.start d a := by simp only [x,run,dite_eq_right hd]

theorem step (d : Degree 5) (hd : ¬ d.Gaussian) (a : ι × Bool) (m : ℕ) :
    P.x d a (m+1) = G.H.D d a m (P.x d a m) +
      P.source d a m (fun e => P.x e.val a m) := by
  simp only [x,run,advance,dite_eq_right hd]

/-- An assigned expansion satisfying the rootwise variational tests
coincides with the recursively generated Taylor system. -/
theorem identifies {p : ℕ} (hp : 2 ≤ p)
    (X : ∀ d : Degree 5, ι × Bool → ℕ → Space Component d)
    (hg : ∀ d, ∀ hd : d.Gaussian, X d = G.gaussian d hd)
    (hi : ∀ d, ¬ d.Gaussian → ∀ a, X d a 0 = P.start d a)
    (ha : ∀ d, ¬ d.Gaussian → ∀ a m,
      G.H.Assignment d hp a m (X d a m) (X d a (m+1))
        (P.source d a m (fun e => X e.val a m))) : X = P.x := by
  have hh (a : ι × Bool) (m : ℕ) : ∀ d, X d a m = P.x d a m := by
    induction m with
    | zero =>
      intro d
      by_cases hd : d.Gaussian
      · rw [hg d hd,P.gaussian d hd]
      rw [hi d hd,P.start_eq d hd]
    | succ m ih =>
      intro d
      by_cases hd : d.Gaussian
      · rw [hg d hd,P.gaussian d hd]
      rw [Hierarchy.Assignment.step G.H d hp a m hd (ha d hd a m),P.step d hd,ih d]
      exact congrArg (G.H.D d a m (P.x d a m) + ·)
        (congrArg (P.source d a m) (funext fun e => ih e.val))
  exact funext fun d => funext fun a => funext fun m => hh a m d

/-- The remaining bounds on the interacting data before iteration. -/
structure Bounds : Prop where
  initial : ∀ d, ¬ d.Gaussian → ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ‖P.start d i‖ ≤ A
  envelope : ∀ d, ¬ d.Gaussian → ∃ (A : ℝ) (k : ℕ), 0 ≤ A ∧
    ∀ i n (z : Earlier d) (R : ℝ), 0 ≤ R → (∀ e, ‖z e‖ ≤ R) →
      ‖P.source d i n z‖ ≤ A * (1+R)^k
  lipschitz : ∀ d, ¬ d.Gaussian → ∀ R : ℝ, 0 < R →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i n (z w : Earlier d) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖z e‖ ≤ R) → (∀ e, ‖w e‖ ≤ R) → (∀ e, ‖z e - w e‖ ≤ δ) →
      ‖P.source d (i,false) n z - P.source d (i,true) n w‖ ≤ K * (δ + (rate G.s)^n)

def recursion (h : P.Bounds) : Recursion G.H where
  x := P.x
  source := P.source
  gaussian d hd := by rw [P.gaussian d hd]; exact G.gaussian_bound d hd
  initial d hd := by
    obtain ⟨A,ha,hh⟩ := h.initial d hd
    exact ⟨A,ha,fun a => (congrArg norm (P.start_eq d hd a)).trans_le (hh a)⟩
  step := P.step
  envelope := h.envelope
  gauss d hd := by rw [P.gaussian d hd]; exact G.gaussian_change d hd
  lipschitz := h.lipschitz

def jets (h : P.Bounds) : JetData (ι × Bool) := (P.recursion h).jets

theorem pair (h : P.Bounds) : JetPair (P.jets h) := (P.recursion h).pair G.compared

theorem uniform (h : P.Bounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ d a m, ‖P.x d a m‖ ≤ C :=
  (P.jets h).uniform

theorem difference (h : P.Bounds) :
    ∃ C : ℝ, 0 < C ∧ ∀ d i m,
      ‖P.x d (i,false) m - P.x d (i,true) m‖ ≤ C * (rate G.s)^m :=
  (P.pair h).uniform

end Inputs
end KS.Block
