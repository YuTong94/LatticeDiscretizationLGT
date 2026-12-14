import KSRefinement.TreePolynomial

/-!
# All rooted derivative tensors of the tree monomials

Each kernel has one assigned root and one slot per ordered link
derivative. Root direction and color are dummy finite labels. The cost
is uniform over the full link field, even far from a regular field.
-/

noncomputable section
namespace KS.Axial
open Cover Cluster Rooted

variable {k n : ℕ}

def rootOf (y : Slots n → Component) := (y none).1.1
def orderOf (y : Slots n → Component) := List.ofFn fun i => y (some i)

def terms (n : ℕ) (U : Links) (x : Tuple k) : Cluster.Array Component (Slots n) :=
  fun y => iter (orderOf y) (monomial (rootOf y) x) U

theorem terms_bound (n k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U (x : Tuple k) y,
      |terms n U x y| ≤ B * (1+(rangeOf x:ℝ))^n := by
  obtain ⟨C,hc,h⟩ := monomial_uniform n k
  have hp : 0 ≤ factor n k := by unfold factor; positivity
  refine ⟨C * (factor n k)^n,by positivity,fun U x y => ?_⟩
  have hh := (h (rootOf y) x).estimate (orderOf y)
    (by rw [orderOf,List.length_ofFn]) U
  rwa [terms,← Real.norm_eq_abs,show C * (factor n k)^n * (1+(rangeOf x:ℝ))^n =
    C * (factor n k * (1+(rangeOf x:ℝ)))^(orderOf y).length by
      rw [orderOf,List.length_ofFn,mul_pow,mul_assoc]]

theorem terms_reach (U : Links) (x : Tuple k) (y : Slots n → Component)
    (h : terms n U x y ≠ 0) : cover.diam y ≤ 2*rangeOf x + 2 := by
  have hh (i : Slots n) : cover.d (y i) (y none) ≤ rangeOf x+1 := by
    cases i with
    | none => rw [cover.self]; exact Nat.zero_le _
    | some j =>
      exact (monomial_reach (rootOf y) x).support (orderOf y) h (y (some j))
        (List.mem_ofFn.mpr ⟨j,rfl⟩)
  apply cover.diam_le
  intro i j
  refine (cover.triangle _ (y none) _).trans ?_
  rw [cover.symm (y none)]
  exact (Nat.add_le_add (hh i) (hh j)).trans (by omega)

def pathTerms (k n : ℕ) (U : Links) : PathTerms (Slots n) (rangeOf (k := k)) where
  term := terms n U
  power := n
  cost := (terms_bound n k).choose
  margin := 2
  nonneg := (terms_bound n k).choose_spec.1
  entry := (terms_bound n k).choose_spec.2 U
  reach := terms_reach U

variable {s : ℕ} {μ : ℝ}

def differentiate (hm : 0 < μ) (hs : 4 < (s:ℝ)) (k n : ℕ) (U : Links) :
    Coeff Component k →L[ℝ] Kernel (blocks s) (2*μ) (Slots n) :=
  ((pathTerms k n U).compress (Nat.cast_pos.mp (by linarith : (0:ℝ)<s))).apply hm hs

theorem derivative_cost (hm : 0 < μ) (hs : 4 < (s:ℝ)) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U, ‖differentiate hm hs k n U‖ ≤ C := by
  let F := ((pathTerms k n 1).compress
    (Nat.cast_pos.mp (by linarith : (0:ℝ)<s))).series hm hs
  exact ⟨F.cost,F.nonneg,fun U => (((pathTerms k n U).compress
    (Nat.cast_pos.mp (by linarith : (0:ℝ)<s))).series hm hs).norm_le⟩

theorem derivative_sum (hm : 0 < μ) (hs : 4 < (s:ℝ)) (U : Links)
    (v : Coeff Component k) (y : Slots n → Component) :
    HasSum (fun x => v x * (weight μ rangeOf x)⁻¹ * terms n U x y)
      ((differentiate hm hs k n U v).val y) :=
  ((pathTerms k n U).compress
    (Nat.cast_pos.mp (by linarith : (0:ℝ)<s))).expanded hm hs v y

end KS.Axial
