import KSRefinement.RatioTransport

/-!
# Solving one linear degree at every ratio

There is a unique family with the prescribed finite set of initial
values and source. Non-Gaussian product decay bounds it uniformly and
preserves the comparison exponent of the source at arbitrary depth.
-/
noncomputable section
namespace KS.Block
open Iteration Rooted Real Finset Axial
open Cover (Component)
open scoped Classical
variable {S : Schedule} {p q ν : ℝ} {d : Degree 5} {E : Type} [NormedAddCommGroup E]
  {f g : ℕ → E} {X : ℕ → Jets}

variable {x F : ℕ → Space Component d} {b : Fin S.k → Space Component d}

def Schedule.solve (S : Schedule) (b : Fin S.k → Space Component d)
    (F : ℕ → Space Component d) (r : ℕ) : Space Component d :=
  if h : r < S.k then b ⟨r,h⟩
  else S.transport d (r-S.k) (S.solve b F (r-S.k)) + F (r-S.k)
termination_by r
decreasing_by have := S.steps; omega

theorem Schedule.solve_start (b : Fin S.k → Space Component d) (F : ℕ → Space Component d)
    (i : Fin S.k) : S.solve b F i = b i := by
  rw [solve,dite_eq_left i.isLt]

theorem Schedule.solve_step (b : Fin S.k → Space Component d) (F : ℕ → Space Component d)
    (r : ℕ) : S.solve b F (r+S.k) = S.transport d r (S.solve b F r) + F r := by
  rw [solve,dite_eq_right (by omega),Nat.add_sub_cancel]

theorem Schedule.solve_unique (hi : ∀ i : Fin S.k, x i = b i)
    (hs : ∀ r, x (r+S.k) = S.transport d r (x r) + F r) : x = S.solve b F := by
  funext r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hr : r < S.k
    · exact (hi ⟨r,hr⟩).trans (solve_start b F ⟨r,hr⟩).symm
    let j := r - S.k
    have he : j+S.k = r := Nat.sub_add_cancel (not_lt.mp hr)
    have hj : j < r := by have := S.steps; omega
    rw [← he,hs,solve_step,ih j hj]

theorem MeshRate.solution_bound (h : MeshRate S p F) (hd : ¬d.Gaussian)
    (b : Fin S.k → Space Component d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖S.solve b F i‖ ≤ B := by
  obtain ⟨A,ha,hA⟩ := h.bounded
  let D (i : Fin S.k) := S.G.H.D d (finer i)
  let X (i : Fin S.k) (n : ℕ) := S.solve b F (i+S.k*n)
  let V (i : Fin S.k) (n : ℕ) := F (i+S.k*n)
  have he : ProductEstimate S.s d D := by
    obtain ⟨C,hc,hC⟩ := S.G.diagonal_products d
    exact ⟨C,hc,fun i => hC (finer i)⟩
  have hi : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖X i 0‖ ≤ C :=
    ⟨∑ i, ‖X i 0‖,sum_nonneg (fun _ _ => norm_nonneg _),fun i =>
      single_le_sum (f := fun j => ‖X j 0‖) (fun _ _ => norm_nonneg _) (mem_univ i)⟩
  have hx : ∀ i n, X i (n+1) = D i n (X i n) + V i n := by
    intro i n
    simp only [X,D,V,Nat.mul_succ,← add_assoc,Schedule.solve_step,S.path_transport]
  have hv : UniformRate ((S.s:ℝ)^(-(0:ℝ))) V := by
    refine ⟨A,ha,fun i n => ?_⟩
    rw [neg_zero,rpow_zero,one_pow,mul_one]
    exact hA _
  obtain ⟨B,hb,hB⟩ := uniform_step S.large zero_lt_one hd he hi hx hv
  refine ⟨B,hb,fun r => ?_⟩
  have hh := hB (S.remainder r) (S.depth r)
  simpa only [X,Schedule.remainder,Schedule.depth,Nat.mod_add_div,neg_zero,rpow_zero,
    one_pow,mul_one] using hh

theorem MeshRate.solution (h : MeshRate S p F) (ha : S.Allows p) (hd : ¬d.Gaussian)
    (b : Fin S.k → Space Component d) : MeshRate S p (S.solve b F) :=
  h.propagate ha hd (h.solution_bound hd b) (Schedule.solve_step b F)

theorem Schedule.solve_canonical (hb : ∀ i, Canonical (b i))
    (hf : ∀ m, Canonical (F m)) (r : ℕ) : Canonical (S.solve b F r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rw [solve]
    split
    · exact hb _
    have hj : r - S.k < r := by have := S.steps; omega
    exact (S.canonical_diagonal d (finer _) 0 (ih _ hj).1).add (hf _)

theorem Schedule.solve_change (hp : 0 < ν) (hl : ν ≤ S.μ)
    (b : Fin S.k → Space Component d) (F : ℕ → Space Component d) :
    (fun i => reweight Cover.radius hl d.k (S.solve b F i)) =
      (S.withWeight hp hl).solve (d := d)
        (fun i => reweight Cover.radius hl d.k (b i))
        (fun i => reweight Cover.radius hl d.k (F i)) := by
  apply solve_unique
  · exact fun i => congrArg _ (solve_start b F i)
  intro i
  change reweight Cover.radius hl d.k (S.solve b F (i+S.k)) = _
  rw [solve_step,map_add]
  exact congrArg (· + reweight Cover.radius hl d.k (F i))
    (S.reweight_diagonal hp hl d (finer i) 0 _)

end KS.Block
