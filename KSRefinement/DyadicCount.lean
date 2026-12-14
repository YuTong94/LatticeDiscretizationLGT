import KSRefinement.DyadicEstimate

/-!
# Counting low aliases and interpolating the error

In dimension three the ball of radius √N has O(N^(3/2)) aliases.
Use the first order norm on these aliases and the half-derivative
moment on the complement.
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real

variable {N : ℕ} {θ : Momentum}

def lowSet (N : ℕ) (θ : Momentum) (R : ℝ) :=
  univ.filter (fun m : Alias N => bump θ m ≤ R)

theorem low_count (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) {R : ℝ} (hR : 1 ≤ R) :
    ((lowSet N θ R).card:ℝ) ≤ (4*R)^3 := by
  let S := lowSet N θ R
  have hside (m : S) (i : Dir) : side (m.val i) < ⌊R⌋₊ + 1 := by
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    have hh : bump θ m.val ≤ R := (mem_filter.mp m.property).2
    have ht : 2 * (side (m.val i):ℝ) ≤ ‖q θ m.val i‖ := chord_side hN (hθ i) _
    exact (by linarith only [ht,Nat.cast_nonneg (α := ℝ) (side (m.val i))] :
      (side (m.val i):ℝ) ≤ ‖q θ m.val i‖).trans ((q_le θ _ i).trans hh)
  let f : S → (Dir → Bool × Fin (⌊R⌋₊ + 1)) := fun m i =>
    (decide ((m.val i).val ≤ N - (m.val i).val), ⟨side (m.val i),hside m i⟩)
  have hi : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hb := congrArg Prod.fst (congrFun h i)
    have hs := congrArg (fun a => a.2.val) (congrFun h i)
    simp only [f,side] at hb hs
    by_cases hx : (x.val i).val ≤ N - (x.val i).val
    · have hy : (y.val i).val ≤ N - (y.val i).val :=
        of_decide_eq_true (hb.symm.trans (decide_eq_true hx))
      omega
    · have hy : ¬ (y.val i).val ≤ N - (y.val i).val := fun hy =>
        hx (of_decide_eq_true (hb.trans (decide_eq_true hy)))
      omega
  have hh := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_coe,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,
    Fintype.card_fin,Dir] at hh
  refine (Nat.cast_le (α := ℝ) |>.mpr hh).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Nat.floor_le (zero_le_one.trans hR),hR]) _

def quarter (N : ℕ) := √(√(N:ℝ))

theorem quarter_sq (N : ℕ) : quarter N ^ 2 = √(N:ℝ) :=
  sq_sqrt (sqrt_nonneg _)

theorem quarter_pos (hN : 0 < N) : 0 < quarter N := by
  unfold quarter
  positivity

theorem quarter_one (hN : 0 < N) : 1 ≤ quarter N :=
  Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr (by exact_mod_cast hN))

theorem quarter_four (N : ℕ) : quarter N ^ 4 = N := by
  rw [show 4 = 2 * 2 by decide,pow_mul,quarter_sq,sq_sqrt (Nat.cast_nonneg N)]

def mass (θ : Momentum) (x : Links N) (m : Alias N) := bump θ m * ‖mode m x‖

def moment (θ : Momentum) (x : Links N) := ∑ m, √(bump θ m) * mass θ x m

theorem mass_nonneg (θ : Momentum) (x : Links N) (m : Alias N) : 0 ≤ mass θ x m :=
  mul_nonneg (bump_pos θ m).le (norm_nonneg _)

theorem low_sum (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (D : Links N) :
    quarter N * (∑ m ∈ lowSet N θ (√(N:ℝ)), mass θ D m) ≤ 16 * (N * H1 θ D) := by
  have hh := low_count hN hθ (R := √(N:ℝ)) (Real.one_le_sqrt.mpr (by exact_mod_cast hN))
  let S := lowSet N θ (√(N:ℝ))
  have hc : (∑ m ∈ S, mass θ D m)^2 ≤ (S.card:ℝ) * ∑ m ∈ S, mass θ D m ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (mass θ D)
  have hu : ∑ m ∈ S, mass θ D m ^ 2 ≤ (2 * H1 θ D)^2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans
      (sum_first θ D)
  have : 0 ≤ H1 θ D := sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,quarter_sq]
  refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul hh hu
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))) (sqrt_nonneg _)).trans_eq ?_
  have hx := sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
  calc
    _ = 256 * ((√(N:ℝ))^2)^2 * H1 θ D ^ 2 := by ring
    _ = _ := by rw [hx]; ring

theorem interpolate (hN : 0 < N) (hθ : ∀ i, |θ i| ≤ π) (D : Links N) :
    quarter N * (∑ m, mass θ D m) ≤ 16 * (N * H1 θ D) + moment θ D := by
  let S := lowSet N θ (√(N:ℝ))
  rw [← sum_add_sum_compl S (mass θ D),mul_add]
  apply add_le_add (low_sum hN hθ D)
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ Sᶜ)
    (fun i _ _ => mul_nonneg (sqrt_nonneg _) (mass_nonneg θ D i)))
  intro m hm
  have hh : √(N:ℝ) < bump θ m := by
    simpa [S,lowSet] using hm
  exact mul_le_mul_of_nonneg_right (sqrt_le_sqrt hh.le) (mass_nonneg _ _ _)

end KS.Dyadic
