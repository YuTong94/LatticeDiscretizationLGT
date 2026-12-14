import KSRefinement.CutoffRate

/-!
# Uniform comparison of the two induced Gaussian hierarchies

The exponent of the microscopic ratio can be any p in (0,1/4).
At p = 1/8 the comparison retains half the original spatial decay
rate, as needed in the Taylor recursion.
-/

noncomputable section
namespace KS.Cover
open Real

variable {α β C : ℝ} {s : ℕ} {ι : Type}

def GaussianLifts.weaken (G : GaussianLifts ι s α C) (h : β ≤ α) :
    GaussianLifts ι s β C where
  grouping := G.grouping
  constant := G.constant
  P := G.P
  gauge := G.gauge
  translate := G.translate
  bounded := G.bounded
  compose := G.compose
  gradients := by
    intro a m d x i j e
    refine (G.gradients a m d x i j e).trans ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg G.constant (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))

end KS.Cover
namespace KS.Block
open Fiber Real Rooted Iteration
open Cover (Site Edge size step cell)
open Slab (decayRate decayRate_pos)

variable {c p μ : ℝ} {M N s : ℕ} {ι : Type}

def compareCost (c p : ℝ) :=
  Dyadic.mixed (2 * gradientCost c) (16 * Dyadic.stepCost c) p

theorem compareCost_nonneg (hc : 0 < c) (p : ℝ) : 0 ≤ compareCost c p :=
  Dyadic.mixed_nonneg (mul_nonneg zero_le_two (gradientCost_pos hc).le)
    (mul_nonneg (by norm_num) (Dyadic.stepCost_pos hc).le) _

theorem derivative_chain (hc : 0 < c) (hM : 0 < M) (hN : 2 ≤ N)
    (k l : ℕ) (a : Edge) (j : Dir) (b : Edge) :
    |derivative (2^k*M) N c a j b - derivative (2^l*M) N c a j b| ≤
      16 * Dyadic.stepCost c / Dyadic.quarter M := by
  rw [← Real.dist_eq]
  refine Dyadic.quarter_between (f := fun t => derivative t N c a j b)
    (Dyadic.stepCost_pos hc).le ?_ hM k l
  intro t ht
  rw [Real.dist_eq]
  refine (derivative_step hc ht hN a j b).trans ?_
  apply div_le_div_of_nonneg_left (Dyadic.stepCost_pos hc).le (Dyadic.quarter_pos ht)
  rw [Dyadic.quarter_mul]
  exact le_mul_of_one_le_right (Dyadic.quarter_pos ht).le (Dyadic.quarter_one (by omega))

theorem derivative_comparison (hc : 0 < c) (hs : 0 < s) (hN : 2 ≤ N)
    (hp : 0 < p) (hu : p < 1/4) (m k l : ℕ) (a : Edge) (j : Dir) (b : Edge) :
    |derivative (2^k*s^m) N c a j b - derivative (2^l*s^m) N c a j b| ≤
      compareCost c p * ((s:ℝ)^(-p))^m *
        exp (-(decayRate c * (1-4*p)) * size (b.1 - cell N a.1)) := by
  have hn : 0 < N := by omega
  have h (d : ℕ) : 0 < 2^d*s^m := by positivity
  rw [show -(decayRate c * (1-4*p)) * (size (b.1 - cell N a.1):ℝ) =
    -decayRate c * (size (b.1 - cell N a.1):ℝ) * (1-4*p) by ring]
  apply Dyadic.cutoff_rate hs m hp hu _ (mul_nonneg zero_le_two (gradientCost_pos hc).le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) (Dyadic.stepCost_pos hc).le) (abs_nonneg _)
    _ (derivative_chain hc (pow_pos hs m) hN k l a j b)
  exact ((abs_sub _ _).trans (add_le_add (derivative_bound hc (h k) hn a j b)
    (derivative_bound hc (h l) hn a j b))).trans_eq (by ring)

theorem differences_comparison (hc : 0 < c) (hs : 0 < s) (hN : 2 ≤ N)
    (hp : 0 < p) (hu : p < 1/4) (m k l : ℕ) :
    Cover.Differences (decayRate c * (1-4*p)) (compareCost c p * ((s:ℝ)^(-p))^m) N
      (angles (2^k*s^m) N c - angles (2^l*s^m) N c) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  intro x i j b
  have he (P Q : ℕ) :
      (angles P N c - angles Q N c) (step x i,j) b -
        (angles P N c - angles Q N c) (x,j) b =
      (derivative P N c (x,j) i b - derivative Q N c (x,j) i b) / N^2 := by
    simp only [Pi.sub_apply,angles,derivative]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : (0:ℝ) < (N:ℝ)^2),Real.rpow_neg hn.le,
    Real.rpow_two,div_eq_mul_inv,mul_right_comm (compareCost c p * _)]
  exact mul_le_mul_of_nonneg_right (derivative_comparison hc hs hN hp hu m k l (x,j) i b)
    (by positivity)

def comparing (hc : 0 < c) (hs : 2 ≤ s) (d : ι × Bool → ℕ) :
    Cover.GaussianLifts (ι × Bool) s (decayRate c / 2) (gradientCost c) :=
  (lifts hc hs (fun a => 2^d a) (fun _ => by positivity)).weaken (half_le_self (decayRate_pos hc).le)

theorem close (hc : 0 < c) (hs : 2 ≤ s) (d : ι × Bool → ℕ) : (comparing hc hs d).Close := by
  refine ⟨compareCost c (1/8),compareCost_nonneg hc _,fun a m => ?_⟩
  have hh := differences_comparison hc (zero_lt_two.trans_le hs) hs
    (by norm_num : (0:ℝ) < 1/8) (by norm_num) m (d (a,false)) (d (a,true))
  rw [show decayRate c * (1 - 4 * (1/8)) = decayRate c / 2 by ring] at hh
  change Cover.Differences _ _ (s^(0+1)) (angles (2^d (a,false)*s^m) (s^(0+1)) c -
    angles (2^d (a,true)*s^m) (s^(0+1)) c)
  rw [Nat.zero_add,pow_one]
  exact hh

theorem compared (hc : 0 < c) (hs : 2 ≤ s) (d : ι × Bool → ℕ) (hm : 0 < μ)
    (hg : μ < decayRate c / 2) :
    ((comparing hc hs d).hierarchy hm hg).Compared :=
  (comparing hc hs d).compared hm hg (close hc hs d)

theorem uniform (hc : 0 < c) (hs : 2 ≤ s) (d : ι × Bool → ℕ) (hm : 0 < μ)
    (hg : μ < decayRate c / 2) (R : Recursion ((comparing hc hs d).hierarchy hm hg)) :
    ∃ A : ℝ, 0 < A ∧ ∀ e i n,
      ‖R.x e (i,false) n - R.x e (i,true) n‖ ≤ A * (rate s)^n :=
  R.uniform (compared hc hs d hm hg)

end KS.Block
