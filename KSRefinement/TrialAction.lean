import KSRefinement.PeriodicCover
import KSRefinement.SlabTrace

/-!
# Actual evaluation of the truncated trial action (2)

The coupling parameter ρ is GL in units of the spatial period. At
logarithmic level y the local parameter is ρ exp(-y). All derivatives
are on the cover, whereas the action sums exactly one root per periodic
vertex. No regularity or smallness assumption is needed for sensitivity
to the stored coefficient array.
-/

noncomputable section
namespace KS.Trial
open Rooted Iteration Axial Real Finset
open Cover (Component Site)
open Block (Jets)
open scoped Classical

local instance : Fintype (Degree 5) := Fintype.ofFinite _

variable {N T : ℕ} [NeZero N] [NeZero T] {μ ρ t y R : ℝ}

def factor (t : ℝ) (d : Degree 5) := t^d.ell / t

def root (μ t : ℝ) (U : Links) (v : Jets) (z : Site) :=
  ∑ d, factor t d * density μ (v d) z U

def action (μ t : ℝ) (U : SpaceTime N T) (v : Jets) :=
  ∑ z : Grid.Point N T, root μ t (Grid.lift U) v (Grid.site z)

def cost (hm : 0 < μ) (ρ : ℝ) :=
  ∑ d : Degree 5, ((1+ρ)^5/ρ) * (allowance hm 0 * amplitude^d.k)

theorem cost_nonneg (hm : 0 < μ) (hr : 0 < ρ) : 0 ≤ cost hm ρ :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity)
    (mul_nonneg (allowance_pos hm 0).le (pow_nonneg amplitude_pos.le _))

theorem factor_le (hr : 0 < ρ) (hy : 0 ≤ y) (d : Degree 5) :
    |factor (ρ / exp y) d| ≤ ((1+ρ)^5/ρ) * exp y := by
  have hp := exp_pos y
  have h₁ : ρ / exp y ≤ 1+ρ := (div_le_self hr.le (one_le_exp hy)).trans
    (le_add_of_nonneg_left zero_le_one)
  rw [factor,abs_of_pos (by positivity : 0 < (ρ / exp y)^d.ell / (ρ / exp y))]
  exact (div_le_div_of_nonneg_right ((pow_le_pow_left₀ (by positivity) h₁ d.ell).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right hr.le) d.loop_le)) (by positivity :
    0 ≤ ρ / exp y)).trans_eq (by field_simp)

theorem density_sub (hm : 0 < μ) {k : ℕ} (v w : Coeff Component k) (z : Site) (U : Links) :
    density μ (v-w) z U = density μ v z U - density μ w z U := by
  rw [value hm,value hm,value hm,map_sub]
  rfl

theorem root_change (hm : 0 < μ) (hr : 0 < ρ) (hy : 0 ≤ y)
    (U : Links) (z : Site) (v w : Jets) (h : ∀ d, ‖v d - w d‖ ≤ R) :
    |root μ (ρ / exp y) U v z - root μ (ρ / exp y) U w z| ≤ cost hm ρ * exp y * R := by
  rw [root,root,← sum_sub_distrib,cost,sum_mul,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro d _
  rw [← mul_sub,abs_mul,← density_sub hm]
  have hb : 0 ≤ allowance hm 0 * amplitude^d.k :=
    mul_nonneg (allowance_pos _ _).le (pow_nonneg amplitude_pos.le _)
  refine (mul_le_mul (factor_le hr hy d)
    ((density_bound hm (v d-w d) z U).trans (mul_le_mul_of_nonneg_left (h d) hb))
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem action_change (hm : 0 < μ) (hr : 0 < ρ) (hy : 0 ≤ y)
    (U : SpaceTime N T) (v w : Jets) (h : ∀ d, ‖v d - w d‖ ≤ R) :
    |action μ (ρ / exp y) U v - action μ (ρ / exp y) U w| ≤
      (T:ℝ)*N*N*(cost hm ρ * exp y * R) := by
  rw [action,action,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun z _ => root_change hm hr hy (Grid.lift U) (Grid.site z) v w h).trans_eq ?_)
  rw [sum_const,card_univ,Grid.count,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]

def logDensity (μ ρ : ℝ) (i : ℕ) (U : SpaceTime (N*2^i) (T*2^i)) (v : Jets) :=
  -action μ (ρ / exp (level N i)) U v

theorem mesh (N : ℕ) [NeZero N] (i : ℕ) : exp (level N i) = ((N*2^i:ℕ):ℝ) := by
  have hp := NeZero.pos N
  rw [level_eq N i hp,exp_log (by positivity),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem nonneg (N : ℕ) [NeZero N] (i : ℕ) : 0 ≤ level N i := by
  rw [← exp_le_exp,exp_zero,mesh]
  exact_mod_cast (NeZero.pos (N*2^i))

def volumeCost (N T : ℕ) (hm : 0 < μ) (ρ : ℝ) := (T:ℝ) / N * cost hm ρ

theorem sensitivity (hm : 0 < μ) (hr : 0 < ρ) (i : ℕ)
    (U : SpaceTime (N*2^i) (T*2^i)) (v w : Jets)
    (h : ∀ d, ‖v d - w d‖ ≤ R) :
    |logDensity μ ρ i U v - logDensity μ ρ i U w| ≤
      volumeCost N T hm ρ * exp (4*level N i) * R := by
  rw [logDensity,logDensity,neg_sub_neg,abs_sub_comm]
  refine (action_change hm hr (nonneg N i) U v w h).trans_eq ?_
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [show (4:ℝ)*level N i = ((4:ℕ):ℝ)*level N i by norm_num,exp_nat_mul,mesh,volumeCost]
  push_cast
  field_simp
  ring

end KS.Trial
