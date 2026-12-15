import KSRefinement.RetainedMatch

/-!
# A common exceptional set for the six spatial components
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory
variable {x y : R.Inputs}
open Spatial Finset
variable {d : Decay.KernelCost} {p q r : Fin R.J} {C D β : ℝ}
variable {h : Kernels hA k ρ} {E : Type} [Fintype E]
variable {u : R.Fields} {α : ℝ}
variable {B : ℝ}

def order (R : Route N T n k) := 300 + ⌈R.limit R.J⌉₊

omit [NeZero N] [NeZero T] in
theorem order_min (R : Route N T n k) : 300 ≤ R.order := Nat.le_add_right ..

omit [NeZero T] in
theorem order_bound (R : Route N T n k) :
    (R.order:ℝ) ≤ 302 * exp (R.final / 200) := by
  have hp := R.one_le_limit R.J
  have hh := Nat.ceil_lt_add_one (R.limit_pos R.J).le
  rw [order,Nat.cast_add,Nat.cast_ofNat,show exp (R.final / 200) = R.limit R.J from
    (R.limit_exp _).symm]
  linarith

omit [NeZero T] in
theorem order_tail (R : Route N T n k) :
    exp (-(R.order:ℝ)) ≤ rare 1 R.final := by
  rw [rare,neg_one_mul,exp_le_exp,neg_le_neg_iff,order,Nat.cast_add]
  apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
  exact le_trans (R.limit_exp R.J).symm.le (Nat.le_ceil _)

def MatchAll (R : Route N T n k) (i j : ℕ) (u : R.Fields) (B : ℝ) :=
  ∀ a d, R.Match i j a d u B

omit [NeZero T] in
theorem MatchAll.weaken (h : R.MatchAll i j u B) {B' : ℝ} (hb : B ≤ B') :
    R.MatchAll i j u B' := by
  intro a d
  exact (h a d).trans (mul_le_mul_of_nonneg_right hb (rpow_nonneg (R.spacing_pos _).le _))

theorem match_all (h : Kernels hA k ρ) (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hi : i ≤ j) (hj : j ≤ R.J) (hy : 3*R.final ≤ level N (R.L j).i)
    (hz : Reconstruction.threshold (18*T/N) (1/2) 1 ≤ R.final) (D : ℝ) (hC : 0 ≤ C) :
    WithFailure R.joint (121 * rare 1 R.final) (fun x => ∀ u : R.Fields,
      R.Controlled hA ρ D C u x → R.MatchAll i j u (R.matchFactor h R.order D C)) := by
  have he (z : Fin 2 × Fin 3) := match_uniform h hc hi hj hy R.order_min D hC z.1 z.2
  have hh := WithFailure.all he
  have ho : WithFailure R.joint (rare 1 R.final) (fun x => x ∉ R.overflow) :=
    ⟨R.overflow,R.measurable_overflow,overflow_tail hz,fun _ hx => hx⟩
  refine ((hh.and ho).weaken ?_).imp ?_
  · rw [show Fintype.card (Fin 2 × Fin 3) = 6 by decide,Nat.cast_ofNat]
    linarith only [R.order_tail]
  rintro x ⟨hx,ho'⟩ u hu a d
  exact hx (a,d) ho' u hu

end KS.Tile.Route
