import KSRefinement.RatioBackward

/-!
# Stability of the forward Jacobian

Scalar interpolation is applied separately to each component of the
forward map. Its derivative in a unit coordinate direction gives a
matrix entry. A single factor of the free dimension controls row sums.
-/
noncomputable section
namespace KS.Smooth
open Flat
open scoped Classical

theorem jacobian_change {I : Type} [Fintype I] [DecidableEq I]
    {f g : (I → ℝ) → I → ℝ} {x : I → ℝ} {C : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i j : I) (h : AtBound 1 (fun y => f y i - g y i) x C) :
    ‖jacobian f x i j - jacobian g x i j‖ ≤ C := by
  have hd := hasFDerivAt_pi'.mp (hf.hasFDerivAt.fun_sub hg.hasFDerivAt) i
  have he := (h.fixedDir_le (Flat.unit_norm j).le).value
  change ‖fderiv ℝ (fun y => (f y - g y) i) x (unit j)‖ ≤ C at he
  rw [hd.fderiv] at he
  exact he

end KS.Smooth

namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

theorem jacobian_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ≤ Q.P.σ/2/12 ∧
    ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r →
    let U := cubeInput i x
    Transfers (finePos (i+1) (i+1) k) (Flat.position 0) 0 0
      (u i * ((S.s:ℝ)^(-q))^n) 1 1
      (jacobian (Q.forward (j+S.k*n) U) v) (jacobian (Q.forward (l+S.k*n) U) v) := by
  obtain ⟨m,hm,hM⟩ := higher_rate 1 hq hl
  obtain ⟨s,r,hs,hr,ht,hd,u,hu,hv⟩ := Q.forward_comparison hA h
  obtain ⟨B,hb,hB⟩ := Q.forward_bound hA ha m
  obtain ⟨C,hc,hC⟩ := hM (half_lt_self hr)
  let w (i : ℕ) := max (u i) (B+B)
  have hw : Subexponential w := hu.max (Subexponential.const (by positivity))
  refine ⟨s,r/2,hs,half_pos hr,ht,_,(source_majorant k).mul
    ((Subexponential.const (zero_le_one.trans hc)).mul hw),?_⟩
  intro i j l n x hx v hy U
  have hU : Q.near U := Q.cube_near i (hx.le.trans ht)
  let I := j+S.k*n
  let J := l+S.k*n
  have hf (a : ℕ) (y : CubeSlice i k) (hz : ‖y‖ < r) : AtBound m (Q.forward a U) y B :=
    hB _ _ a U hU _ ((hz.trans_le hd).trans Q.buffer_lt)
  have hg (a : ℕ) := ((hf a v (hy.trans (half_lt_self hr))).lower hm).smooth.differentiableAt
    (by simp)
  have hn : 0 ≤ log S.s * n := mul_nonneg (log_pos S.large).le (Nat.cast_nonneg _)
  rw [mul_assoc (sourceSize k i)]
  apply Transfers.of_entries
  intro e b
  apply jacobian_change (hg I) (hg J)
  rw [S.rate_eq]
  apply hC (CubeSlice i k) (hw.nonneg i) hn _ _ _ v hy
  · intro y hz
    exact (((hf I y hz).proj e).sub ((hf J y hz).proj e)).mono (le_max_right ..)
  intro y hz
  rw [← S.rate_eq]
  exact (norm_le_pi_norm (Q.forward I U y - Q.forward J U y) e).trans
    ((hv i j l n x hx y hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))

end KS.Tile.ShellChart
