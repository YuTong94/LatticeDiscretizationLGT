import KSRefinement.RatioAverage

/-!
# Stability of the forward Morse map on cubes

The same mixed Sylvester estimate used in comparing periods applies
with unit transport. No loss in the exponent is needed here.
-/
noncomputable section
namespace KS.Tile.ShellChart
open Flat Axial Trial Grid Block Smooth Filter Topology
open scoped Classical Matrix
set_option synthInstance.maxSize 1024
variable {S : Schedule} {A : Interaction S} {k m n N T : ℕ} [NeZero N] [NeZero T]
  {s C D : ℝ} {u : ℕ → ℝ} (Q : ShellChart A k)

open Finset Real
variable {p q : ℝ}

open Decay

theorem root_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ≤ Q.P.σ/2/12 ∧ r ≤ Q.bufferRadius ∧
    ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r →
    let U := cubeInput i x
    Transfers (finePos (i+1) (i+1) k) (Flat.position 0) 0 0
      (u i * ((S.s:ℝ)^(-p))^n) 1 1
      (Q.root (j+S.k*n) U v) (Q.root (l+S.k*n) U v) := by
  obtain ⟨G⟩ := mixed_control k (U := Q.d.root) Q.d.rate Q.d.inverse_pos
  obtain ⟨s,r,hs,hr,ht,hd,u,hu,hh⟩ := Q.average_comparison hA h
  refine ⟨s,r,hs,hr,ht,hd,_,(Subexponential.const G.nonneg).mul hu,?_⟩
  intro i j l n x hx v hv U
  letI := fineMetric (i+1) (i+1) k
  have hU : Q.near U := Q.cube_near i (hx.le.trans ht)
  have h₁ := ((hv.trans_le hd).trans Q.buffer_lt).le.trans Q.P.top.inner_range
  have ha := (Q.center_control hU (j+S.k*n)).2
  have hb := (Q.center_control hU (l+S.k*n)).2
  have hw := hh i j l n x hx v hv
  dsimp only at hw
  rw [← ha.square _ h₁,← hb.square _ h₁] at hw
  rw [mul_assoc]
  exact G.transfer _ _ _ _ (ha.roots v h₁) (hb.roots v h₁) le_rfl G.pos.le
    (mul_nonneg (hu.nonneg _) (by positivity)) hw

theorem forward_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s r : ℝ, 0 < s ∧ 0 < r ∧ s ≤ Q.P.σ/2/12 ∧ r ≤ Q.bufferRadius ∧
    ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s → ∀ v : CubeSlice i k, ‖v‖ < r →
    ‖Q.forward (j+S.k*n) (cubeInput i x) v - Q.forward (l+S.k*n) (cubeInput i x) v‖ ≤
      u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨s,r,hs,hr,ht,hd,u,hu,hh⟩ := Q.root_comparison hA h
  refine ⟨s,r,hs,hr,ht,hd,_,hu.mul (Subexponential.const hr.le),?_⟩
  intro i j l n x hx v hv
  rw [mul_right_comm (u i)]
  exact (hh i j l n x hx v hv).mulVec_one (mul_nonneg (hu.nonneg _) (by positivity)) hv.le

end KS.Tile.ShellChart
