import KSRefinement.RatioForward

/-!
# Comparing the inverse images of a fixed Morse coordinate

The inverse maps send one uniform ball into any prescribed smaller
neighborhood. Compare their forward maps at the second inverse image,
then apply the lower bound for the first forward map.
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

theorem shift_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s →
      ‖Q.cubeShift (j+S.k*n) i y - Q.cubeShift (l+S.k*n) i y‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨s,r,hs,hr,ht,_,u,hu,hh⟩ := Q.forward_comparison hA h
  obtain ⟨a,ha,he⟩ := Q.shift_small hr
  have hd := mul_nonneg zero_le_two Q.d.inverse_pos.le
  refine ⟨min s a,lt_min hs ha,_,(Subexponential.const hd).mul hu,?_⟩
  intro i j l n y hy
  letI := fineMetric (i+1) (i+1) k
  let U := cubeInput i y.1
  let I := j+S.k*n
  let J := l+S.k*n
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have hx := (norm_fst_le y).trans_lt hy₁
  have hU : Q.near U := Q.cube_near i (hx.le.trans ht)
  have hv (m) : ‖Q.shiftInput m U y.2‖ ≤ Q.d.domain :=
    ((Q.shift_inside hU m y.2).trans (Q.inner_lt.trans Q.domain_lt)).le
  have hb : ‖Q.cubeShift I i y - Q.cubeShift J i y‖ ≤ 2*Q.d.inverse*
      ‖Q.forward I U (Q.shiftInput I U y.2) - Q.forward I U (Q.shiftInput J U y.2)‖ :=
    (Q.center_control hU I).2.lower Q.d.window (hv I) (hv J)
  rw [Q.forward_shift hU,← Q.forward_shift hU J,norm_sub_rev
    (Q.forward J U _) (Q.forward I U _)] at hb
  rw [mul_assoc (2*Q.d.inverse)]
  exact hb.trans (mul_le_mul_of_nonneg_left (hh i j l n y.1 hx _ (he J i y hy₂)) hd)

theorem argument_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s →
      ‖Q.cubeArgument (j+S.k*n) i y - Q.cubeArgument (l+S.k*n) i y‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,hh⟩ := Q.center_comparison h
  obtain ⟨b,hb,v,hv,he⟩ := Q.shift_comparison hA h
  refine ⟨min a b,lt_min ha hb,_,hu.add hv,?_⟩
  intro i j l n y hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  simp only [cubeArgument,input,globalInput,Function.comp_apply,fromMorse,
    add_sub_add_comm,add_mul (u i)]
  exact (norm_add_le ..).trans (add_le_add
    (hh i j l n y.1 ((norm_fst_le y).trans_lt h₁)) (he i j l n y h₂))

theorem free_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s →
      ‖Q.cubeFree (j+S.k*n) i y - Q.cubeFree (l+S.k*n) i y‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,hh⟩ := Q.argument_comparison hA h
  obtain ⟨b,hb,v,hv,he⟩ := Q.solve_bound 1
  obtain ⟨r,hr,hr'⟩ := Q.argument_small hb
  refine ⟨min a r,lt_min ha hr,_,hv.mul hu,?_⟩
  intro i j l n y hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hy
  have hl := AtBound.ball_change (he i) (hr' (j+S.k*n) i y h₂) (hr' (l+S.k*n) i y h₂)
  rw [norm_vertical] at hl
  rw [mul_assoc (v i)]
  exact hl.trans (mul_le_mul_of_nonneg_left (hh i j l n y h₁) (hv.nonneg i))

end KS.Tile.ShellChart
