import KSRefinement.RatioLog

/-!
# Comparing both Jacobian contributions at the actual inverse images

A derivative bound for the Morse logarithm handles the displacement.
The hard-constraint matrix has no explicit dependence on the incoming
ratio. Its argument is the only source of change.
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

theorem shifted_log_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n (y : CubeData i k), ‖y‖ < s → ∀ e,
      ‖Q.cubeMorseLog (j+S.k*n) i e (y.1,Q.cubeShift (j+S.k*n) i y) -
        Q.cubeMorseLog (l+S.k*n) i e (y.1,Q.cubeShift (l+S.k*n) i y)‖ ≤
        u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨a,r,ha',hr,ht,u,hu,h₁⟩ := Q.common_log hA ha h hq hl
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.shift_comparison hA (h.lower hl.le)
  obtain ⟨c,hc,h₃⟩ := Q.shift_small hr
  obtain ⟨K,hK⟩ := Q.morse_control hA ha (n := 1) le_rfl
  refine ⟨_,lt_min ha' (lt_min hb hc),_,hu.add ((Subexponential.const K.nonneg).mul hv),?_⟩
  intro i j l n y hy e
  obtain ⟨hx,hy'⟩ := lt_min_iff.mp hy
  obtain ⟨hz,hw⟩ := lt_min_iff.mp hy'
  have hx' := (norm_fst_le y).trans_lt hx
  let I := j+S.k*n
  let J := l+S.k*n
  let U := cubeInput i y.1
  have hU : Q.near U := Q.cube_near i (hx'.le.trans ht)
  have he := h₁ i j l n y.1 hx' _ (h₃ I i y hw) e
  have hd := AtBound.ball_change (f := fun z => morseLogEntry (Q.energy J U)
      (Q.center J U) z e) (fun z hz => (hK _ _ J U hU z hz e).bound)
      (Q.shift_inside hU I y.2) (Q.shift_inside hU J y.2)
  rw [add_mul (u i),mul_assoc K.size]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q.cubeMorseLog J i e
    (y.1,Q.cubeShift I i y)) _).trans (add_le_add he ?_)
  exact hd.trans (mul_le_mul_of_nonneg_left (h₂ i j l n y hz) K.nonneg)

theorem cubeFree_eq (m i) (y : CubeData i k) :
    Q.cubeFree m i y = Q.cubeSolve i (y.1,Q.cubeArgument m i y) := rfl

theorem free_small (ha : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∀ m i y, ‖y‖ < r → ‖(y.1,Q.cubeFree m i y)‖ < s := by
  obtain ⟨a,h₁,hh⟩ := Q.solve_small ha
  obtain ⟨b,h₂,hb⟩ := Q.argument_small h₁
  refine ⟨min s b,lt_min ha h₂,fun m i y hy => ?_⟩
  obtain ⟨ha',hb'⟩ := lt_min_iff.mp hy
  rw [Prod.norm_def,Q.cubeFree_eq]
  exact max_lt ((norm_fst_le y).trans_lt ha') (hh i _ (hb m i y hb'))

theorem hard_log_comparison (hA : A.Regular) (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n (y : CubeData i k), ‖y‖ < s → ∀ e,
    let B := readB (cubeInput i y.1)
    ‖correctionEntry k B (Q.cubeFree (j+S.k*n) i y) e -
      correctionEntry k B (Q.cubeFree (l+S.k*n) i y) e‖ ≤ u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨a,ha,u,hu,h₁⟩ := Q.correction_derivatives 1
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.free_comparison hA h
  obtain ⟨c,hc,h₃⟩ := Q.free_small ha
  refine ⟨_,lt_min hb hc,_,hu.mul hv,?_⟩
  intro i j l n y hy e B
  obtain ⟨hy',hz⟩ := lt_min_iff.mp hy
  have hd := AtBound.ball_change (f := fun z => matrixLog (cubeLift i k z) e e)
    (fun z hh => (h₁ i z hh).entry e e) (h₃ (j+S.k*n) i y hz) (h₃ (l+S.k*n) i y hz)
  rw [norm_vertical] at hd
  rw [mul_assoc (u i)]
  unfold B
  simp only [correctionEntry,readB,coarseField,(Torus.chart _ _).pack_read]
  exact hd.trans (mul_le_mul_of_nonneg_left (h₂ i j l n y hy') (hu.nonneg i))

theorem axis_comparison (hA : A.Regular) (ha : Q.R.Adequate)
    (h : A.ComparedAt p) (hq : 0 < q) (hl : q < p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n y, ‖y‖ < s → ∀ d e,
      ‖Q.cubeTerm (j+S.k*n) d i (.inl e) y - Q.cubeTerm (l+S.k*n) d i (.inl e) y‖ ≤
        u i * ((S.s:ℝ)^(-q))^n := by
  obtain ⟨a,ha',u,hu,h₁⟩ := Q.shifted_log_comparison hA ha h hq hl
  obtain ⟨b,hb,v,hv,h₂⟩ := Q.hard_log_comparison hA (h.lower hl.le)
  refine ⟨_,lt_min ha' hb,_,hu.add hv,?_⟩
  intro i j l n y hy d e
  obtain ⟨hy',hz⟩ := lt_min_iff.mp hy
  simp only [cubeTerm,axis_term]
  split
  · rw [add_sub_add_comm,add_mul (u i)]
    exact (norm_add_le ..).trans (add_le_add (h₁ i j l n y hy' e) (h₂ i j l n y hz e))
  rw [sub_self,norm_zero]
  exact mul_nonneg ((hu.add hv).nonneg i) (by positivity)

end KS.Tile.ShellChart
