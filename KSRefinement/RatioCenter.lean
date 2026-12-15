import KSRefinement.RatioEnergy

/-!
# Comparing the stationary points at two incoming ratios

Test the gradient of the first energy at the center for the second.
The exact Morse displacement estimate converts the gradient error
into a center error with no loss in the dyadic comparison rate.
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

theorem center_comparison (h : A.ComparedAt p) :
    ∃ s : ℝ, 0 < s ∧ ∃ u : ℕ → ℝ, Subexponential u ∧
    ∀ i j l n x, ‖x‖ < s →
      ‖Q.cubeCenter (j+S.k*n) i x - Q.cubeCenter (l+S.k*n) i x‖ ≤
        u i * ((S.s:ℝ)^(-p))^n := by
  obtain ⟨r,hr,u,hu,he⟩ := Q.energy_comparison h 1
  obtain ⟨s,hs,hs',hg⟩ := Q.small_center_graph (lt_min hr (half_pos Q.domainRadius_pos))
  have hv := Q.d.inverse_pos
  have hD := Subexponential.const hv.le
  refine ⟨s,hs,_,hD.mul ((Subexponential.const (mul_nonneg zero_le_two hv.le)).mul hu),?_⟩
  intro i j l n x hx
  let a := j+S.k*n
  let b := l+S.k*n
  let U := cubeInput i x
  let y := Q.center b U
  let L := u i * ((S.s:ℝ)^(-p))^n
  have hL : 0 ≤ L := mul_nonneg (hu.nonneg _) (by positivity)
  have hU : Q.near U := Q.cube_near i (hx.le.trans hs')
  have hy (m : ℕ) : ‖Q.center m U‖ < Q.domainRadius/2 :=
    (norm_snd_le (x,Q.cubeCenter m i x)).trans_lt (lt_min_iff.mp (hg m i x hx)).2
  have hi : Q.Inside a U y :=
    (norm_sub_le y _).trans_lt ((add_lt_add (hy b) (hy a)).trans_eq (add_halves _))
  have hd (m : ℕ) (h' : Q.Inside m U y) : DifferentiableAt ℝ (Q.energy m U) y :=
    ((Q.center_control hU m).1.smooth _ (Q.inside_norm hU h') 1).differentiableAt (by simp)
  have hz : InteriorError (finePos (i+1) (i+1) k) (Flat.position 0) 0 0 L
      (gradVec (Q.energy a U) y) := by
    intro e
    have h₀ := he i j l n (x,y) (lt_min_iff.mp (hg b i x hx)).1
    have h₁ := (h₀.vertical (v := unit e) (Flat.unit_norm e).le).value
    change ‖fderiv ℝ (fun z => Q.energy a U z - Q.energy b U z) y (unit e)‖ ≤ L at h₁
    have h₂ : fderiv ℝ (Q.energy b U) y (unit e) = 0 :=
      congrFun (Q.center_control hU b).1.minimum.stationary e
    rw [fderiv_sub (hd a hi) (hd b (Q.center_inside b U)),ContinuousLinearMap.sub_apply,
      h₂,sub_zero,Real.norm_eq_abs] at h₁
    simpa only [innerWeight,zero_mul,exp_zero,one_mul,gradVec] using h₁
  have hw := Q.displacement_from_gradient hU hi le_rfl Q.d.decay.le hL hz
  have hh : ‖y - Q.center a U‖ ≤ Q.d.inverse*(2*Q.d.inverse*L) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => by
      simpa only [innerWeight,zero_mul,exp_zero,one_mul,Real.norm_eq_abs] using hw e
  rw [norm_sub_rev]
  exact hh.trans_eq (by unfold L; ring)

end KS.Tile.ShellChart
