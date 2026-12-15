import KSRefinement.TiltCubeSlope

/-!
# First fluctuation derivative at small periodic backgrounds

A centered cubic comparison transfers the estimate to a rectangular
torus. The excess is exponentially small in the comparison radius.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Metric Cover

theorem cube_slope_linear (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s C : ℝ, 0 < s ∧ 0 ≤ C ∧ ∀ m, ColorInvariant S.μ (A.atRatio m) →
      ∀ j i e, pairRoot (i+1) (i+1) k e = 0 →
      ∀ x, ‖x‖ < s → |Q.cubeSlope m j i e x| ≤ C*‖x‖ := by
  obtain ⟨s,C,hs,hC,h⟩ := Q.cube_slope_bounds hA ha 1
  refine ⟨s,C,hs,hC,fun m hc j i e he x hx => ?_⟩
  let f := Q.cubeSlope m j i e
  have hf (y) (hy : y ∈ ball (0:LogField) s) : AtBound 1 f y C :=
    h m j i e he y (mem_ball_zero_iff.mp hy)
  have hg (y) (hy : y ∈ ball (0:LogField) s) : ‖fderiv ℝ f y‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro v
    have hb := (iteratedFDeriv ℝ 1 f y).le_opNorm_mul_prod_of_le
      (m := fun _ => v) (fun _ => le_rfl)
    simpa only [iteratedFDeriv_one_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one] using hb.trans
      (mul_le_mul_of_nonneg_right ((hf y hy).estimate 1 le_rfl) (by positivity))
  have hl := (convex_ball (0:LogField) s).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hf y hy).smooth.differentiableAt (by simp)) hg
    (mem_ball_self hs) (mem_ball_zero_iff.mpr hx)
  have hz : lift (cubeInput i 0) = 1 := by
    funext a
    rw [cubeInput,lift,periodic,oriented_pack]
    exact rotate_zero
  have h₀ : f 0 = 0 := Q.axisSlope_zero hc hz _ _
  simpa only [h₀,sub_zero,Real.norm_eq_abs] using hl

omit [NeZero N] [NeZero T] in
theorem angle_field {d : ℝ} (hd : 0 ≤ d) {U : SpaceTime N T}
    (hu : ∀ e, gap (lift U e) ≤ d) (hsmall : d < Chart.width/4) (z : Point N T) :
    ∃ x : LogField, ‖x‖ ≤ coordCost*d ∧ ∀ e, Binary.translate (site z) (lift U) e =
      rotate (angles x e) := by
  let V := Binary.translate (site z) (lift U)
  have hb (e : Edge) : ‖angle (V e)‖ ≤ coordCost*d :=
    (angle_le _).trans (mul_le_mul_of_nonneg_left (hu _) coordCost_nonneg)
  let x : LogField := ⟨fun e => angle (V e.1) e.2,memℓp_infty ⟨coordCost*d,by
    rintro _ ⟨e,rfl⟩
    exact (norm_le_pi_norm _ e.2).trans (hb e.1)⟩⟩
  refine ⟨x,lp.norm_le_of_forall_le (mul_nonneg coordCost_nonneg hd)
    (fun e => (norm_le_pi_norm (angle (V e.1)) e.2).trans (hb e.1)),fun e => ?_⟩
  exact (rotate_angle ((hu _).trans_lt hsmall)).symm

theorem small_slope (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ d₀ C η : ℝ, 0 < d₀ ∧ 0 ≤ C ∧ 0 < η ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ColorInvariant S.μ (A.atRatio m) →
      ∀ (U : SpaceTime N T) d, 0 ≤ d → d ≤ d₀ → (∀ e, gap (lift U e) ≤ d) →
      ∀ j e, ∀ R : ℝ, 0 ≤ R → Box.Fits N T R →
        |Q.axisSlope m j U e| ≤ C*(d + exp (-η*R)) := by
  obtain ⟨s,a,hs,ha',h⟩ := Q.cube_slope_linear hA ha
  obtain ⟨b,hb,v,hv⟩ := Q.axis_slope_locality hA ha
  obtain ⟨d₀,hd,h₀⟩ := small_multiple coordCost (lt_min hs (show 0 < b/12 by positivity))
  have hc := coordCost_nonneg
  have hw := Chart.width_pos
  let C := max v.size (a*coordCost)
  have hC := v.nonneg.trans (le_max_left v.size (a*coordCost))
  refine ⟨min d₀ (min (Chart.width/8) (b/4)),C,v.rate,by positivity,hC,v.pos,?_⟩
  intro N T _ _ m hcolor U d hd' hd'' hU j e R hR hz
  obtain ⟨h₁,h₂,h₃⟩ := (le_min_iff.mp hd'').imp id le_min_iff.mp
  let z := pairRoot N T k e
  obtain ⟨x,hx,he⟩ := angle_field hd' hU (by linarith) z
  have hx' := hx.trans_lt (h₀ d hd' h₁)
  obtain ⟨i,hi⟩ := exists_nat_ge (2*R)
  have hy : Box.Fits (i+1) (i+1) R := by constructor <;> push_cast <;> linarith
  have hreg : Axial.Regular b (lift U) := (chord_regular hU).weaken (by linarith)
  let y : Point (i+1) (i+1) := 0
  have heq : Agrees z y R (lift U) (lift (cubeInput i x)) := by
    intro l hl
    exact (he l).trans (periodic_read hy y _ l hl).symm
  have hsmall := angles_small (hx'.le.trans (min_le_right ..))
  have hv' := hv N T _ _ m j U (cubeInput i x) hreg (hsmall.regular y) z y R hR hz hy heq e rfl
  have hr : pairRoot (i+1) (i+1) k (copyAxis k z y e) = 0 := by
    rw [pairRoot_copy,show pairRoot N T k e = z from rfl,copy_center]
  have hl := h m hcolor j i _ hr x (hx'.trans_le (min_le_left ..))
  rw [cubeSlope] at hl
  have hxC : a*‖x‖ ≤ C*d := by
    apply (mul_le_mul_of_nonneg_left hx ha').trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hd'
  have hh := hv'.trans (mul_le_mul_of_nonneg_right (le_max_left v.size (a*coordCost))
    (exp_pos _).le)
  rw [mul_add]
  exact (abs_sub_abs_le_abs_sub _ _ |>.trans hh |> sub_le_iff_le_add.mp).trans
    (by rw [add_comm]; exact add_le_add (hl.trans hxC) le_rfl)

end KS.Tile.ShellChart
