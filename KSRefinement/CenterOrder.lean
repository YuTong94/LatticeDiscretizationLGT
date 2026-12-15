import KSRefinement.ClassicalOrder

/-!
# Order of the displacement of the physical minimum

At the second stationary point the vertical gradient of the first
energy is the restriction of the joint gradient of the difference.
The Morse estimate applies on a common neighborhood of zero.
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

open Rooted Iteration
open Cover (Component Site)
variable {W : Schedule} {B : Interaction W} (P : ShellChart B k) {i : ℕ}

open Decay

theorem local_displacement (hA : A.Regular) (hB : B.Regular) (m i : ℕ) :
    ∀ᶠ x in 𝓝 (0 : LogField), ‖Q.centerPair m i x - P.centerPair m i x‖ ≤
      Q.d.inverse * (2 * Q.d.inverse *
        ‖fderiv ℝ (fun p => Q.cubeEnergy m i p - P.cubeEnergy m i p) (P.centerPair m i x)‖) := by
  obtain ⟨a,ha,u,_,h₁⟩ := Q.cube_energy hA 1
  obtain ⟨b,hb,v,_,h₂⟩ := P.cube_energy hB 1
  have ht := (P.center_order hB m i).tendsto
  have hs := ((P.center_order hB m i).sub (Q.center_order hA m i)).tendsto
  filter_upwards [ht.eventually (near_zero (lt_min ha hb)),
    hs.eventually (near_zero Q.domainRadius_pos),near_zero Q.small_cube,near_zero P.small_cube]
    with x hx hy hq hp
  let U := cubeInput i x
  let y := P.center m U
  let H := fun p => Q.cubeEnergy m i p - P.cubeEnergy m i p
  let L := ‖fderiv ℝ H (x,y)‖
  have hL : 0 ≤ L := norm_nonneg _
  have hU : Q.near U := Q.cube_near i hq.le
  have hV : P.near U := P.cube_near i hp.le
  have hi : Q.Inside m U y := (norm_snd_le _).trans_lt hy
  have df : DifferentiableAt ℝ (Q.cubeEnergy m i) (x,y) :=
    (h₁ m i _ (lt_min_iff.mp hx).1).smooth.differentiableAt (by simp)
  have dg : DifferentiableAt ℝ (P.cubeEnergy m i) (x,y) :=
    (h₂ m i _ (lt_min_iff.mp hx).2).smooth.differentiableAt (by simp)
  have hz : InteriorError (finePos (i+1) (i+1) k) (Flat.position 0) 0 0 L
      (gradVec (Q.energy m U) y) := by
    intro e
    have hu : ‖((0:LogField),unit e)‖ ≤ 1 :=
      norm_prod_le_iff.mpr ⟨by rw [norm_zero]; exact zero_le_one,(Flat.unit_norm e).le⟩
    have hh : ‖fderiv ℝ H (x,y) (0,unit e)‖ ≤ L :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_right hL hu)
    have he : fderiv ℝ (fun w => P.cubeEnergy m i (x,w)) y (unit e) = 0 :=
      congrFun (P.center_control hV m).1.minimum.stationary e
    unfold H at hh
    rw [fderiv_sub df dg,ContinuousLinearMap.sub_apply,← slice_direction df,
      ← slice_direction dg,he,sub_zero,Real.norm_eq_abs] at hh
    simpa only [innerWeight,zero_mul,exp_zero,one_mul,gradVec] using hh
  have hw := Q.displacement_from_gradient hU hi le_rfl Q.d.decay.le hL hz
  have hv := Q.d.inverse_pos
  have hh : ‖y - Q.center m U‖ ≤ Q.d.inverse*(2*Q.d.inverse*L) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => by
      simpa only [innerWeight,zero_mul,exp_zero,one_mul,Real.norm_eq_abs] using hw e
  rw [norm_sub_rev,centerPair,centerPair,norm_vertical]
  exact hh

theorem center_difference (hA : A.Regular) (hB : B.Regular)
    (h : AgreeBelow A B m (n+1)) (i : ℕ) :
    Vanishes n (fun x => Q.centerPair m i x - P.centerPair m i x) := by
  obtain ⟨C,hc,hh⟩ := (Q.energy_gradient_difference P hA hB h i).comp (P.center_order hB m i)
  have hv := Q.d.inverse_pos
  refine ⟨Q.d.inverse*(2*Q.d.inverse*C),by positivity,?_⟩
  filter_upwards [Q.local_displacement P hA hB m i,hh] with x hx hx'
  exact hx.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx' (by positivity)) hv.le).trans_eq (by ring))

theorem center_reference (hA : A.Regular) (m i : ℕ) :
    Vanishes 2 (fun x => Q.centerPair m i x - (reference S k).centerPair m i x) :=
  Q.center_difference _ hA S.quadratic_regular (reference_below A m) i

theorem same_center (hA : A.Regular) (hB : B.Regular)
    (he : Q.cubeEnergy m i =ᶠ[𝓝 0] P.cubeEnergy m i) :
    Q.centerPair m i =ᶠ[𝓝 0] P.centerPair m i := by
  have hh : (fun p => Q.cubeEnergy m i p - P.cubeEnergy m i p) =ᶠ[𝓝 0] fun _ => (0:ℝ) := by
    filter_upwards [he] with p hp
    rw [hp,sub_self]
  filter_upwards [Q.local_displacement P hA hB m i,
    (P.center_order hB m i).tendsto.eventually (hh.fderiv (𝕜 := ℝ))] with x hx hx'
  rw [hx',fderiv_const_apply,norm_zero,mul_zero,mul_zero] at hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

end KS.Tile.ShellChart
