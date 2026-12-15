import KSRefinement.LinearEquilibrium

/-!
# The tangent of the physical minimum on a finite cubic torus

The direction in the input is sampled at signed representatives.
In the fine coordinates the tangent is the actual three-channel
Gaussian lift, including the endpoint shifts and the fixed trees.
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

open Cube Cover Asymptotics
variable {x : LogField} {ε δ : ℝ}

abbrev CubeCoarse (i : ℕ) := Target (i+1) (i+1) → ℝ

def sampleAngles (i : ℕ) (x : LogField) : CubeCoarse i :=
  fun e => angles x (signedSite e.1.1,e.1.2) e.2

theorem sampleAngles_smul (i : ℕ) (x : LogField) (t : ℝ) :
    sampleAngles i (t • x) = t • sampleAngles i x := rfl

theorem sampleAngles_eq (i : ℕ) (hx : ‖x‖ < logRadius) :
    coarseAngles (i+1) (i+1) (lift (cubeInput i x)) = sampleAngles i x := by
  funext e
  change angle (cubeLinks i x (site e.1.1,e.1.2)) e.2 = _
  rw [cubeLinks_eq,angle_rotate.choose_spec.2 _ ((edgeL_le _ _).trans_lt hx),
    readEdge,project_site]
  rfl

def cubeMinimum (m i : ℕ) (x : LogField) := Q.absoluteMin m (cubeInput i x)

theorem cubeMinimum_zero (hA : A.Regular) (m i : ℕ) : Q.cubeMinimum m i 0 = 0 := by
  obtain ⟨D,s,_,hs,hh⟩ := Q.equilibrium hA
  have he (e) : gap (lift (cubeInput i 0) e) ≤ 0 := by
    simpa only [mul_zero,cubeLinks] using cubeLinks_small i (x := 0) (by simp : ‖(0:LogField)‖ ≤ 0) e
  have hu : Axial.Regular 0 (lift (cubeInput i 0)) := by simpa using chord_regular he
  obtain ⟨_,hw⟩ := hh _ _ m _ le_rfl hs.le hu
  have hz : ‖Q.minFree m (cubeInput i 0)‖ ≤ 0 := by simpa using hw.size
  exact norm_le_zero_iff.mp ((absolute_size he hz).trans_eq (mul_zero _))

def tangentMinimum (c : ℝ) (k m i : ℕ) (x : LogField) :=
  gaussLift (2^m) k c (sampleAngles i x)

theorem minimum_derivative (hA : A.Regular) (m i : ℕ) (x : LogField) :
    HasDerivAt (fun t : ℝ => Q.cubeMinimum m i (t • x))
      (tangentMinimum S.c k m i x) 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε he
  let L := 1+3*‖x‖
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨s,hs,hh⟩ := Q.linear_equilibrium hA (div_pos he hl)
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 0) := by
    simpa only [id_eq,zero_smul] using ((show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).smul
      (tendsto_const_nhds (x := x)))
  filter_upwards [ht.norm.eventually (gt_mem_nhds (by simpa using logRadius_pos)),
    Metric.ball_mem_nhds (0:ℝ) (div_pos hs hl)] with t hx hδ
  simp only [zero_add,zero_smul,Q.cubeMinimum_zero hA,sub_zero]
  by_cases h : t = 0
  · simp [h,Q.cubeMinimum_zero hA]
  have h₁ := norm_pos_iff.mpr h
  have h₂ : L*‖t‖ ≤ s := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hl).mp (mem_ball_zero_iff.mp hδ)).le
  have hb (e) : gap (lift (cubeInput i (t • x)) e) ≤ L*‖t‖ := by
    refine (cubeLinks_small i (le_refl ‖t • x‖) e).trans ?_
    rw [norm_smul]
    unfold L
    nlinarith only [h₁]
  have hg := hh _ (mul_pos hl h₁) h₂ _ _ m _ hb
  rw [sampleAngles_eq _ hx,sampleAngles_smul,gaussLift_smul S.short,
    ← mul_assoc,div_mul_cancel₀ _ hl.ne'] at hg
  exact hg

end KS.Tile.ShellChart
