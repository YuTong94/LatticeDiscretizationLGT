import KSRefinement.AdjustedTaylor
import KSRefinement.AdjustedFrame

/-!
# A common radius and bounds for the adjusted representative

The constants are independent of the periods and the incoming depth.
The grouped ratio is fixed throughout the statement.
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)

open Smooth Box Real Cover
variable {i : ℕ} {p q : ChartData N T k}
open Torus
variable {a : KernelCost} {s C R G μ : ℝ}

structure AdjustedControl (s C μ : ℝ) : Prop where
  radius : 0 < s
  nonneg : 0 ≤ C
  rate : 0 < μ
  frame : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p : ChartData N T k, ‖p‖ < s →
    lift (fromAngles (Q.adjusted m p)) =
      Axial.gauge (correction S k m p.1) (lift (Q.restoration m (fromAngles p.1) p.2)) ∧
    coarseAngles (N*2^k) (T*2^k) (lift (fromAngles (Q.adjusted m p))) = Q.adjusted m p
  first : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p : ChartData N T k,
    ‖Q.adjustedFirst N T m p‖ ≤ C * ‖p‖
  second : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p q : ChartData N T k,
    ‖Q.adjustedSecond N T m p q‖ ≤ C * ‖p‖ * ‖q‖
  cubic : ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ p : ChartData N T k,
    ‖p‖ < s → ∀ R, 0 ≤ R → Box.Fits N T R →
    ‖Q.adjusted m p - Q.adjustedFirst N T m p - (2:ℝ)⁻¹ • Q.adjustedSecond N T m p p‖ ≤
      C * (exp (-μ*R) + ‖p‖^3)

theorem adjusted_control (hA : A.Regular) (ha : Q.R.Adequate) :
    ∃ s C μ, Q.AdjustedControl s C μ := by
  obtain ⟨s,C,a,ht⟩ := Q.taylor_control hA ha
  have hL := Slab.decayRate_pos S.short.1
  obtain ⟨G,hg⟩ := gauge_control S.short.1 k (half_pos hL).le (half_lt_self hL)
  obtain ⟨B,hb,h₀⟩ := ht.adjusted_cubic hg
  obtain ⟨r,hr,hf⟩ := Q.adjusted_frame hg
  let K := max C G
  let D₁ := ‖fderiv ℝ adjust 0‖ * K
  let D₂ := C + ‖adjustSecond‖ * K^2
  let D₃ := B * max a.size 1
  let D := max (max D₁ D₂) D₃
  have hk : 0 ≤ K := ht.nonneg.trans (le_max_left ..)
  have hd₁ : D₁ ≤ D := (le_max_left ..).trans (le_max_left ..)
  have hd₂ : D₂ ≤ D := (le_max_right ..).trans (le_max_left ..)
  have hd₃ : D₃ ≤ D := le_max_right ..
  have hd : 0 ≤ D := (mul_nonneg (norm_nonneg _) hk).trans hd₁
  refine ⟨min r (min s 1),D,a.rate,lt_min hr (lt_min ht.radius one_pos),hd,a.pos,?_,?_,?_,?_⟩
  · intro N T _ _ m p hp
    exact hf N T m p (hp.le.trans (min_le_left ..))
  · intro N T _ _ m p
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hd (norm_nonneg _))).mpr fun e => ?_
    rw [Q.adjustedFirst_apply]
    apply (norm_le_pi_norm _ _).trans
    apply ((fderiv ℝ adjust 0).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left (ht.firstTriple_le hg m p e.1) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hd₁ (norm_nonneg _)
  · intro N T _ _ m p q
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D*‖p‖*‖q‖)).mpr fun e => ?_
    rw [Q.adjustedSecond_apply]
    apply (norm_add_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd₂ (norm_nonneg _)) (norm_nonneg _))
    have hv := ((norm_le_pi_norm _ e.2).trans (adjustSecond.le_opNorm₂
      (Q.firstTriple N T m e.1 p) (Q.firstTriple N T m e.1 q))).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (ht.firstTriple_le hg m p e.1) (norm_nonneg adjustSecond))
        (ht.firstTriple_le hg m q e.1) (norm_nonneg _) (mul_nonneg (norm_nonneg adjustSecond)
          (mul_nonneg hk (norm_nonneg _))))
    exact (add_le_add ((norm_le_pi_norm _ e).trans (ht.fullSecond_le m p q)) hv).trans_eq
      (by unfold D₂ K; ring)
  intro N T _ _ m p hp R hR hz
  apply (h₀ N T m p (hp.trans_le (min_le_right ..)) R hR hz).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hd₃ (by positivity))
  unfold D₃
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  rw [mul_add (max _ _)]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)
    (le_mul_of_one_le_left (by positivity) (le_max_right ..))

end KS.Tile.ShellChart
