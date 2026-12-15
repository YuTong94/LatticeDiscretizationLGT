import KSRefinement.TrackFaceRemainder
import KSRefinement.TrackChord

/-!
# Strict action gap for the short group-valued solution

Integrate by parts against the entire chord between the paths. The
normal error is quadratic, as is the Taylor error of the magnetic energy.
Only the reference path has a speed bound.
-/
noncomputable section
namespace KS.Microscopic.Path
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

private theorem kinetic_difference (P R : Motion N) :
    kinetic R = kinetic P + (2:ℝ) • pairing P (R-P) + kinetic (R-P) := by
  apply ContinuousMap.ext
  intro t
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,kinetic_at,pairing_at,
    innerSum,at_time,Pi.sub_apply,ContinuousMap.sub_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm (P e t) (R e t)]
  ring

theorem potential_chord (hu : Unit Q) (hh : Unit H) (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128)
    (t : Time) :
    pairing (acceleration s Q P) (H-Q) t + s^2*(spatial Q t - spatial H t) ≤
      (1/8:ℝ)*kinetic (H-Q) t := by
  have hl : spatial Q t - spatial H t - pairing (staple Q) (H-Q) t ≤
      3*kinetic (H-Q) t := by
    rw [spatial_at,spatial_at,pairing_at,kinetic_at]
    exact magnetic_remainder (X := atTime t Q) (Y := atTime t H)
      (fun e => hu e t) (fun e => hh e t)
  have hb : 3*s^2 + 1/64 ≤ 1/8 := by
    have he := pow_le_pow_left₀ (abs_nonneg s) hs 2
    rw [sq_abs] at he
    linarith only [he]
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg s),
    radial_error hu hh hp hs t,mul_le_mul_of_nonneg_right hb (kinetic_nonneg (H-Q) t)]

theorem Critical.chord (h : Critical s Q P) (hh : Unit H) (hr : Moves H R)
    (h₀ : atTime 0 H = atTime 0 Q) (h₁ : atTime 1 H = atTime 1 Q)
    (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128) :
    s^2*(mean (spatial Q) - mean (spatial H)) - mean (pairing P (R-P)) ≤
      (1/8:ℝ)*mean (kinetic (H-Q)) := by
  have hm : Moves (H-Q) (R-P) := fun e => (hr e).sub (h.position e)
  have he := (h.velocity.pair hm).integral 1
  rw [← mean_at,map_add,pairing_at,pairing_at,map_sub,map_sub,h₀,h₁,sub_self,sub_self] at he
  have ht : mean (pairing (acceleration s Q P) (H-Q)) + mean (pairing P (R-P)) = 0 := by
    simpa [innerSum] using he
  have hi := mean_mono
    (f := pairing (acceleration s Q P) (H-Q) + s^2 • (spatial Q - spatial H))
    (g := (1/8:ℝ) • kinetic (H-Q)) (potential_chord h.unit hh hp hs)
  rw [map_add,map_smul,map_smul,map_sub,smul_eq_mul,smul_eq_mul] at hi
  linarith only [ht,hi]

/-- The dimensionless action multiplied by the duration has a global
quadratic gap. The competing path can leave the local coordinate chart. -/
theorem Critical.action_gap (h : Critical s Q P) (hh : Unit H) (hr : Moves H R)
    (h₀ : atTime 0 H = atTime 0 Q) (h₁ : atTime 1 H = atTime 1 Q)
    (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128) :
    principal s Q P + 3/2*mean (kinetic (R-P)) ≤ principal s H R := by
  have hm : Moves (H-Q) (R-P) := fun e => (hr e).sub (h.position e)
  have hk := hm.kinetic_gap (by rw [map_sub,h₀,sub_self])
  have hc := h.chord hh hr h₀ h₁ hp hs
  unfold principal
  rw [kinetic_difference P R,map_add,map_add,map_smul,smul_eq_mul]
  linarith only [hk,hc]

theorem Critical.unique_minimizer (h : Critical s Q P) (hh : Unit H) (hr : Moves H R)
    (h₀ : atTime 0 H = atTime 0 Q) (h₁ : atTime 1 H = atTime 1 Q)
    (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128)
    (he : principal s H R ≤ principal s Q P) : H = Q ∧ R = P := by
  have hm : Moves (H-Q) (R-P) := fun e => (hr e).sub (h.position e)
  have hc := h.action_gap hh hr h₀ h₁ hp hs
  have ht : mean (kinetic (R-P)) ≤ 0 := by linarith only [hc,he]
  have hx : H = Q := by
    apply sub_eq_zero.mp
    funext e
    apply ContinuousMap.ext
    intro t
    have hh' := hm.by_kinetic (by rw [map_sub,h₀,sub_self]) t
    rw [kinetic_at] at hh'
    have hu := single_le_sum (f := fun l => ‖(H-Q) l t‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ e)
    have hz := hu.trans (hh'.trans ht)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _)))
  subst H
  exact ⟨rfl,funext fun e => (hr e).unique (h.position e)⟩

end KS.Microscopic.Path
