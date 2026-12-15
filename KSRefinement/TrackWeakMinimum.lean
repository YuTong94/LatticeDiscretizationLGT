import KSRefinement.TrackWeakExpansion
import KSRefinement.TrackMinimum

/-!
# Strict least action among finite-energy curves

The continuous position is fixed pointwise. The square-integrable
velocity is determined almost everywhere. The chord estimate for the
magnetic term requires no regularity of the comparison velocity.
-/
noncomputable section
namespace KS.Microscopic.Path.FiniteEnergy
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {v : Velocity N}

def total (s : ℝ) (H : Motion N) (v : Velocity N) :=
  2 * energy v + 4*s^2 * mean (spatial H)

theorem total_continuous (s : ℝ) (Q P : Motion N) :
    total s Q (velocity P) = principal s Q P := by
  rw [total,energy_velocity,principal]

theorem action_gap (h : Critical s Q P) (hh : Unit H) (hv : HasSpeed H v)
    (h₀ : atTime 0 H = atTime 0 Q) (h₁ : atTime 1 H = atTime 1 Q)
    (hp : ‖P‖ ≤ 1/32) (hs : |s| ≤ 1/128) :
    principal s Q P + 3/2 * distance v P ≤ total s H v := by
  have hk : mean (kinetic (H-Q)) ≤ distance v P := by
    simpa using mean_mono (g := flat (distance v P)) (hv.bound h.position h₀)
  have hi := mean_mono
    (f := pairing (acceleration s Q P) (H-Q) + s^2 • (spatial Q - spatial H))
    (g := (1/8:ℝ) • kinetic (H-Q)) (potential_chord h.unit hh hp hs)
  rw [map_add,map_smul,map_smul,map_sub,smul_eq_mul,smul_eq_mul] at hi
  rw [total,hv.expansion h.position h.velocity h₀ h₁,principal]
  linarith only [hk,hi]

theorem HasSpeed.unique (hv : HasSpeed H v) (hm : Moves Q P)
    (h₀ : atTime 0 H = atTime 0 Q) (hd : distance v P ≤ 0) :
    H = Q ∧ ∀ e, v e =ᵐ[dt] extend (P e) := by
  constructor
  · apply sub_eq_zero.mp
    funext e
    apply ContinuousMap.ext
    intro t
    have hi := hv.bound hm h₀ t
    rw [kinetic_at] at hi
    have hh := single_le_sum (f := fun l => ‖(H-Q) l t‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ e)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hh.trans (hi.trans hd)) (sq_nonneg _)))
  intro e
  have h := (hv.finite e).sub (speed_continuous (P e))
  have hz : cost (fun t => v e t - extend (P e) t) = 0 :=
    le_antisymm ((single_le_sum (f := fun l => cost ((v-velocity P) l))
      (fun _ _ => cost_nonneg _) (mem_univ e)).trans hd) (cost_nonneg _)
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun _ => sq_nonneg _) h.square).mp hz
  filter_upwards [ha] with t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))

end KS.Microscopic.Path.FiniteEnergy
