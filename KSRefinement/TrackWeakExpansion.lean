import KSRefinement.TrackWeakSpeed

/-!
# The kinetic identity with a finite-energy competitor

Each cross term becomes the pairing of the classical acceleration
with the chord. The endpoints of that chord vanish.
-/
noncomputable section
namespace KS.Microscopic.Path.FiniteEnergy
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {x f p g : Track Quat} {v : ℝ → Quat}

theorem dot_cost (f : Track Quat) : mean (dot f f) = cost (extend f) := by
  rw [mean_integral,cost]
  apply integral_congr_ae
  exact ae_of_all _ fun t => real_inner_self_eq_norm_sq (extend f t)

theorem parts_zero (h : Slope p g) (hv : Speed v) (hx : Primitive x v)
    (h₀ : x 0 = 0) (h₁ : x 1 = 0) :
    mean (dot g x) = -(∫ s, ⟪extend p s,v s⟫ ∂dt) := by
  rw [mean_integral]
  change (∫ t, ⟪extend g t,extend x t⟫ ∂dt) = _
  have hh : (∫ t, v t ∂dt) = 0 := (hx 1).trans (by rw [h₀,h₁,sub_self])
  rw [parts h hv.int hx h₀]
  have hi : Integrable (fun s => ⟪p 1,v s⟫) dt := hv.int.const_inner _
  simp_rw [inner_sub_left]
  rw [integral_sub hi ((speed_continuous p).pair hv),integral_inner hv.int,hh,inner_zero_right,
    zero_sub]

theorem expand (hf : Slope f p) (hp : Slope p g) (hv : Speed v) (hx : Primitive x v)
    (h₀ : x 0 = f 0) (h₁ : x 1 = f 1) :
    cost v = mean (dot p p) - 2 * mean (dot g (x-f)) + cost (fun t => v t - extend p t) := by
  have ha := speed_continuous p
  have he := parts_zero hp (hv.sub ha) (primitive_sub hx (of_slope hf) hv.int ha.int)
    (by rw [ContinuousMap.sub_apply,h₀,sub_self]) (by rw [ContinuousMap.sub_apply,h₁,sub_self])
  rw [he,dot_cost,hv.shift ha]
  ring

abbrev Velocity (N : ℕ) [NeZero N] := Link N → ℝ → Quat
variable {v : Velocity N}

def energy (v : Velocity N) := ∑ e, cost (v e)
def velocity (P : Motion N) : Velocity N := fun e => extend (P e)
def distance (v : Velocity N) (P : Motion N) := energy (v-velocity P)

structure HasSpeed (H : Motion N) (v : Velocity N) : Prop where
  finite : ∀ e, Speed (v e)
  path : ∀ e, Primitive (H e) (v e)

theorem of_moves (h : Moves Q P) : HasSpeed Q (velocity P) :=
  ⟨fun _ => speed_continuous _,fun e => of_slope (h e)⟩

theorem energy_velocity (P : Motion N) : energy (velocity P) = mean (kinetic P) := by
  rw [kinetic,pairing,map_sum]
  exact sum_congr rfl fun e _ => (dot_cost _).symm

theorem distance_nonneg (v : Velocity N) (P : Motion N) : 0 ≤ distance v P :=
  sum_nonneg fun _ _ => cost_nonneg _

theorem HasSpeed.bound (h : HasSpeed H v) (hm : Moves Q P)
    (h₀ : atTime 0 H = atTime 0 Q) (t : Time) :
    kinetic (H-Q) t ≤ distance v P := by
  rw [kinetic_at]
  apply sum_le_sum
  intro e _
  have hp := speed_continuous (P e)
  have he := primitive_sub (h.path e) (of_slope (hm e)) (h.finite e).int hp.int
  exact he.bound ((h.finite e).sub hp) (by
    rw [ContinuousMap.sub_apply]; exact sub_eq_zero.mpr (congrFun h₀ e)) t

theorem HasSpeed.expansion (h : HasSpeed H v) (hm : Moves Q P) (hp : Moves P R)
    (h₀ : atTime 0 H = atTime 0 Q) (h₁ : atTime 1 H = atTime 1 Q) :
    energy v = mean (kinetic P) - 2*mean (pairing R (H-Q)) + distance v P := by
  rw [kinetic,pairing,pairing,map_sum,map_sum,mul_sum,← sum_sub_distrib,
    distance,energy,energy,← sum_add_distrib]
  exact sum_congr rfl fun e _ => expand (hm e) (hp e) (h.finite e) (h.path e)
    (congrFun h₀ e) (congrFun h₁ e)

end KS.Microscopic.Path.FiniteEnergy
