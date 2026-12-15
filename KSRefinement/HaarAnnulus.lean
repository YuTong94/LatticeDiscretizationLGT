import KSRefinement.HaarCone

/-!
# The two factors in a small polar box

A four-dimensional shell contributes 2π² times the integral of r³.
The angular factor is the integral of the local Haar density.
-/
noncomputable section
namespace KS.Cube.Polar
open Wilson Axial Hamiltonian MeasureTheory Set Metric
open scoped Classical ENNReal
set_option synthInstance.maxSize 2048

local instance annulusMeasurable : MeasurableSpace Q := borel Q
local instance annulusBorel : BorelSpace Q := ⟨rfl⟩

open Real

variable {d ρ a b : ℝ}

theorem subbox (h : LinkBox d) (hr : 0 < ρ) (hle : ρ ≤ d) : LinkBox ρ :=
  ⟨hr,fun _ hx => h.inverse _ (hx.trans_le hle),by linarith only [hle,h.small],
    fun _ hx => h.lower _ (hx.trans_le hle),fun _ hx => h.upper _ (hx.trans_le hle)⟩

theorem angular_mass (h : LinkBox d) (hle : ρ ≤ d) :
    linkHaar.real (patch ρ) = ∫ x in ball 0 ρ, haarJac d x := by
  have hp : patch ρ ⊆ patch d := fun _ hx => ⟨hx.1,hx.2.trans_le hle⟩
  have he : rotate ⁻¹' patch ρ ∩ ball 0 d = ball 0 ρ := by
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_ball_zero_iff]
    refine ⟨fun hx => ?_,fun hx => ?_⟩
    · have hh := hx.1.2
      rwa [h.inverse _ hx.2] at hh
    have hu := hx.trans_le hle
    exact ⟨⟨(h.mem_patch hu).1,by rwa [h.inverse _ hu]⟩,hu⟩
  have ha := (open_patch ρ).measurableSet
  have hk := h.local_measure ha
  rw [inter_eq_self_of_subset_left hp,linkMeasure,
    withDensity_apply _ (continuous_rotate.measurable ha),
    Measure.restrict_restrict (continuous_rotate.measurable ha),he] at hk
  rw [Measure.real_def,← hk,integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_ball
      (fun _ hx => (h.jac_pos ((mem_ball_zero_iff.mp hx).trans_le hle)).le))
    (haarJac_smooth d 0).continuous.aestronglyMeasurable]

theorem four_ball (ha : 0 < a) :
    volume.real (closedBall (0 : Q) a) = a^4 * (π^2/2) := by
  have hd : Module.finrank ℝ Q = 2 * 2 :=
    Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans (by simp)
  rw [Measure.real_def,InnerProductSpace.volume_closedBall_of_dim_even hd,hd,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal (by positivity)]
  norm_num [Nat.factorial]

theorem shell_mass (ha : 0 < a) (hab : a ≤ b) :
    volume.real (shell (Ioc a b)) = ∫ r in Ioc a b, 2*π^2*r^3 := by
  have he : shell (Ioc a b) = closedBall (0:Q) b \ closedBall 0 a := by
    ext x
    simp [shell,mem_closedBall_zero_iff,and_comm]
  have hh : (volume : Measure Q) (closedBall 0 a) ≤ volume (closedBall (0:Q) b) :=
    measure_mono (closedBall_subset_closedBall hab)
  rw [he,Measure.real_def,measure_diff (closedBall_subset_closedBall hab) measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne,ENNReal.toReal_sub_of_le hh measure_closedBall_lt_top.ne]
  change volume.real (closedBall (0:Q) b) - volume.real (closedBall (0:Q) a) = _
  rw [four_ball (ha.trans_le hab),four_ball ha,integral_const_mul,
    ← intervalIntegral.integral_of_le hab,integral_pow]
  norm_num
  ring

end KS.Cube.Polar
