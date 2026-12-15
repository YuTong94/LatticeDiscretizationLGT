import KSRefinement.TrackWeakParts

/-!
# Finite kinetic energy on one quaternion link

Use the integral representative of a path. A velocity is a function on
the interval with integrable squared norm. Replacing it on a null set
has no effect on any primitive or action.
-/
noncomputable section
namespace KS.Microscopic.Path.FiniteEnergy
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

variable {f g x : Track Quat} {v w : ℝ → Quat}

structure Speed (v : ℝ → Quat) : Prop where
  int : Integrable v dt
  square : Integrable (fun s => ‖v s‖^2) dt

def cost (v : ℝ → Quat) := ∫ s, ‖v s‖^2 ∂dt

theorem speed_continuous (f : Track Quat) : Speed (extend f) := by
  let a : Track ℝ := ⟨fun u => ‖f u‖^2,f.continuous.norm.pow 2⟩
  exact ⟨int_continuous f,int_continuous a⟩

theorem cost_nonneg (v : ℝ → Quat) : 0 ≤ cost v :=
  integral_nonneg fun _ => sq_nonneg _

theorem Speed.sub (hv : Speed v) (hw : Speed w) : Speed (fun t => v t - w t) := by
  refine ⟨hv.int.sub hw.int,((hv.square.add'' hw.square).const_mul 2).mono'
    ((hv.int.sub hw.int).aestronglyMeasurable.norm.pow 2) ?_⟩
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (v t) (w t)) 2,
    sq_nonneg (‖v t‖-‖w t‖)]

theorem Speed.pair (hv : Speed v) (hw : Speed w) :
    Integrable (fun t => ⟪v t,w t⟫) dt := by
  refine (hv.square.add'' hw.square).mono' (hv.int.1.inner hw.int.1) (ae_of_all _ fun t => ?_)
  exact (norm_inner_le_norm (v t) (w t)).trans (by
    nlinarith only [sq_nonneg (‖v t‖-‖w t‖),sq_nonneg ‖v t‖,sq_nonneg ‖w t‖])

theorem Speed.shift (hv : Speed v) (hw : Speed w) :
    cost v = cost w + 2*(∫ t, ⟪w t,v t-w t⟫ ∂dt) + cost (fun t => v t-w t) := by
  have hp := hw.pair (hv.sub hw)
  unfold cost
  rw [← integral_const_mul,← integral_add hw.square (hp.const_mul 2),
    ← integral_add (hw.square.add'' (hp.const_mul 2)) (hv.sub hw).square]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [Pi.add_apply,norm_sub_sq_real,inner_sub_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm (w t) (v t)]
  ring

theorem Primitive.bound (h : Primitive x v) (hv : Speed v) (hz : x 0 = 0) (t : Time) :
    ‖x t‖^2 ≤ cost v := by
  let I := Ioc (0:ℝ) t.val
  have hi : I ⊆ Ioc 0 1 := Ioc_subset_Ioc_right t.property.2
  have hl := IntegrableOn.mono_set hv.int hi
  have hq := IntegrableOn.mono_set hv.square hi
  have hk : IntegrableOn (fun _ => ‖x t‖^2) I volume :=
    integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  have hp : (∫ u in I, 2 * ⟪x t,v u⟫) ≤
      (∫ u in I, ‖x t‖^2 + ‖v u‖^2) := by
    refine integral_mono ((hl.const_inner (𝕜 := ℝ) (x t)).const_mul 2) (hk.add hq) ?_
    intro u
    dsimp only
    nlinarith only [real_inner_le_norm (x t) (v u),sq_nonneg (‖x t‖-‖v u‖)]
  have he : volume.real I = t.val := by
    rw [Measure.real_def,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal t.property.1]
  have hh : (∫ u in I, ‖v u‖^2) ≤ cost v :=
    setIntegral_mono_set hv.square (ae_of_all _ fun _ => sq_nonneg _) hi.eventuallyLE
  rw [integral_const_mul,integral_inner hl,h t,hz,sub_zero,real_inner_self_eq_norm_sq,
    integral_add hk hq,setIntegral_const,he,smul_eq_mul] at hp
  linarith only [hh,hp,mul_le_of_le_one_left (sq_nonneg ‖x t‖) t.property.2]

end KS.Microscopic.Path.FiniteEnergy
