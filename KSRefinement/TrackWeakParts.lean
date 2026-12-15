import KSRefinement.TrackKineticGap

/-!
# Integration by parts against an integrable velocity

Only the test function must have a continuous derivative. Writing an
absolutely continuous path by its integral representative lets us prove
the identity by Fubini on the time triangle.
-/
noncomputable section
namespace KS.Microscopic.Path.FiniteEnergy
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open scoped Classical RealInnerProductSpace
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {s : ℝ} {U V W : Config N}
  {X Y Z : Frame N} {P R Q H : Motion N}

abbrev dt : Measure ℝ := volume.restrict (Ioc 0 1)

variable {f g x : Track Quat} {v : ℝ → Quat}

def Primitive (x : Track Quat) (v : ℝ → Quat) : Prop :=
  ∀ t : Time, (∫ s in Ioc (0:ℝ) t.val, v s) = x t - x 0

theorem of_slope (h : Slope x g) : Primitive x (extend g) := by
  intro t
  rw [← h.integral t,J_apply,intervalIntegral.integral_of_le t.property.1]

theorem primitive_sub {y : Track Quat} {w : ℝ → Quat} (hx : Primitive x v) (hy : Primitive y w)
    (hv : Integrable v dt) (hw : Integrable w dt) :
    Primitive (x-y) (fun t => v t-w t) := by
  intro t
  have hm : Ioc (0:ℝ) t.val ⊆ Ioc 0 1 := Ioc_subset_Ioc_right t.property.2
  rw [integral_sub (IntegrableOn.mono_set hv hm) (IntegrableOn.mono_set hw hm),hx t,hy t,
    ContinuousMap.sub_apply,ContinuousMap.sub_apply]
  abel

theorem int_continuous {E : Type*} [NormedAddCommGroup E] (f : Track E) : Integrable (extend f) dt :=
  ((continuous_extend f).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem mean_integral (a : Track ℝ) : mean a = ∫ t, extend a t ∂dt := by
  rw [mean_at,J_apply,intervalIntegral.integral_of_le (show (0:ℝ) ≤ (1:Time).val from zero_le_one)]
  rfl

theorem after (h : Slope f g) (t : Time) :
    (∫ u in Icc t.val 1, extend g u) = f 1 - f t := by
  have hd := intervalIntegral.integral_add_adjacent_intervals
    ((continuous_extend g).intervalIntegrable 0 t.val (μ := volume))
    ((continuous_extend g).intervalIntegrable t.val 1)
  rw [intervalIntegral.integral_of_le t.property.1,intervalIntegral.integral_of_le t.property.2,
    intervalIntegral.integral_of_le zero_le_one,of_slope h t] at hd
  have hh : (∫ u in Ioc (0:ℝ) 1, extend g u) = f 1 - f 0 := of_slope h 1
  rw [hh] at hd
  rw [integral_Icc_eq_integral_Ioc]
  exact (eq_sub_of_add_eq' hd).trans (by abel)

theorem parts (h : Slope f g) (hv : Integrable v dt) (hx : Primitive x v) (hz : x 0 = 0) :
    (∫ t, ⟪extend g t,extend x t⟫ ∂dt) =
      ∫ s, ⟪f 1 - extend f s,v s⟫ ∂dt := by
  let F (t s : ℝ) := (Iic t).indicator (fun u => ⟪extend g t,v u⟫) s
  have hi : Integrable (Function.uncurry F) (dt.prod dt) := by
    have hp := Integrable.op_fst_snd (op := fun a b : Quat => ⟪a,b⟫)
      (continuous_fst.inner continuous_snd)
      ⟨1,fun a b => by rw [one_mul]; exact norm_inner_le_norm a b⟩ (int_continuous g) hv
    exact hp.indicator (measurableSet_le measurable_snd measurable_fst)
  rw [← integral_congr_ae (f := fun t => ∫ s, F t s ∂dt) (μ := dt)
    (g := fun t => ⟪extend g t,extend x t⟫) ?_,integral_integral_swap hi]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with s hs
    let u : Time := ⟨s,Ioc_subset_Icc_self hs⟩
    have he : (fun t => F t s) = (Ici s).indicator (fun t => ⟪v s,extend g t⟫) := by
      funext t
      unfold F
      by_cases hst : s ≤ t
      · rw [indicator_of_mem (show s ∈ Iic t from hst),
          indicator_of_mem (show t ∈ Ici s from hst),real_inner_comm]
      rw [indicator_of_not_mem (show s ∉ Iic t from hst),
        indicator_of_not_mem (show t ∉ Ici s from hst)]
    have hm : Ioc (0:ℝ) 1 ∩ Ici s = Icc s 1 := by
      ext t
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs.1.trans_le h.1,h.2⟩,h.1⟩⟩
    have hu : IntegrableOn (extend g) (Icc s 1) volume :=
      IntegrableOn.mono_set (int_continuous g)
        (fun _ hh => ⟨hs.1.trans_le hh.1,hh.2⟩)
    rw [he,dt,setIntegral_indicator measurableSet_Ici,hm,integral_inner hu,after h u,
      show extend f s = f u from extend_at f u,real_inner_comm]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with t ht
  let u : Time := ⟨t,Ioc_subset_Icc_self ht⟩
  have hv' : IntegrableOn v (Ioc 0 t) volume := IntegrableOn.mono_set hv (Ioc_subset_Ioc_right ht.2)
  change (∫ s in Ioc (0:ℝ) 1, (Iic t).indicator (fun y => ⟪extend g t,v y⟫) s) = _
  rw [setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,inf_eq_right.mpr ht.2,
    integral_inner hv',hx u,hz,sub_zero,show extend x t = x u from extend_at x u]

end KS.Microscopic.Path.FiniteEnergy
