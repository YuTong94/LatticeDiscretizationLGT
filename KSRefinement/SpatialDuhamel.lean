import KSRefinement.SpatialSlope

/-!
# Duhamel's formula on arbitrary finite intervals

All equations are for physical lattice fields. The variation of
constants formula restarts the heat clock at the left endpoint.
-/
noncomputable section
namespace KS.SpatialFlow
open SpatialHeat
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N M m : ℕ} [NeZero N] [NeZero M] {u v t A B E : ℝ}
open Wilson Finset
variable {f g : Data N} {a : Vertex N} {L C : ℝ}
open Set MeasureTheory
variable {Y Z q w : ℝ → Data N} {s : Set ℝ} {d r : ℝ}

structure Forced (Y q : ℝ → Data N) (s : Set ℝ) : Prop where
  forcing : ContinuousOn q s
  ode : ∀ u ∈ s, HasDerivWithinAt Y (Δ N (Y u) + q u) s u

theorem Forced.continuous (h : Forced Y q s) : ContinuousOn Y s :=
  fun _ hu => (h.ode _ hu).continuousWithinAt

theorem Forced.mono (h : Forced Y q s) {s' : Set ℝ} (hh : s' ⊆ s) : Forced Y q s' :=
  ⟨h.forcing.mono hh,fun _ hu => (h.ode _ (hh hu)).mono hh⟩

theorem Forced.sub (h : Forced Y q s) (k : Forced Z w s) : Forced (Y-Z) (q-w) s := by
  refine ⟨h.forcing.sub k.forcing, fun u hu => ?_⟩
  rw [Pi.sub_apply,Pi.sub_apply,map_sub,← add_sub_add_comm]
  exact (h.ode _ hu).sub (k.ode _ hu)

theorem restart_maps (d t : ℝ) : MapsTo (fun u => u+d) (Icc 0 (t-d)) (Icc d t) :=
  fun _ hu => ⟨le_add_of_nonneg_left hu.1,le_sub_iff_add_le.mp hu.2⟩

theorem Forced.restart (h : Forced Y q (Icc d t)) :
    Forced (fun u => Y (u+d)) (fun u => q (u+d)) (Icc 0 (t-d)) := by
  have hs := restart_maps d t
  refine ⟨h.forcing.comp (continuousOn_id.add continuousOn_const) hs,fun u hu => ?_⟩
  have hd := ((hasDerivAt_id' u).add_const d).hasDerivWithinAt (s := Icc 0 (t-d))
  simpa only [one_smul] using (h.ode _ (hs hu)).scomp u hd hs

theorem P_reverse (hc : ContinuousOn Y s) (t : ℝ) :
    ContinuousOn (fun u => P N (t-u) (Y u)) s := by
  have h : Continuous (heat N) :=
    continuous_iff_continuousAt.mpr fun t => (heat_deriv N t).continuousAt
  exact continuousOn_pi.mpr fun i =>
    ((h.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      ((continuous_apply i).comp_continuousOn hc))

theorem conv_integrable (h : ContinuousOn q (Icc 0 t)) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u => P N (t-u) (q u)) volume 0 t :=
  (P_reverse h _).intervalIntegrable_of_Icc ht

theorem conv_measurable (h : ContinuousOn q (Icc 0 t)) :
    AEStronglyMeasurable (fun u => P N (t-u) (q u)) (volume.restrict (Ioo 0 t)) :=
  ((P_reverse h _).mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo

theorem picard_sub (hq : ContinuousOn q (Icc 0 t)) (hw : ContinuousOn w (Icc 0 t)) (ht : 0 ≤ t) :
    Flow.picard (P N) (q-w) t = Flow.picard (P N) q t - Flow.picard (P N) w t := by
  simp only [Flow.picard,Pi.sub_apply,map_sub]
  exact intervalIntegral.integral_sub (conv_integrable hq ht) (conv_integrable hw ht)

theorem Forced.reverse (h : Forced Y q s) (t : ℝ) (hu : u ∈ s) :
    HasDerivWithinAt (fun v => P N (t-v) (Y v)) (P N (t-u) (q u)) s u := by
  refine hasDerivWithinAt_pi.mpr fun i => ?_
  have he := hasDerivWithinAt_pi.mp (h.ode u hu) i
  have hd := (heat_reverse N t u).hasDerivWithinAt.clm_apply he
  rw [Pi.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,map_add] at hd
  change HasDerivWithinAt _ (-(heat N (t-u) (laplace N (Y u i))) +
    (heat N (t-u) (laplace N (Y u i)) + heat N (t-u) (q u i))) _ _ at hd
  rw [neg_add_cancel_left] at hd
  exact hd

theorem Forced.picard (h : Forced Y q (Icc 0 t)) (ht : 0 ≤ t) :
    Y t - P N t (Y 0) = Flow.picard (P N) q t := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (P_reverse h.continuous t)
    (fun u hu => (h.reverse t (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2))
    (conv_integrable h.forcing ht)
  rw [sub_self,P_zero,sub_zero] at hh
  exact hh.symm

theorem Forced.duhamel (h : Forced Y q (Icc d t)) (ht : d ≤ t) :
    Y t = P N (t-d) (Y d) + Flow.picard (P N) (fun u => q (u+d)) (t-d) := by
  have hh := h.restart.picard (sub_nonneg.mpr ht)
  rw [sub_add_cancel,zero_add] at hh
  exact sub_eq_iff_eq_add'.mp hh

theorem P_contraction (N : ℕ) [NeZero N] : Flow.HeatContraction (P N) :=
  fun hv _ f => P_contract hv.le f

end KS.SpatialFlow
