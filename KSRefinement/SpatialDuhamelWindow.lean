import KSRefinement.SpatialForcingBounds
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# A Duhamel estimate from pointwise derivative errors

Only a bound on the forcing is required. Its heat-transported
version is the derivative of a continuous path on the open interval,
so measurability does not require a continuous selection.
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
open Real
variable {K τ : ℝ}

theorem reverse_rate {v : Data N} (t : ℝ) (h : HasDerivAt Y (Δ N (Y u) + v) u) :
    HasDerivAt (fun r => P N (t-r) (Y r)) (P N (t-u) v) u := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hd := (heat_reverse N t u).clm_apply (hasDerivAt_pi.mp h i)
  rw [Pi.add_apply,ContinuousLinearMap.neg_apply,ContinuousLinearMap.mul_apply,map_add] at hd
  change HasDerivAt _ (-(heat N (t-u) (laplace N (Y u i))) +
    (heat N (t-u) (laplace N (Y u i)) + heat N (t-u) (v i))) _ at hd
  rw [neg_add_cancel_left] at hd
  exact hd

theorem duhamel_window (ht : 0 < t) (ht' : t ≤ 1) (ha : step a)
    (hc : ContinuousOn Y (Icc 0 t)) (hA : 0 ≤ A)
    (hd : ∀ u ∈ Ioo 0 t, ∃ v, HasDerivAt Y (Δ N (Y u) + v) u ∧
      ‖v‖ ≤ A*u^(-(1/2):ℝ)) :
    para a t (Y t) ≤ 4*‖Y 0‖ + 50*A*t^(1/2:ℝ) := by
  let q := fun u => deriv Y u - Δ N (Y u)
  have hq (u : ℝ) (hu : u ∈ Ioo 0 t) :
      HasDerivAt Y (Δ N (Y u) + q u) u ∧ ‖q u‖ ≤ A*u^(-(1/2):ℝ) := by
    obtain ⟨v,hv,he⟩ := hd u hu
    rw [show q u = v by rw [show q u = deriv Y u - Δ N (Y u) from rfl,hv.deriv,add_sub_cancel_left]]
    exact ⟨hv,he⟩
  let L := fun u => P N (t-u) (Y u)
  have hr (u : ℝ) (hu : u ∈ Ioo 0 t) : HasDerivAt L (P N (t-u) (q u)) u :=
    reverse_rate _ (hq u hu).1
  have hm : AEStronglyMeasurable (fun u => P N (t-u) (q u)) (volume.restrict (Ioo 0 t)) :=
    (aestronglyMeasurable_deriv L _).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => (hr u hu).deriv)
  have hi : IntervalIntegrable (fun u => P N (t-u) (q u)) volume 0 t := by
    have hj : IntervalIntegrable (fun u : ℝ => A*u^(-(1/2):ℝ)) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2))).const_mul A
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hj ⊢
    exact Integrable.mono' hj hm ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      (P_contract (sub_nonneg.mpr hu.2.le) _).trans (hq u hu).2)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le (P_reverse hc t) hr hi
  rw [sub_self,P_zero,sub_zero] at he
  have hb := Flow.duhamel_bound (P_contraction N) (heatDerivative ha) (by norm_num)
    ht ht' hA (by norm_num : (-1:ℝ) < -(1/2)) le_rfl hm (fun _ hu => (hq _ hu).2)
  rw [show Y t = P N t (Y 0) + Flow.picard (P N) q t from sub_eq_iff_eq_add'.mp he.symm]
  refine (para_add _ ht.le _ _).trans (add_le_add (para_heat ht ht' ha _) (hb.trans_eq ?_))
  rw [show -(1/2:ℝ)+1=1/2 by norm_num]
  ring

theorem duhamel_restart (ht : d < t) (ht' : t-d ≤ 1) (ha : step a)
    (hc : ContinuousOn Y (Icc d t)) (hA : 0 ≤ A)
    (hd : ∀ u ∈ Ioo d t, ∃ v, HasDerivWithinAt Y (Δ N (Y u) + v) (Icc d t) u ∧
      ‖v‖ ≤ A*(u-d)^(-(1/2):ℝ)) :
    para a (t-d) (Y t) ≤ 4*‖Y d‖ + 50*A*(t-d)^(1/2:ℝ) := by
  have hh := duhamel_window (Y := fun u => Y (u+d)) (sub_pos.mpr ht) ht' ha
    (hc.comp (continuousOn_id.add continuousOn_const) (restart_maps d t)) hA
  simp only [sub_add_cancel,zero_add] at hh
  apply hh
  intro u hu
  have hv : u+d ∈ Ioo d t := ⟨lt_add_of_pos_left _ hu.1,lt_sub_iff_add_lt.mp hu.2⟩
  obtain ⟨v,hd',hb⟩ := hd _ hv
  rw [add_sub_cancel_right] at hb
  refine ⟨v,?_,hb⟩
  simpa only [one_smul] using
    (hd'.hasDerivAt (Icc_mem_nhds hv.1 hv.2)).scomp u ((hasDerivAt_id' u).add_const d)

end KS.SpatialFlow
