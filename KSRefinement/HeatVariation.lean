import KSRefinement.HeatCollar

/-!
# Differentiation along the interacting semigroup

Only differentiation on positive time intervals is used. The time
dependent input may diverge in the uniform norm as time goes to zero.
-/
noncomputable section
namespace KS.Hamiltonian.Poly
open Wilson Energy Real MeasureTheory Function Filter Topology Finset
open scoped Classical
set_option synthInstance.maxSize 2048

variable {N : ℕ} [NeZero N] {G a t s r : ℝ} {hG : 0 < G}
namespace Family
variable (B : Family N hG a) (P : Family N hG 0)

open Set

theorem joint_limit {ι : Type*} {l : Filter ι} {x : ι → ℝ} {f : ι → CF N} {F : CF N}
    (hx : Tendsto x l (𝓝[Ici 0] t)) (ht : 0 ≤ t) (hf : Tendsto f l (𝓝 F)) (U : Config N) :
    Tendsto (fun i => B.S (x i) (f i) U) l (𝓝 (B.S t F U)) := by
  have hh := (B.continuous_eval F U t ht).tendsto.comp hx
  rw [tendsto_iff_dist_tendsto_zero] at hh hf ⊢
  have hs := hf.add hh
  rw [zero_add] at hs
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hs
  filter_upwards [hx.eventually self_mem_nhdsWithin] with i hi
  exact (dist_triangle _ (B.S (x i) F U) _).trans
    (add_le_add (B.point_dist_le hi _ _ _) le_rfl)

theorem moving_derivative {f : ℝ → CF N} {d v : CF N} (ht : s < t)
    (hd : HasDerivAt f d s) (hv : Graph G a (f s) v) (U : Config N) :
    HasDerivAt (fun r => B.S (t-r) (f r) U) (B.S (t-s) (d+v) U) s := by
  have hp := sub_pos.mpr ht
  have ht' : Tendsto (fun r => t-r) (𝓝[≠] s) (𝓝[Ici 0] (t-s)) := by
    rw [nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hp)]
    exact (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
  have hg : HasDerivAt (fun r => B.S (t-r) (f s) U) (B.S (t-s) v U) s := by
    have hh := (B.derivative hv U hp).scomp s ((hasDerivAt_id' s).const_sub t)
    simpa only [comp_def,neg_one_smul,neg_neg] using hh
  rw [hasDerivAt_iff_tendsto_slope] at hd hg ⊢
  have hh := (B.joint_limit ht' hp.le hd U).add hg
  rw [map_add,ContinuousMap.add_apply]
  refine hh.congr' (Eventually.of_forall fun r => ?_)
  have hm (x : ℝ) (y : CF N) : B.S (t-r) (x • y) = x • B.S (t-r) y :=
    map_smul ((B.S (t-r)).restrictScalars ℝ) x y
  simp only [slope_def_module,hm,map_sub,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    smul_sub,sub_add_sub_cancel]

theorem moving_real {f : ℝ → CF N} {d v : CF N} (ht : s < t)
    (hd : HasDerivAt f d s) (hv : Graph G a (f s) v) (U : Config N) :
    HasDerivAt (fun r => (B.S (t-r) (f r) U).re)
      (∫ W, B.k (t-s) U W * ((d W).re + (v W).re) ∂spatialHaar N) s := by
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (B.moving_derivative ht hd hv U)
  change HasDerivAt _ (B.S (t-s) (d+v) U).re _ at hh
  rw [B.action_real (sub_pos.mpr ht)] at hh
  exact hh

end Family
end KS.Hamiltonian.Poly
