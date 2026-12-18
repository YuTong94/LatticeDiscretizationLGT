import KSRefinement.RealTime.Slice
import KSRefinement.RealTime.TimeStep

/-!
# Comparing two heat-evolved fine slices

The two fine-scale tails are estimated separately by the original Gaussian
cut theorem. Between their retained parts only the deterministic time walk
is needed. No independence between slices or conditioning of the Gaussian
estimates on a successful history is used.
-/
noncomputable section
namespace KS.Tile.Route
open Flat Axial KS.Grid Trial Cover Real Reconstruction ShellChart
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N T n i j l k s : ℕ} [NeZero N] [NeZero T] {R : Route N T n k}
  {S : Block.Schedule} {A : Block.Interaction S} {hA : A.Regular} {ρ : ℝ}
open Box MeasureTheory Spatial Finset
variable {x : R.Inputs} {w : R.Fields} {C D B F : ℝ}
  {h : Kernels hA k ρ} {I : Type} [Fintype I]
open SpatialHeat (heat)

theorem Controlled.time_retained (hw : R.Controlled hA ρ D C w x) (h : Kernels hA k ρ)
    (hx : x ∉ R.overflow) (hC : 0 ≤ C) (hi : i ≤ j) (hj : j ≤ l) (hl : l ≤ R.J)
    (hs : s ≤ R.meshRatio i j) (a : Fin 2) (d : Fin 3) {t : ℝ} (ht : 0 ≤ t) :
    ‖heat (R.width i) t ((R.timeComponent i s a d).pick (R.propagate S i l (w l))) -
      heat (R.width i) t ((R.component i a d).pick (R.propagate S i l (w l)))‖ ≤
      R.retainedError h D C j l := by
  have hg := retained_time S n (R.span hj hl).1 (R.span hi (hj.trans hl)).1 hs (w l) a d ht
  refine hg.trans ?_
  change retainedCost S * ‖w l‖ * R.side l * R.spacing j ≤ _
  have hp := R.spacing_pos l
  have hq := R.spacing_pos j
  have hc := retainedCost_nonneg S
  have hr := R.side_pos l
  have hsize := hw.size h hx hC hl
  refine le_trans (b := retainedCost S * (R.historySize h D C *
    R.spacing l ^ (-(101/200):ℝ)) * R.side l * R.spacing j) (by gcongr) ?_
  apply le_of_eq
  have he : R.spacing l ^ (-(301/200):ℝ) =
      R.spacing l ^ (-(101/200):ℝ) * R.side l := by
    rw [show -(301/200:ℝ) = -(101/200)-1 by norm_num,Real.rpow_sub_one hp.ne',
      div_eq_mul_inv,spacing,inv_inv]
  rw [retainedError,he]
  ring

def TimeMatch (R : Route N T n k) (i j s : ℕ) (a : Fin 2) (d : Fin 3) (w : R.Fields) (B : ℝ) :=
  ‖heat (R.width i) (R.matchTime j) ((R.timeComponent i s a d).pick (w i)) -
    R.spatialHeat i a d w (R.matchTime j)‖ ≤ B * R.spacing j^(149/1000:ℝ)

theorem Controlled.time_match (hw : R.Controlled hA ρ D C w x) (h : Kernels hA k ρ)
    (hx : x ∉ R.overflow) (hC : 0 ≤ C) (hi : i ≤ j) (hc : R.CutLevel j l)
    (hs : s ≤ R.meshRatio i j) (a : Fin 2) (d : Fin 3)
    (ha : (R.timeComponent i s a d).Cut h R.order C l w)
    (hb : (R.component i a d).Cut h R.order C l w) :
    R.TimeMatch i j s a d w (R.matchFactor h R.order D C) := by
  let t := R.matchTime j
  let F := fun e : R.Readout i => heat (R.width i) t (e.pick (R.propagate S i l (w l)))
  have ht := R.matchTime_mem j
  have h₁ := (ha t ht).trans (hc.cut_bound h R.order hC (R.match_length i j))
  have h₂ : ‖F (R.timeComponent i s a d) - F (R.component i a d)‖ ≤
      retainedCost S * R.historySize h D C * R.spacing j^(149/1000:ℝ) := by
    refine (hw.time_retained h hx hC hi hc.lower hc.upper hs a d ht.1).trans ?_
    rw [retainedError,mul_assoc (retainedCost S * R.historySize h D C)]
    exact mul_le_mul_of_nonneg_left hc.decay_retained
      (mul_nonneg (retainedCost_nonneg _) (hw.initial_size h hC))
  have h₃ : ‖F (R.component i a d) - R.spatialHeat i a d w t‖ ≤
      R.cutFactor h R.order C * R.spacing j^(149/1000:ℝ) := by
    rw [norm_sub_rev]
    exact (hb t ht).trans (hc.cut_bound h R.order hC (R.match_length i j))
  rw [TimeMatch,matchFactor,add_mul,add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)) h₃)

theorem time_match_uniform (h : Kernels hA k ρ)
    (hc : ∀ m, ColorInvariant S.μ (A.atRatio m))
    (hi : i ≤ j) (hj : j ≤ R.J) (hs : s ≤ R.meshRatio i j)
    (hy : 3*R.final ≤ level N (R.L j).i)
    (hz : Reconstruction.threshold (18*T/N) (1/2) 1 ≤ R.final)
    (hD : 0 ≤ D) (hC : 0 ≤ C) :
    WithFailure R.joint (121 * rare 1 R.final) (fun x => ∀ w : R.Fields,
      R.Controlled hA ρ D C w x → ∀ a d,
        R.TimeMatch i j s a d w (h.matchCap D C * R.amplitude)) := by
  obtain ⟨l,hl⟩ := cut_of_level hj hy
  have he (z : Fin 2 × Fin 3) :=
    (physical_cut_uniform h hc (R.timeComponent i s z.1 z.2)
      (hi.trans hl.lower) hl.upper R.order_min D hC).and
    (physical_cut_uniform h hc (R.component i z.1 z.2)
      (hi.trans hl.lower) hl.upper R.order_min D hC)
  have ho : WithFailure R.joint (rare 1 R.final) (fun x => x ∉ R.overflow) :=
    ⟨R.overflow,R.measurable_overflow,overflow_tail hz,fun _ hx => hx⟩
  refine (((WithFailure.all he).and ho).weaken ?_).imp ?_
  · rw [show Fintype.card (Fin 2 × Fin 3) = 6 by decide,Nat.cast_ofNat]
    linarith only [R.order_tail]
  rintro x ⟨hx,ho'⟩ w hw a d
  obtain ⟨ha,hb⟩ := hx (a,d)
  exact (hw.time_match h ho' hC hi hl hs a d (ha _ hw) (hb _ hw)).trans
    (mul_le_mul_of_nonneg_right (R.matchFactor_bound h hD hC)
      (rpow_nonneg (R.spacing_pos _).le _))

end KS.Tile.Route
