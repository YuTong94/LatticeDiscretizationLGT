import KSRefinement.RestoredAngles

/-!
# Inverting the output logarithms uniformly in the rectangular periods
-/
noncomputable section
namespace KS.Tile.ShellChart
open KS.Flat KS.Axial KS.Grid Decay Filter Topology Trial Block Cube Wilson
open scoped Classical NNReal
set_option synthInstance.maxSize 2048
variable {S : Schedule} {A : Interaction S} {N T k m : ℕ} [NeZero N] [NeZero T]
  {U W : SpaceTime N T} {x : Source N T k → ℝ} {g : Frame} (Q : ShellChart A k)


open Smooth Box Real
open Cover
variable {i : ℕ} {p q : ChartData N T k}

theorem uniform_free_small {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      Axial.Regular s (lift U) → ∀ v : Source N T k → ℝ, ‖v‖ ≤ s → ‖Q.free m U v‖ < r := by
  obtain ⟨a,ha,h⟩ := small_multiple (2*Q.d.C*(1+originCost k)) hr
  let δ := min a (min Q.d.c Q.d.a)
  have hd : 0 < δ := lt_min ha (lt_min Q.d.tolerance Q.d.radius)
  obtain ⟨b,hb,hc⟩ := Q.center_small (half_pos hd)
  obtain ⟨t,ht,ht'⟩ := small_multiple (2*Q.d.inverse) (half_pos hd)
  let s := min (min δ b) (min t (Q.P.u/2))
  have hs : 0 < s := lt_min (lt_min hd hb) (lt_min ht (half_pos Q.P.cutoff))
  refine ⟨s,hs,?_⟩
  intro N T _ _ m U hu v hv
  letI := fineMetric N T k
  have hx := Q.center_valid m hd.le (show δ ≤ Q.d.c from (min_le_right ..).trans
    (min_le_left ..)) (hu.weaken ((min_le_left ..).trans (min_le_left ..)))
  have hm := hc _ _ m U (hu.weaken ((min_le_left ..).trans (min_le_right ..)))
  have hw : ‖Q.shiftInput m U v‖ < δ/2 := by
    have hh := hx.2.inverse_size Q.d.window ((trimBox_strict Q.P.cutoff v).trans Q.P.top.room)
    apply hh.trans_lt
    rw [trimBox_inside Q.P.cutoff (hv.trans ((min_le_right ..).trans (min_le_right ..)))]
    exact ht' _ (norm_nonneg _) (hv.trans ((min_le_right ..).trans (min_le_left ..)))
  have hy : ‖Q.input m U v‖ ≤ δ := by
    rw [input_shift]
    exact (norm_add_le ..).trans ((add_lt_add hm hw).le.trans_eq (add_halves _))
  have hi : ‖Q.input m U v‖ ≤ 2*Q.d.a := by
    have hl : δ ≤ Q.d.a := (min_le_right ..).trans (min_le_right ..)
    linarith
  refine (hx.1.solve (Q.input m U v) hi).size.trans_lt
    (lt_of_le_of_lt ?_ (h δ hd.le (min_le_left ..)))
  calc
    _ ≤ 2*Q.d.C*(δ+originCost k*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hy _) (mul_nonneg zero_le_two Q.d.bound.le)
    _ = _ := by ring

theorem restoration_small :
    ∃ s : ℝ, 0 < s ∧ s < Chart.width/4 ∧
    ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      (∀ e, gap (lift U e) ≤ s) → ∀ v : Source N T k → ℝ, ‖v‖ ≤ s →
      ∀ e, gap (lift (Q.restoration m U v) e) < Chart.width/4 := by
  have hw := Chart.width_pos
  obtain ⟨a,ha,h⟩ := Q.uniform_free_small (show 0 < Chart.width/24 by positivity)
  let s := min (a/4) (Chart.width/24)
  have hs : 0 < s := by unfold s; positivity
  have ht : s ≤ a/4 := min_le_left ..
  have hh : s ≤ Chart.width/24 := min_le_right ..
  refine ⟨s,hs,by linarith,?_⟩
  intro N T _ _ m U hu v hv e
  have hx := h N T m U ((chord_regular hu).weaken (by linarith)) v (hv.trans (by linarith))
  rw [Q.restoration_background]
  exact (background_gap hu (Q.free m U v) e).trans_lt (by linarith)

theorem restoration_inverse :
    ∃ s : ℝ, 0 < s ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ U : SpaceTime N T,
      (∀ e, gap (lift U e) ≤ s) → ∀ v : Source N T k → ℝ, ‖v‖ ≤ s →
      fromAngles (fullAngles N T k (Q.finiteAngles m (coarseAngles N T (lift U),v))) =
        Q.restoration m U v := by
  obtain ⟨s,hs,ht,h⟩ := Q.restoration_small
  refine ⟨s,hs,?_⟩
  intro N T _ _ m U hu v hv
  rw [← Q.restoration_angles]
  simp only [fromAngles_read (fun e => (hu e).trans_lt ht)]
  exact fromAngles_read (h N T m U hu v hv)

end KS.Tile.ShellChart
