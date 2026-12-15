import KSRefinement.SpinVariation

/-!
# The classical quadratic form in a periodic pure gauge

The full array of retained coefficients need not be gauge invariant.
At zero coupling, the nonprincipal terms have a cubic remainder in
every frame, and the quadratic density is gauge invariant.
-/
noncomputable section
namespace KS.Flat
open Axial Block Filter Topology Decay Trial Finset Grid
open scoped Classical Matrix

variable {N T k : ℕ} [NeZero N] [NeZero T] {S : Schedule} {g : Frame}

theorem rotated_trial (hg : Grid.Period N T g) (A : Interaction S) (m : ℕ)
    (x : Source N T k → ℝ) :
    freeEnergy A m 0 (Axial.gauge g 1) (spin (fineFrame N T k g) x) =
      polynomial S.μ 0 (spacetimeGauge
        (Grid.restrict (N*2^k) (T*2^k) (g ∘ Cover.cell (2^k))) (state x)) (A.atRatio m) := by
  rw [split_polynomial,lift_gauge,extend_restrict (fine_period hg k),lift_state,
    freeEnergy,Function.comp_apply,background_spin hg]
  rfl

theorem total_power_gauge (S : Schedule) (m : ℕ) (U : SpaceTime N T) (G : Frames N T) :
    SlabTime.totalPower (2^m) S.c (spacetimeGauge G U) = SlabTime.totalPower (2^m) S.c U := by
  simp only [SlabTime.totalPower,lift_gauge,SlabTime.colorPower_gauge S.short
    (by positivity : 0 < (2:ℕ)^m)]

theorem rotated_bound (A : Interaction S) (hA : A.Regular) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ k m : ℕ, ∀ {g},
      Grid.Period N T g → ∀ x : Source N T k → ℝ, ‖x‖ < logRadius → 12*‖x‖ ≤ 1 →
        |freeEnergy A m 0 (Axial.gauge g 1) (spin (fineFrame N T k g) x) -
          gaussian N T k (2^m) S.c x| ≤ C * sites N T k * ‖x‖^3 := by
  obtain ⟨B,hb,hv⟩ := A.initial hA
  let P := totalPrice S.positive B
  let D := rootCost S.short.1
  have hp : 0 ≤ P := totalPrice_nonneg S.positive hb.le
  have hd : 0 ≤ D := rootCost_nonneg _
  refine ⟨2592*P+3*D,by positivity,?_⟩
  intro N T _ _ k m g hg x hx hu
  let G := Grid.restrict (N*2^k) (T*2^k) (g ∘ Cover.cell (2^k))
  have hr : Axial.Regular (12*‖x‖) (Grid.lift (spacetimeGauge G (state x))) := by
    rw [lift_gauge,lift_state]
    exact (nonlinear_regular x).gauge _
  have he := remainder_closed S.positive le_rfl (by positivity) hu hr (hv m)
  rw [principal_power,total_power_gauge S,W_gauge] at he
  rw [rotated_trial hg]
  have hq := mul_le_mul_of_nonneg_left (cost_state x) (by positivity : 0 ≤ P*(12*‖x‖))
  have hh := cubic_power S.short (by positivity : 0 < 2^m) hx
  refine (abs_sub_le _ (SlabTime.totalPower (2^m) S.c (state x)) _).trans
    ((add_le_add (he.trans hq) hh).trans_eq ?_)
  unfold sites D
  ring

theorem rotated_hessian (A : Interaction S) (hA : A.Regular) (m : ℕ) (hg : Grid.Period N T g)
    (x : Source N T k → ℝ) :
    quad (hessian (freeEnergy A m 0 (Axial.gauge g 1)) 0) (spin (fineFrame N T k g) x) =
      quad (hessian (freeEnergy A m 0 1) 0) x := by
  let L := spin (fineFrame N T k g)
  have hf := freeEnergy_smooth A hA m 2 (t := 0) (by simp) (Axial.gauge g 1)
    (z := (0 : Source N T k → ℝ)) (by norm_num)
  have hd : ContDiffAt ℝ 2 (freeEnergy A m 0 (Axial.gauge g 1) ∘ L) 0 :=
    ContDiffAt.comp 0 (by rwa [map_zero]) L.contDiff.contDiffAt
  rw [← quad_linear _ L hf,freeEnergy_one,(classical_hessian A hA N T k m).2.2]
  obtain ⟨C,_,h⟩ := rotated_bound A hA
  refine congrArg (fun H => quad H x) (hessian_of_cubic (C := C * sites N T k)
    hd (gaussian_quadratic S.short (by positivity : 0 < 2^m)) ?_).2.2
  have hn : Tendsto (fun v : Source N T k → ℝ => ‖v‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (continuous_norm.tendsto (0 : Source N T k → ℝ))
  filter_upwards [hn.eventually (gt_mem_nhds logRadius_pos),
    hn.eventually (gt_mem_nhds (show (0:ℝ) < 1/12 by norm_num))] with v hv hv'
  exact h N T k m hg v hv (by linarith only [hv'])

end KS.Flat
