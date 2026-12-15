import KSRefinement.SpatialMode

/-!
# Projecting the magnetic flux onto spatial eigenfunctions

The shift by one time slice preserves the spatial eigenvalue. The two
neighboring pinned equations consequently have the same denominator.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site step)
open Grid (Point)
open Finset

variable {N T : ℕ} [NeZero N] [NeZero T] {q w : Site → ℝ} {W : Flux} {c r : ℝ}

theorem test_constant (q w : Site → ℝ) :
    testSum N T q (fun x => constant (w x)) = constant (testSum N T q w) := by
  ext t
  simp [testSum,ContinuousMap.sum_apply]

theorem test_chord (q w v : Site → ℝ) :
    testSum N T q (fun x => chord (w x) (v x)) =
      chord (testSum N T q w) (testSum N T q v) := by
  have hd : testSum N T q (fun x => v x - w x) = testSum N T q v - testSum N T q w := by
    simp only [testSum,smul_sub,sum_sub_distrib]
  rw [chord,← hd,← test_constant,← test_constant]
  simp only [testSum,chord,map_sum,map_smul,smul_add,sum_add_distrib]

theorem test_pin (c : ℝ) (q : Site → ℝ) (W : Flux) :
    testSum N T q (fun x => c^2 • J (pin (W x))) =
      c^2 • J (pin (testSum N T q W)) := by
  change testSum N T q (fun x => c^2 • J (pinL (W x))) =
    c^2 • J (pinL (testSum N T q W))
  simp only [testSum,map_sum,map_smul,smul_sum]
  exact sum_congr rfl fun _ _ => smul_comm ..

theorem FluxEquation.pinned (h : FluxEquation c w W) (hW : Recurrent N T W)
    (hq : Recurrent N T q) (hr : ∀ x, lap q x = r*q x) :
    PinnedMode (c^2*r) (testSum N T q w) (testSum N T q (fun x => w (step x 0)))
      (testSum N T q W) := by
  unfold PinnedMode
  trans testSum N T q (fun x => chord (w x) (w (step x 0))) +
    testSum N T q (fun x => c^2 • J (pin (lap W x)))
  · rw [testSum,testSum,testSum,← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    rw [← smul_add,← h]
  rw [test_chord q w (fun x => w (step x 0)),test_pin,
    test_lap_eigen hq hW hr,pin_smul,map_smul,mul_smul]

theorem lap_forward (q : Site → ℝ) (x : Site) :
    lap (fun y => q (step y 0)) x = lap q (step x 0) := by
  have he (i : Fiber.Dir) : step (step x i) 0 = step (step x 0) i := add_right_comm ..
  have hb (i : Fiber.Dir) : step (back x i) 0 = back (step x 0) i := by
    unfold step back
    abel
  simp only [lap,axisLap,he,hb]

theorem FluxEquation.pinned_prev (h : FluxEquation c w W)
    (hW : Recurrent N T W) (hw : Recurrent N T w)
    (hq : Recurrent N T q) (hr : ∀ x, lap q x = r*q x) :
    PinnedMode (c^2*r) (testSum N T q (fun x => w (back x 0))) (testSum N T q w)
      (testSum N T q (fun x => W (back x 0))) := by
  rw [test_backward hq hw,test_backward hq hW]
  have he : ∀ x, lap (fun y => q (step y 0)) x = r*q (step x 0) :=
    fun x => (lap_forward q x).trans (hr _)
  have hp := h.pinned hW (hq.forward 0) he
  rw [test_forward (hq.forward 0) hw] at hp
  simpa only [step_back] using hp

end KS.SlabTime
