import KSRefinement.PinnedOscillator

/-!
# Spatial Laplacian and real periodic test functions

The magnetic flux on the full slab solves a pinned equation with
the positive spatial Laplacian. We move this Laplacian to a scalar
test function by periodic changes of variable.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site step Field)
open Grid (Point project project_add project_site)
open Fiber (Dir)
open Block (scaledCurl)
open Finset

variable {N T M : ℕ} {X : Type} {c : ℝ} {B : Field} {u : Signals}

def axisLap [AddCommGroup X] (i : Dir) (w : Site → X) (x : Site) :=
  (w x - w (step x i)) - (w (back x i) - w x)

def lap [AddCommGroup X] (w : Site → X) (x : Site) := axisLap 1 w x + axisLap 2 w x

theorem curl_correction (c : ℝ) (W : Flux) (x : Site) :
    curl (correction c W) x = c^2 • pin (lap W x) := by
  simp only [curl,correction,adjoint,back_step,← smul_sub,← pin_sub]
  unfold lap axisLap
  congr 2
  abel

def FluxEquation (c : ℝ) (w : Site → ℝ) (W : Flux) :=
  ∀ x, W x = chord (w x) (w (step x 0)) + c^2 • J (pin (lap W x))

theorem SlabLaw.flux_equation (h : SlabLaw M c B u) :
    FluxEquation c (scaledCurl M B 1 2) (asFlux u) := by
  intro x
  have he := congrFun h.flux_diff x
  rw [h.electric,add_sub_cancel_left,integrate,curl_correction,map_smul,Pi.sub_apply,
    end_field] at he
  exact (eq_add_of_sub_eq' he.symm)

variable [NeZero N] [NeZero T]

def testSum (N T : ℕ) [NeZero N] [NeZero T] [AddCommGroup X] [Module ℝ X]
    (q : Site → ℝ) (w : Site → X) :=
  ∑ z : Point N T, q (Grid.site z) • w (Grid.site z)

variable [AddCommGroup X] [Module ℝ X] {q : Site → ℝ} {w : Site → X}

theorem test_forward (hq : Recurrent N T q) (hw : Recurrent N T w) (i : Dir) :
    testSum N T q (fun x => w (step x i)) = testSum N T (fun x => q (back x i)) w := by
  let f := fun x => q (back x i) • w x
  have hf : Recurrent N T f :=
    fun _ _ he => congrArg₂ (· • ·) (hq.backward i he) (hw he)
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (project N T (Pi.single i 1)))
    (fun z => f (Grid.site z)))
  apply sum_congr rfl
  intro z _
  have he : project N T (step (Grid.site z) i) =
      project N T (Grid.site (z + project N T (Pi.single i 1))) := by
    rw [step,project_add,project_site,project_site]
  exact (show _ = f (step (Grid.site z) i) by simp [f]).trans (hf he)

theorem test_backward (hq : Recurrent N T q) (hw : Recurrent N T w) (i : Dir) :
    testSum N T q (fun x => w (back x i)) = testSum N T (fun x => q (step x i)) w := by
  simpa only [back_step,step_back] using
    (test_forward (hq.forward i) (hw.backward i) i).symm

theorem test_axis (hq : Recurrent N T q) (hw : Recurrent N T w) (i : Dir) :
    testSum N T q (axisLap i w) = testSum N T (axisLap i q) w := by
  have h₁ := test_forward hq hw i
  have h₂ := test_backward hq hw i
  unfold testSum at *
  simp only [axisLap,smul_sub,sub_smul,sum_sub_distrib,h₁,h₂]
  abel

theorem test_lap (hq : Recurrent N T q) (hw : Recurrent N T w) :
    testSum N T q (lap w) = testSum N T (lap q) w := by
  have h₁ := test_axis hq hw 1
  have h₂ := test_axis hq hw 2
  unfold testSum at *
  simp only [lap,smul_add,add_smul,sum_add_distrib,h₁,h₂]

theorem test_lap_eigen {r : ℝ} (hq : Recurrent N T q) (hw : Recurrent N T w)
    (hr : ∀ x, lap q x = r*q x) :
    testSum N T q (lap w) = r • testSum N T q w := by
  rw [test_lap hq hw]
  simp only [testSum,hr,mul_smul,smul_sum]

end KS.SlabTime
