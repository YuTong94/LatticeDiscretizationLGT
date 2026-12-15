import KSRefinement.FluxProjection

/-!
# The periodic magnetic multiplier of the assigned density

This identifies the time integral in the endpoint formula with the
magnetic weight of the Fourier Hessian. Real eigenfunctions suffice
for the two symmetric spatial and temporal differences.
-/
noncomputable section
namespace KS.SlabTime
open Cover (Site step Field)
open Block (scaledCurl)
open Finset

variable {N T M : ℕ} [NeZero N] [NeZero T] {q w : Site → ℝ} {W : Flux} {c r u : ℝ}

theorem test_mean (q : Site → ℝ) (W : Flux) :
    testSum N T q (fun x => mean (W x)) = mean (testSum N T q W) := by
  simp only [testSum,mean,map_sum,map_smul,ContinuousMap.sum_apply,ContinuousMap.smul_apply]

theorem test_right (q : Site → ℝ) (W : Flux) :
    testSum N T q (fun x => rightMoment (W x)) = rightMoment (testSum N T q W) := by
  have hh : testSum N T q (fun x => J (W x)) = J (testSum N T q W) := by
    simp only [testSum,map_sum,map_smul]
  simp_rw [rightMoment_eq]
  rw [← hh,← test_mean,← test_mean]
  simp only [testSum,smul_sub,sum_sub_distrib]

theorem test_moment (q : Site → ℝ) (W : Flux) :
    testSum N T q (moment W) = mean (testSum N T q W) - rightMoment (testSum N T q W) +
      rightMoment (testSum N T q (fun x => W (back x 0))) := by
  rw [← test_mean,← test_right,← test_right]
  simp only [testSum,moment,smul_sub,smul_add,sum_add_distrib,sum_sub_distrib]

theorem test_temporal (hq : Recurrent N T q) (hw : Recurrent N T w)
    (ht : ∀ x, q (step x 0) + q (back x 0) = 2*(1-u)*q x) :
    testSum N T q (fun x => w (step x 0)) + testSum N T q (fun x => w (back x 0)) =
      2*(1-u)*testSum N T q w := by
  rw [test_forward hq hw,test_backward hq hw,add_comm]
  simp only [testSum,smul_eq_mul,← sum_add_distrib,← add_mul,ht,mul_sum,mul_assoc]

theorem FluxEquation.magnetic (hc : Short c) (h : FluxEquation c w W)
    (hW : Recurrent N T W) (hw : Recurrent N T w)
    (hq : Recurrent N T q) (hr : 0 ≤ r) (hr' : r ≤ 8)
    (hs : ∀ x, lap q x = r*q x)
    (ht : ∀ x, q (step x 0) + q (back x 0) = 2*(1-u)*q x) :
    c * testSum N T q (moment W) = Slab.magnetic c r u * testSum N T q w := by
  rw [test_moment]
  exact pinned_magnetic hc hr hr' (h.pinned hW hq hs) (h.pinned_prev hW hw hq hs)
    (test_temporal hq hw ht)

theorem signal_magnetic [NeZero M] (hc : Short c) {A : Field}
    (ha : Flat.Periodic N T A) (hq : Recurrent (N*M) (T*M) q)
    (hr : 0 ≤ r) (hr' : r ≤ 8) (hs : ∀ x, lap q x = r*q x)
    (ht : ∀ x, q (step x 0) + q (back x 0) = 2*(1-u)*q x) :
    c * testSum (N*M) (T*M) q (moment (asFlux (signal M c A))) =
      Slab.magnetic c r u * testSum (N*M) (T*M) q (scaledCurl M (Slab.extend M c A) 1 2) := by
  have hM := NeZero.pos M
  exact (signal_law hc hM ha.bounded).flux_equation.magnetic hc
    (fun _ _ he => congrFun (signal_periodic hc hM ha he) 0)
    (recurrent_curl M (extend_periodic hM c ha) 1 2) hq hr hr' hs ht

end KS.SlabTime
