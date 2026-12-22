import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9. Heat smoothing of the quadratic Picard integral

The heat operators are bounded linear operators on a real Banach space. In the
application this is the finite array of link logarithms with the supremum norm.
The input `q u` represents the actual lattice quadratic stencil on the linear
trajectory. Its heat bound is an assumption, namely the second line of (H1).
The proof works with a single integrable majorant, also when half of the heat
time has been reserved for one derivative.
-/

noncomputable section

open MeasureTheory Set

namespace KS.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The quadratic estimate in (H1) with the factor `M²` removed. -/
def gain (u v : ℝ) : ℝ :=
  u ^ (-103 / 100 : ℝ) * min 1 ((u / v) ^ (1 / 5 : ℝ)) + u ^ (-82 / 100 : ℝ)

private lemma comparePower {s x p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) (hs : 0 < s) (hx : 0 < x) (h : s ≤ 4 * x) :
    x ^ (-p) ≤ 4 * s ^ (-p) := by
  have h4 : (4 : ℝ) ^ p ≤ 4 := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
        hp)
  calc
    _ = (4 : ℝ) ^ p * (4 * x) ^ (-p) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), add_neg_cancel,
        Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul h4 (Real.rpow_le_rpow_of_nonpos hs h (neg_nonpos.mpr hp0))
      (by positivity) (by norm_num)

/-- Both the full and half remaining heat time give the integrable exponent
`-0.83`. One may take `s = t + w` and `v = s - u` or `v = (s - u)/2`. -/
theorem gain_le {s u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hus : u ≤ s) (hs : s ≤ 1) (h : s ≤ 2 * (u + v)) :
    gain u v ≤ 5 * s ^ (-(1 / 5) : ℝ) * u ^ (-83 / 100 : ℝ) := by
  have hsp := hu.trans_le hus
  have hmain : u ^ (-103 / 100 : ℝ) * min 1 ((u / v) ^ (1 / 5 : ℝ)) ≤
      u ^ (-83 / 100 : ℝ) * (4 * s ^ (-(1 / 5) : ℝ)) := by
    rcases le_total v u with hle | hle
    · calc
        _ ≤ u ^ (-103 / 100 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = u ^ (-83 / 100 : ℝ) * u ^ (-(1 / 5) : ℝ) := by
          rw [mul_one, ← Real.rpow_add hu]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (comparePower (by norm_num) (by norm_num : (1 / 5 : ℝ) ≤ 1) hsp hu (by linarith)) (by positivity)
    · calc
        _ ≤ u ^ (-103 / 100 : ℝ) * (u / v) ^ (1 / 5 : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = u ^ (-83 / 100 : ℝ) * v ^ (-(1 / 5) : ℝ) := by
          rw [Real.div_rpow hu.le hv.le, Real.rpow_neg hv.le,
            div_eq_mul_inv (u ^ (1 / 5 : ℝ)), ← mul_assoc, ← Real.rpow_add hu]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (comparePower (by norm_num) (by norm_num : (1 / 5 : ℝ) ≤ 1) hsp hv (by linarith)) (by positivity)
  have hrem : u ^ (-82 / 100 : ℝ) ≤ u ^ (-83 / 100 : ℝ) * s ^ (-(1 / 5) : ℝ) := by
    apply le_trans (Real.rpow_le_rpow_of_exponent_ge hu (hus.trans hs)
      (by norm_num : (-83 / 100 : ℝ) ≤ -82 / 100))
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hsp hs (by norm_num))
  unfold gain
  exact (add_le_add hmain hrem).trans_eq (by ring)

/-- The second Picard term, with no post-smoothing. -/
def picard (P : ℝ → E →L[ℝ] E) (q : ℝ → E) (t : ℝ) : E :=
  ∫ u in (0 : ℝ)..t, P (t - u) (q u)

/-- The semigroup law and the quadratic part of (H1) on the required time range. -/
structure QuadraticData (P : ℝ → E →L[ℝ] E) (q : ℝ → E) (M : ℝ) : Prop where
  zero : ∀ x, P 0 x = x
  add : ∀ {v w : ℝ}, 0 ≤ v → 0 ≤ w → ∀ x, P v (P w x) = P (v + w) x
  bound : ∀ {u v : ℝ}, 0 < u → u ≤ 1 → 0 < v → v ≤ 1 →
    ‖P v (q u)‖ ≤ M ^ 2 * gain u v
  measurable : ∀ {t : ℝ}, 0 < t → t ≤ 1 →
    AEStronglyMeasurable (fun u => P (t - u) (q u)) (volume.restrict (Ioo 0 t))

private lemma powerInt {t a : ℝ} (ha : -1 < a) :
    (∫ u in (0 : ℝ)..t, u ^ a) = t ^ (a + 1) / (a + 1) := by
  rw [integral_rpow (Or.inl ha), Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]

/-- Integrating a possibly singular power majorant on the open interval leaves
both endpoints free. The integrand itself can be vector valued. -/
theorem integral_le_power {f : ℝ → E} {A a t : ℝ} (ht : 0 < t) (ha : -1 < a)
    (h : ∀ u ∈ Ioo 0 t, ‖f u‖ ≤ A * u ^ a) :
    ‖∫ u in (0 : ℝ)..t, f u‖ ≤ A * (t ^ (a + 1) / (a + 1)) := by
  have hi : IntervalIntegrable (fun u => A * u ^ a) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' ha).const_mul A
  rw [← powerInt ha, ← intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
  apply MeasureTheory.norm_integral_le_of_norm_le
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp hi)
  exact (ae_restrict_mem measurableSet_Ioo).mono h

variable {P : ℝ → E →L[ℝ] E} {q : ℝ → E} {M t w : ℝ}

theorem QuadraticData.pointwise (d : QuadraticData P q M) {s u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hv1 : v ≤ 1)
    (hus : u ≤ s) (hs : s ≤ 1) (h : s ≤ 2 * (u + v)) :
    ‖P v (q u)‖ ≤ 5 * M ^ 2 * s ^ (-(1 / 5) : ℝ) * u ^ (-83 / 100 : ℝ) := by
  apply (d.bound hu (hus.trans hs) hv hv1).trans
  exact (mul_le_mul_of_nonneg_left (gain_le hu hv hus hs h) (sq_nonneg M)).trans_eq (by ring)

/-- In particular the formula for `picard` is an actual Bochner integral. -/
theorem QuadraticData.integrable (d : QuadraticData P q M) (ht : 0 < t) (ht1 : t ≤ 1) :
    IntervalIntegrable (fun u => P (t - u) (q u)) volume 0 t := by
  have hi : IntervalIntegrable (fun u =>
      5 * M ^ 2 * t ^ (-(1 / 5) : ℝ) * u ^ (-83 / 100 : ℝ)) volume 0 t :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -83 / 100)).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hi ⊢
  apply Integrable.mono' hi (d.measurable ht ht1)
  refine (ae_restrict_mem measurableSet_Ioo).mono ?_
  intro u hu
  exact d.pointwise hu.1 (sub_pos.mpr hu.2) (by linarith [hu.1]) hu.2.le ht1 (by linarith)

variable [CompleteSpace E]

/-- A single estimate gives both the size in (H5) at `w = 0` and the smoothed
size in (H8) at `w > 0`, without any logarithmic loss. -/
theorem QuadraticData.picard_bound (d : QuadraticData P q M)
    (ht : 0 < t) (hw : 0 ≤ w) (hs : t + w ≤ 1) :
    ‖P w (picard P q t)‖ ≤
      5 * M ^ 2 * (t + w) ^ (-(1 / 5) : ℝ) * (t ^ (17 / 100 : ℝ) / (17 / 100)) := by
  unfold picard
  rw [← (P w).intervalIntegral_comp_comm (d.integrable ht (by linarith))]
  have hexp : (17 / 100 : ℝ) = -83 / 100 + 1 := by norm_num
  rw [hexp]
  apply integral_le_power ht (by norm_num : (-1 : ℝ) < -83 / 100)
  intro u hu
  rw [d.add hw (sub_pos.mpr hu.2).le]
  exact d.pointwise hu.1 (by linarith [hu.2]) (by linarith [hu.1])
    (by linarith [hu.2]) hs (by linarith)

/-- The unsmoothed estimate for the field in (H5). -/
theorem QuadraticData.H5 (d : QuadraticData P q M) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖picard P q t‖ ≤ 500 / 17 * M ^ 2 * t ^ (-3 / 100 : ℝ) := by
  have h := d.picard_bound ht le_rfl (by simpa using ht1 : t + 0 ≤ 1)
  rw [d.zero, add_zero] at h
  apply h.trans_eq
  rw [show (-3 / 100 : ℝ) = -(1 / 5) + 17 / 100 by norm_num, Real.rpow_add ht]
  ring

/-- The two regimes of (H8), absorbing the less singular contribution into
the first term because the sum of the times is at most one. -/
theorem QuadraticData.H8 (d : QuadraticData P q M)
    (ht : 0 < t) (hw : 0 < w) (hs : t + w ≤ 1) :
    ‖P w (picard P q t)‖ ≤ 500 / 17 * M ^ 2 * t ^ (-3 / 100 : ℝ) *
      min 1 ((t / w) ^ (1 / 5 : ℝ)) := by
  have h := d.picard_bound ht hw.le hs
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 500 / 17 * M ^ 2 * t ^ (-3 / 100 : ℝ))]
  apply le_min
  · have hp := Real.rpow_le_rpow_of_nonpos ht (le_add_of_nonneg_right hw.le)
      (by norm_num : (-(1 / 5) : ℝ) ≤ 0)
    apply h.trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 5 * M ^ 2))
      (by positivity : 0 ≤ t ^ (17 / 100 : ℝ) / (17 / 100))).trans_eq
    rw [show (-3 / 100 : ℝ) = -(1 / 5) + 17 / 100 by norm_num, Real.rpow_add ht]
    ring
  · have hp := Real.rpow_le_rpow_of_nonpos hw (le_add_of_nonneg_left ht.le)
      (by norm_num : (-(1 / 5) : ℝ) ≤ 0)
    apply h.trans
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 5 * M ^ 2))
      (by positivity : 0 ≤ t ^ (17 / 100 : ℝ) / (17 / 100))).trans_eq
    rw [show (17 / 100 : ℝ) = -3 / 100 + 1 / 5 by norm_num, Real.rpow_add ht,
      Real.div_rpow ht.le hw.le, Real.rpow_neg hw.le]
    ring

/-- The two endpoint singularities of the gradient integral can be estimated
using only powers. The condition on `a` holds for the Picard estimate,
the cubic error, and both singularities used for stability. -/
theorem kernel_le {u s a : ℝ} (hu : 0 < u) (hus : u < s) (ha : a ≤ -(1 / 2)) :
    ((s - u) / 2) ^ (-(1 / 2) : ℝ) * u ^ a ≤
      4 * s ^ (-(1 / 2) : ℝ) * (u ^ a + (s - u) ^ a) := by
  have hs := hu.trans hus
  have hv := sub_pos.mpr hus
  rcases le_total u (s - u) with h | h
  · exact mul_le_mul
      (comparePower (by norm_num) (by norm_num) hs (by positivity) (by linarith))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  · have hswap : ((s - u) / 2) ^ (-(1 / 2) : ℝ) * u ^ a =
        ((u / 2) ^ (-(1 / 2) : ℝ) * (s - u) ^ (-(1 / 2) : ℝ)) *
          u ^ (a + 1 / 2) := by
      have hc : u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hu, neg_add_cancel, Real.rpow_zero]
      rw [Real.div_rpow hv.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.div_rpow hu.le (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_add hu]
      calc
        _ = ((s - u) ^ (-(1 / 2) : ℝ) / (2 : ℝ) ^ (-(1 / 2) : ℝ)) * u ^ a *
            (u ^ (-(1 / 2) : ℝ) * u ^ (1 / 2 : ℝ)) := by rw [hc, mul_one]
        _ = _ := by ring
    rw [hswap]
    calc
      _ ≤ ((u / 2) ^ (-(1 / 2) : ℝ) * (s - u) ^ (-(1 / 2) : ℝ)) *
          (s - u) ^ (a + 1 / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hv h (by linarith))
          (by positivity)
      _ = (u / 2) ^ (-(1 / 2) : ℝ) * (s - u) ^ a := by
        rw [mul_assoc, ← Real.rpow_add hv, show (-(1 / 2) : ℝ) + (a + 1 / 2) = a by ring]
      _ ≤ _ := mul_le_mul
        (comparePower (by norm_num) (by norm_num) hs (by positivity) (by linarith))
        (le_add_of_nonneg_left (by positivity)) (by positivity) (by positivity)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against a single heat derivative. The elapsed time `s` can
exceed `t`, as in a final heat smoothing of the field at time `t`. -/
theorem weighted_integral_le {f : ℝ → F} {s A a : ℝ} (ht : 0 < t) (hts : t ≤ s)
    (hA : 0 ≤ A) (ha : -1 < a) (ha' : a ≤ -(1 / 2))
    (h : ∀ u ∈ Ioo 0 t, ‖f u‖ ≤ A * ((s - u) / 2) ^ (-(1 / 2) : ℝ) * u ^ a) :
    s ^ (1 / 2 : ℝ) * ‖∫ u in (0 : ℝ)..t, f u‖ ≤
      8 * A * (t ^ (a + 1) / (a + 1)) := by
  have hs := ht.trans_le hts
  let C := A * (4 * s ^ (-(1 / 2) : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have hmaj : ∀ u ∈ Ioo 0 t, ‖f u‖ ≤ C * (u ^ a + (t - u) ^ a) := by
    intro u hu
    refine (h u hu).trans ?_
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (kernel_le hu.1 (hu.2.trans_le hts) ha') hA).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hu.2) (sub_le_sub_right hts u)
        (by linarith))) hC
  have hi : IntervalIntegrable (fun u => u ^ a) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hj : IntervalIntegrable (fun u => (t - u) ^ a) volume 0 t := by
    simpa only [sub_zero, sub_self] using (hi.comp_sub_left t).symm
  have hnorm : ‖∫ u in (0 : ℝ)..t, f u‖ ≤ ∫ u in (0 : ℝ)..t, C * (u ^ a + (t - u) ^ a) := by
    simp only [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo]
    apply MeasureTheory.norm_integral_le_of_norm_le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp ((hi.add hj).const_mul C))
    exact (ae_restrict_mem measurableSet_Ioo).mono hmaj
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_sub_left (fun u => u ^ a) t, sub_self, sub_zero,
    powerInt ha] at hnorm
  apply (mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hs.le (1 / 2))).trans_eq
  have hc : s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  unfold C
  calc
    _ = 8 * A * (t ^ (a + 1) / (a + 1)) *
        (s ^ (1 / 2 : ℝ) * s ^ (-(1 / 2) : ℝ)) := by ring
    _ = _ := by rw [hc, mul_one]

/-- The one-derivative hypothesis from (H4), with the weaker but integrable
time singularity. `D` can collect all first differences. -/
def HeatDerivative (P : ℝ → E →L[ℝ] E) (D : E →L[ℝ] F) (K : ℝ) : Prop :=
  ∀ {v : ℝ}, 0 < v → v ≤ 1 → ∀ x,
    ‖D (P v x)‖ ≤ K * v ^ (-(1 / 2) : ℝ) * ‖x‖

variable [CompleteSpace F] {D : E →L[ℝ] F} {K : ℝ}

/-- Derivative forms of (H5) and (H8). The weight here is the square root
of the *total* heat time, which dominates the square root of the final
smoothing time alone. -/
theorem QuadraticData.picard_gradient (d : QuadraticData P q M)
    (hD : HeatDerivative P D K) (hK : 0 ≤ K)
    (ht : 0 < t) (hw : 0 ≤ w) (hs : t + w ≤ 1) :
    (t + w) ^ (1 / 2 : ℝ) * ‖D (P w (picard P q t))‖ ≤
      8 * (K * (5 * M ^ 2 * (t + w) ^ (-(1 / 5) : ℝ))) *
      (t ^ (17 / 100 : ℝ) / (17 / 100)) := by
  have hi := d.integrable ht (by linarith)
  change (t + w) ^ (1 / 2 : ℝ) * ‖(D.comp (P w)) (picard P q t)‖ ≤ _
  unfold picard
  rw [← (D.comp (P w)).intervalIntegral_comp_comm hi,
    show (17 / 100 : ℝ) = -83 / 100 + 1 by norm_num]
  apply weighted_integral_le ht (le_add_of_nonneg_right hw) (by positivity)
    (by norm_num : (-1 : ℝ) < -83 / 100) (by norm_num)
  intro u hu
  have huv : 0 < (t + w - u) / 2 := by linarith [hu.2]
  have huv' : (t + w - u) / 2 ≤ 1 := by linarith [hu.1]
  rw [ContinuousLinearMap.comp_apply, d.add hw (sub_pos.mpr hu.2).le,
    show w + (t - u) = (t + w - u) / 2 + (t + w - u) / 2 by ring,
    ← d.add huv.le huv.le]
  apply (hD huv huv' _).trans
  have hq := d.pointwise hu.1 huv huv' (by linarith [hu.2] : u ≤ t + w) hs (by linarith [hu.1])
  exact (mul_le_mul_of_nonneg_left hq
    (by positivity : 0 ≤ K * ((t + w - u) / 2) ^ (-(1 / 2) : ℝ))).trans_eq (by ring)


/-- The spatial norm of (H5)–(H6). For the stability argument the clock is
restarted, so `t` here is the time since the restart. -/
def parabolicNorm (D : E →L[ℝ] F) (t : ℝ) (x : E) : ℝ :=
  ‖x‖ + t ^ (1 / 2 : ℝ) * ‖D x‖

/-- The contraction hypothesis holds for averaging by a probability kernel. -/
def HeatContraction (P : ℝ → E →L[ℝ] E) : Prop :=
  ∀ {v : ℝ}, 0 < v → v ≤ 1 → ∀ x, ‖P v x‖ ≤ ‖x‖

/-- A heat integral of a forcing term bounded by `A u^a` gains one time
power in the parabolic norm. This includes genuine integrability, inferred
from the bound and measurability. -/
theorem duhamel_bound {A a : ℝ} (hc : HeatContraction P) (hD : HeatDerivative P D K)
    (hK : 0 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1)
    (hA : 0 ≤ A) (ha : -1 < a) (ha' : a ≤ -(1 / 2))
    (hm : AEStronglyMeasurable (fun u => P (t - u) (q u)) (volume.restrict (Ioo 0 t)))
    (hq : ∀ u ∈ Ioo 0 t, ‖q u‖ ≤ A * u ^ a) :
    parabolicNorm D t (picard P q t) ≤ (1 + 8 * K) * A * (t ^ (a + 1) / (a + 1)) := by
  have hbase : ∀ u ∈ Ioo 0 t, ‖P (t - u) (q u)‖ ≤ A * u ^ a := by
    intro u hu
    exact (hc (sub_pos.mpr hu.2) (by linarith [hu.1]) _).trans (hq u hu)
  have hi : IntervalIntegrable (fun u => P (t - u) (q u)) volume 0 t := by
    have hj : IntervalIntegrable (fun u => A * u ^ a) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' ha).const_mul A
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hj ⊢
    exact Integrable.mono' hj hm ((ae_restrict_mem measurableSet_Ioo).mono hbase)
  have hderiv : t ^ (1 / 2 : ℝ) * ‖D (picard P q t)‖ ≤
      8 * (K * A) * (t ^ (a + 1) / (a + 1)) := by
    unfold picard
    rw [← D.intervalIntegral_comp_comm hi]
    apply weighted_integral_le ht le_rfl (mul_nonneg hK hA) ha ha'
    intro u hu
    have hv := sub_pos.mpr hu.2
    have hp : (t - u) ^ (-(1 / 2) : ℝ) ≤ ((t - u) / 2) ^ (-(1 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
    apply (hD hv (by linarith [hu.1]) _).trans
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hp hK) (hq u hu)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (add_le_add (integral_le_power ht ha hbase) hderiv).trans_eq (by ring)

/-- Estimate (H6) after the pointwise nonlinear remainder estimate
`‖q(u)‖ ≤ A u^(-0.795)`. In the manuscript `A = C M³`. -/
theorem H6 {A : ℝ} (hc : HeatContraction P) (hD : HeatDerivative P D K)
    (hK : 0 ≤ K) (ht : 0 < t) (ht1 : t ≤ 1) (hA : 0 ≤ A)
    (hm : AEStronglyMeasurable (fun u => P (t - u) (q u)) (volume.restrict (Ioo 0 t)))
    (hq : ∀ u ∈ Ioo 0 t, ‖q u‖ ≤ A * u ^ (-159 / 200 : ℝ)) :
    parabolicNorm D t (picard P q t) ≤
      (1 + 8 * K) * A * (t ^ (41 / 200 : ℝ) / (41 / 200)) := by
  rw [show (41 / 200 : ℝ) = -159 / 200 + 1 by norm_num]
  exact duhamel_bound hc hD hK ht ht1 hA (by norm_num) (by norm_num) hm hq

/-- Bound the three nonlinear difference terms just before (H10). Here
`u` is time elapsed since δ, and `t` is the absolute final time. -/
theorem stability_majorant {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u) (hut : u ≤ t)
    (hM : 0 ≤ M) :
    M * (u + δ) ^ (-93 / 200 : ℝ) * u ^ (-(1 / 2) : ℝ) +
        M * (u + δ) ^ (-193 / 200 : ℝ) + M ^ 2 * (u + δ) ^ (-73 / 100 : ℝ) ≤
      (2 * M + M ^ 2 * t ^ (47 / 200 : ℝ)) * u ^ (-193 / 200 : ℝ) := by
  have hs : u ≤ u + δ := le_add_of_nonneg_right hδ
  have h₁ : M * (u + δ) ^ (-93 / 200 : ℝ) * u ^ (-(1 / 2) : ℝ) ≤
      M * u ^ (-193 / 200 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu hs
        (by norm_num : (-93 / 200 : ℝ) ≤ 0)) hM) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hu]; norm_num
  have h₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu hs
    (by norm_num : (-193 / 200 : ℝ) ≤ 0)) hM
  have h₃ : M ^ 2 * (u + δ) ^ (-73 / 100 : ℝ) ≤
      M ^ 2 * (t ^ (47 / 200 : ℝ) * u ^ (-193 / 200 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
    apply (Real.rpow_le_rpow_of_nonpos hu hs (by norm_num : (-73 / 100 : ℝ) ≤ 0)).trans
    rw [show (-73 / 100 : ℝ) = 47 / 200 + -193 / 200 by norm_num, Real.rpow_add hu]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu.le hut (by norm_num)) (by positivity)
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring)


/-- The nonlinear response estimate in the norm before (H10). The variable
`u` is elapsed time after δ, `t` is absolute time, and `B` bounds the weighted
difference of the two solutions up to time `t`. The power `0.235` arises
from adding the weight `0.2` to the time integral gain `0.035`. -/
theorem stability_bound {C B δ : ℝ} (hc : HeatContraction P) (hD : HeatDerivative P D K)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hδt : δ < t) (ht1 : t ≤ 1)
    (hm : AEStronglyMeasurable (fun u => P (t - δ - u) (q u))
      (volume.restrict (Ioo 0 (t - δ))))
    (hq : ∀ u ∈ Ioo 0 (t - δ), ‖q u‖ ≤ C * B *
      (M * (u + δ) ^ (-93 / 200 : ℝ) * u ^ (-(1 / 2) : ℝ) +
       M * (u + δ) ^ (-193 / 200 : ℝ) + M ^ 2 * (u + δ) ^ (-73 / 100 : ℝ))) :
    t ^ (1 / 5 : ℝ) * parabolicNorm D (t - δ) (picard P q (t - δ)) ≤
      ((1 + 8 * K) * C / (7 / 200)) *
        (2 * M * t ^ (47 / 200 : ℝ) + M ^ 2 * t ^ (47 / 100 : ℝ)) * B := by
  have ht := hδ.trans_lt hδt
  have hτ := sub_pos.mpr hδt
  let A := C * B * (2 * M + M ^ 2 * t ^ (47 / 200 : ℝ))
  have hA : 0 ≤ A := by unfold A; positivity
  have hforce : ∀ u ∈ Ioo 0 (t - δ), ‖q u‖ ≤ A * u ^ (-193 / 200 : ℝ) := by
    intro u hu
    unfold A
    rw [mul_assoc (C * B)]
    exact (hq u hu).trans (mul_le_mul_of_nonneg_left
      (stability_majorant hδ hu.1 (by linarith [hu.2]) hM) (mul_nonneg hC hB))
  have h := duhamel_bound hc hD hK hτ (by linarith) hA
    (by norm_num : (-1 : ℝ) < -193 / 200) (by norm_num) hm hforce
  rw [show (-193 / 200 : ℝ) + 1 = 7 / 200 by norm_num] at h
  have hp := Real.rpow_le_rpow hτ.le (sub_le_self t hδ)
    (by norm_num : (0 : ℝ) ≤ 7 / 200)
  have h' := h.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 7 / 200)) (by positivity))
  apply (mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg ht.le (1 / 5))).trans_eq
  have h1 : t ^ (47 / 200 : ℝ) = t ^ (1 / 5 : ℝ) * t ^ (7 / 200 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  have h2 : t ^ (47 / 100 : ℝ) = t ^ (47 / 200 : ℝ) * t ^ (47 / 200 : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  unfold A
  rw [h2, h1]
  ring

/-- Absorb the response after selecting the small time interval. -/
theorem stability_absorb {B E₀ r : ℝ} (hB : 0 ≤ B) (hr : r ≤ 1 / 2)
    (h : B ≤ E₀ + r * B) : B ≤ 2 * E₀ := by
  linarith [mul_le_mul_of_nonneg_right hr hB]

end KS.Flow
