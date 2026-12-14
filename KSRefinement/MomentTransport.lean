import KSRefinement.InitialMoment

/-!
# Moving a moment through a fixed number of raw dyadic steps

The constants here are allowed to depend on the step bound D. This
also permits a preliminary block of any one of the fixed dyadic ratios.
-/

noncomputable section
namespace KS.Tile
open Grid MeasureTheory Real

def Budget.moved (B : Budget) : Budget :=
  ⟨B.D,B.rate/B.K,B.a,B.cutoff,div_pos B.hr B.positive,B.a_pos,B.hc⟩

theorem Budget.moved_pay (B : Budget) {x : ℝ} (hx : 0 ≤ x) (R : ℕ) :
    B.a * log (2+x) * R ≤ B.moved.Payment x R := by
  have hn := log_nonneg (by linarith : 1 ≤ 2+x)
  change _ ≤ B.a * (8^3*R) * log (2+x)
  have hh := mul_nonneg (mul_nonneg B.a_pos.le hn) (Nat.cast_nonneg (α := ℝ) R)
  linarith only [hh]

namespace Layout
variable {N T n : ℕ} [NeZero N] [NeZero T] {L M : Layout N T}
  {μ : Measure (Trial.States N T n)} [IsFiniteMeasure μ]
  {A G : Set (Trial.States N T n)} {B B' : Budget}

theorem Moment.reduce (h : L.Moment μ B G) (hr : B'.rate ≤ B.rate) (hc : B.entropy ≤ B'.entropy)
    (hs : A ⊆ G) : L.Moment μ B' A := by
  have hn : 0 ≤ log (2+L.side) := log_nonneg (by linarith [L.side_pos])
  refine le_trans ?_ (h.trans (exp_le_exp.mpr ?_))
  · refine le_trans (setIntegral_mono_set (L.exponential μ (B'.rate*L.side)).integrableOn
      (ae_of_all _ fun _ => (exp_pos _).le) (Filter.Eventually.of_forall fun _ => @hs _)) ?_
    refine integral_mono (L.exponential μ _).integrableOn (L.exponential μ _).integrableOn
      (fun U => exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr L.side_pos.le)
      (W_nonneg _)
  unfold Budget.Payment
  gcongr

theorem Moment.transport (h : M.Moment μ B G) (hi : L.i ≤ M.i) (hn : M.i ≤ n)
    (hd : M.i-L.i ≤ B.D) : L.Moment μ B.moved G := by
  refine le_trans ?_ (h.trans (exp_le_exp.mpr
    ((L.pay_le B hi hd).trans (B.moved_pay L.side_pos.le _))))
  refine integral_mono (L.exponential μ _).integrableOn (M.exponential μ _).integrableOn
    (fun U => exp_le_exp.mpr ?_)
  have hp := B.positive
  have hr := B.hr
  change B.rate / B.K * L.side * L.E n U ≤ _
  calc
    _ ≤ B.rate / B.K * M.side * (B.K * M.E n U) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (L.side_mono hi) (div_nonneg hr.le hp.le))
        (L.energy_le hi hn hd U) (W_nonneg _)
          (mul_nonneg (div_nonneg hr.le hp.le) M.side_pos.le)
    _ = _ := by field_simp; ring

end Layout
end KS.Tile
