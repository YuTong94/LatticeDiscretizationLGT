import KSRefinement.RegularShell
import KSRefinement.SlabParametrix

/-!
# Integrating the classical and fluctuation parts of a grouped step

The volume bound controls the numbers of scalar coordinates on either
side of the overlap. The outgoing coupling may differ from the variance
in the integral. The order-zero coefficient includes this rescaling.
-/
noncomputable section
namespace KS.Shell
open MeasureTheory Real Set Finset Trial
open scoped NNReal

def Represents (c D W t mass : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (v : ℕ → Row J → ℝ),
    Perturbation v 5 9 (Fintype.card J * D) D ∧
    (∀ j ∈ range 5, a j = loopCoeffs v j) ∧
    ∃ (X K : Type) (_ : MeasurableSpace X) (_ : Fintype K) (M : Measure X)
      (s : Set (Row J)) (b : Set (Row K)) (g : Row J → X),
      mass = M.real univ ∧ max (Fintype.card J:ℝ) (Fintype.card K:ℝ) ≤ W ∧
      Overlap M t.toNNReal (potential v 5 t.toNNReal) s b g ∧
      box J (radius c t) ⊆ s ∧ box K c ⊆ b

variable {c D W A τ t u mass E L : ℝ} {a : ℕ → ℝ}

theorem Represents.error (h : Represents c D W t mass a) (hA : FifthBound c D A τ)
    (ha : 0 < A) (ht : 0 < t) (hu : t ≤ τ) :
    0 < mass ∧ |-log mass - ∑ j ∈ range 5, t^j * a j| ≤ A * W * t^5 := by
  obtain ⟨J,_,_,v,hv,he,X,K,_,_,M,s,b,g,rfl,hc,ho,hi,hj⟩ := h
  have ht' := Real.coe_toNNReal t ht.le
  obtain ⟨hp,hb⟩ := (hA J v hv).2 t.toNNReal (Real.toNNReal_pos.mpr ht).ne'
    (ht'.trans_le hu) X K M s b g ho (by rwa [ht']) hj
  rw [ht'] at hb
  have hx : (∑ j ∈ range 5, t^j * a j) =
      ∑ j ∈ range 5, t^j * loopCoeffs v j :=
    sum_congr rfl fun j hj => by rw [he j hj]
  rw [hx]
  exact ⟨hp,hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc ha.le) (by positivity))⟩

/-- Order zero is the constrained classical minimum. The remaining
orders are coefficients of the free energy in the fine variance. -/
def rescaleEnergy (t u E : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => (u/t) * E
  | j+1 => (t/u)^j * a j

theorem rescale_sum (hu : 0 < u) (t E : ℝ) (a : ℕ → ℝ) :
    seriesValue u (rescaleEnergy t u E a) = E/t + ∑ j ∈ range 5, t^j * a j := by
  rw [seriesValue_split hu,rescaleEnergy]
  congr 1
  · rw [div_mul_eq_mul_div,mul_comm u E,div_right_comm,mul_div_cancel_right₀ _ hu.ne']
  apply sum_congr rfl
  intro j _
  rw [rescaleEnergy,← mul_assoc,← mul_pow,mul_div_cancel₀ _ hu.ne']

theorem Represents.effective (h : Represents c D W t mass a) (hA : FifthBound c D A τ)
    (ha : 0 < A) (ht : 0 < t) (ht' : t ≤ τ) (hu : 0 < u) (E L : ℝ) :
    0 < exp (L-E/t) * mass ∧
    |log (exp (L-E/t) * mass) - (L - seriesValue u (rescaleEnergy t u E a))| ≤
      A * W * t^5 := by
  obtain ⟨hp,hb⟩ := h.error hA ha ht ht'
  refine ⟨mul_pos (exp_pos _) hp,?_⟩
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,rescale_sum hu,← abs_neg]
  refine le_trans (le_of_eq ?_) hb
  congr 1
  ring

end KS.Shell
