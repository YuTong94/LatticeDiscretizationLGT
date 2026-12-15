import KSRefinement.HessianLipschitz
import KSRefinement.ShellPolynomial

/-!
# Absolute shell rows from uniform estimates on coordinate derivatives

The estimate for a word of indices is independent of the point. Its
weight splits into one summable factor for every free index. Summing
that factor before moving to the next derivative gives the recursive
budgets in the shell hypothesis.
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real
open scoped Classical

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {n r l : ℕ} {η C G : ℝ} {f : (I → ℝ) → ℝ}

def coordinateValue (f : (I → ℝ) → ℝ) (w : Fin n → I) (x : I → ℝ) :=
  iteratedFDeriv ℝ n f x (fun a => unit (w a))

theorem coordinate_one (f : (I → ℝ) → ℝ) (i : I) :
    coordinateValue f (fun _ : Fin 1 => i) = Shell.partialD i f := by
  funext x
  rw [coordinateValue,iteratedFDeriv_one_apply]
  rfl

theorem coordinate_diff (hf : ContDiff ℝ (↑(n+1 : ℕ)) f) (w : Fin n → I) :
    Differentiable ℝ (coordinateValue f w) ∧ ∀ i, Shell.partialD i (coordinateValue f w) =
      coordinateValue f (Fin.cons i w) := by
  have hd (x) := iterated_slope hf.contDiffAt (fun a => unit (w a)) (x := x)
  refine ⟨fun x => (hd x).1,?_⟩
  intro i
  funext x
  rw [Shell.partialD]
  unfold coordinateValue
  rw [(hd x).2]
  congr 1
  funext j
  cases j using Fin.cases <;> simp
  rfl

theorem coordinate_continuous (hf : ContDiff ℝ n f) (w : Fin n → I) :
    Continuous (coordinateValue f w) := by
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => I → ℝ) ℝ
    (fun a => unit (w a))
  exact L.continuous.comp (hf.continuous_iteratedFDeriv le_rfl)

def wordWeight (p : I → Z) (η : ℝ) (i : I) (w : Fin n → I) :=
  ∏ a, exp (-η * dist (p i) (p (w a)))

omit [DecidableEq I] [Fintype I] in
theorem wordWeight_pos (p : I → Z) (η : ℝ) (i : I) (w : Fin n → I) :
    0 < wordWeight p η i w := prod_pos fun _ _ => exp_pos _

omit [DecidableEq I] [Fintype I] in
theorem wordWeight_cons (p : I → Z) (η : ℝ) (i j : I) (w : Fin n → I) :
    wordWeight p η i (Fin.cons j w) = exp (-η * dist (p i) (p j)) * wordWeight p η i w := by
  rw [wordWeight,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,wordWeight]

def CoordinateBound (p : I → Z) (η C : ℝ) (l : ℕ) (f : (I → ℝ) → ℝ) :=
  ∀ n : ℕ, n ≤ l → ∀ w : Fin n → I, ∀ a : Fin n, ∀ x,
    |coordinateValue f w x| ≤ C * wordWeight p η (w a) w

theorem CoordinateBound.rows (h : CoordinateBound p η C l f) (hc : 0 ≤ C)
    (hf : ContDiff ℝ l f) (hg : GrowthAt p η G) (hG : 1 ≤ G)
    (w : Fin n → I) (a : Fin n) (hr : n+r ≤ l) :
    Shell.Rows r (coordinateValue f w) (C * wordWeight p η (w a) w * G^r) := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero,mul_one]
    exact ⟨coordinate_continuous (hf.of_le (by exact_mod_cast Nat.le_of_add_right_le hr)) w,
      h n (by omega) w a⟩
  | succ r ih =>
    obtain ⟨hd,he⟩ := coordinate_diff (hf.of_le (by exact_mod_cast (by omega : n+1 ≤ l))) w
    have hp := (wordWeight_pos p η (w a) w).le
    refine ⟨hd,fun x => (h n (by omega) w a x).trans
      (le_mul_of_one_le_right (mul_nonneg hc hp) (one_le_pow₀ hG)),
      (fun i => C * wordWeight p η (w a) (Fin.cons i w) * G^r),?_,fun i => ?_⟩
    · simp only [wordWeight_cons,← mul_assoc,← sum_mul,← mul_sum]
      have hv := hg (p (w a))
      rw [pow_succ]
      have hG' := zero_le_one.trans hG
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv hc) hp) (pow_nonneg hG' r)).trans_eq (by ring)
    · rw [he]
      simpa only [Fin.cons_succ] using ih (Fin.cons i w) a.succ (by omega)

theorem CoordinateBound.partial_rows (h : CoordinateBound p η C (r+1) f) (hc : 0 ≤ C)
    (hf : ContDiff ℝ (↑(r+1:ℕ)) f) (hg : GrowthAt p η G) (hG : 1 ≤ G) (i : I) :
    Shell.Rows r (Shell.partialD i f) (C*G^r) := by
  have he := h.rows hc hf hg hG (fun _ : Fin 1 => i) 0 (r := r) (by omega)
  simpa only [coordinate_one,wordWeight,dist_self,mul_zero,exp_zero,prod_const_one,mul_one] using he

end KS.Flat
