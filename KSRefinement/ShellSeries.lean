import KSRefinement.ShellTilt

/-!
# Uniform integer powers of the variance

The order k denotes an error of size t^k. The coefficients are continuous
in the thermodynamic parameter u. A common constant bounds the retained
coefficients and the remainder, permitting multiplication by finite powers
of the variance without a loss depending on the number of coordinates.
-/
noncomputable section
namespace KS.Shell
open Set Finset
open scoped NNReal

abbrev Test := ℝ → ℝ≥0 → ℝ

def partialSum (a : ℕ → ℝ → ℝ) (k : ℕ) (u : ℝ) (t : ℝ≥0) : ℝ :=
  ∑ j ∈ range k, (t : ℝ)^j * a j u

def Approx (k : ℕ) (C : ℝ) (f : Test) :=
  0 ≤ C ∧ ∃ a : ℕ → ℝ → ℝ, (∀ j, Continuous (a j)) ∧
    (∀ j u, u ∈ Icc (0:ℝ) 1 → |a j u| ≤ C) ∧
    ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 →
      |f u t - partialSum a k u t| ≤ C * (t:ℝ)^k

namespace Approx
variable {k : ℕ} {C D : ℝ} {f g : Test}

theorem weaken (h : Approx k C f) (he : C ≤ D) : Approx k D f := by
  obtain ⟨hc,a,ha,hb,hr⟩ := h
  exact ⟨hc.trans he,a,ha,fun j u hu => (hb j u hu).trans he,
    fun u hu t ht ht' => (hr u hu t ht ht').trans
      (mul_le_mul_of_nonneg_right he (by positivity))⟩

theorem congr (h : Approx k C f)
    (he : ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 → f u t = g u t) :
    Approx k C g := by
  obtain ⟨hc,a,ha,hb,hr⟩ := h
  refine ⟨hc,a,ha,hb,fun u hu t ht ht' => ?_⟩
  rw [← he u hu t ht ht']
  exact hr u hu t ht ht'

theorem error (hc : 0 ≤ C)
    (h : ∀ u ∈ Icc (0:ℝ) 1, ∀ t : ℝ≥0, t ≠ 0 → (t:ℝ) ≤ 1 → |f u t| ≤ C * (t:ℝ)^k) :
    Approx k C f := by
  refine ⟨hc,fun _ _ => 0,fun _ => continuous_const,fun _ _ _ => by simpa using hc,?_⟩
  simpa [partialSum] using h

theorem const {z : ℝ} (hz : |z| ≤ C) : Approx k C (fun _ _ => z) := by
  have hc := (abs_nonneg _).trans hz
  refine ⟨hc,fun j _ => if j = 0 then z else 0,fun _ => continuous_const,
    fun j _ _ => ?_,fun _ _ t _ _ => ?_⟩
  · by_cases hj : j = 0 <;> simp [hj,hc,hz]
  · cases k with
    | zero => simpa [partialSum] using hz
    | succ k =>
      simp [partialSum, sum_range_succ']
      positivity

theorem add (hf : Approx k C f) (hg : Approx k D g) :
    Approx k (C+D) (fun u t => f u t + g u t) := by
  obtain ⟨hc,a,ha,hb,hr⟩ := hf
  obtain ⟨hd,b,ha',hb',hr'⟩ := hg
  refine ⟨add_nonneg hc hd,fun j u => a j u + b j u,fun j => (ha j).add (ha' j),
    fun j u hu => (abs_add_le _ _).trans (add_le_add (hb j u hu) (hb' j u hu)),
    fun u hu t ht ht' => ?_⟩
  have he : partialSum (fun j u => a j u + b j u) k u t =
      partialSum a k u t + partialSum b k u t := by
    simp [partialSum,mul_add,sum_add_distrib]
  rw [he,add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hr u hu t ht ht') (hr' u hu t ht ht'))

theorem mul (hf : Approx k C f) {p : ℝ → ℝ} (hp : Continuous p) (hd : 0 ≤ D)
    (hb : ∀ u ∈ Icc (0:ℝ) 1, |p u| ≤ D) :
    Approx k (D*C) (fun u t => p u * f u t) := by
  obtain ⟨hc,a,ha,hb',hr⟩ := hf
  refine ⟨mul_nonneg hd hc,fun j u => p u * a j u,fun j => hp.mul (ha j),fun j u hu => ?_,
    fun u hu t ht ht' => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hb u hu) (hb' j u hu) (abs_nonneg _) hd
  · have he : partialSum (fun j u => p u * a j u) k u t = p u * partialSum a k u t := by
      rw [partialSum,partialSum,mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm ..
    rw [he,← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul (hb u hu) (hr u hu t ht ht') (abs_nonneg _) hd

theorem scale (h : Approx k C f) (z : ℝ) : Approx k (|z| * C) (fun u t => z * f u t) :=
  h.mul continuous_const (abs_nonneg _) fun _ _ => le_rfl

theorem sub (hf : Approx k C f) (hg : Approx k D g) :
    Approx k (C+D) (fun u t => f u t - g u t) := by
  simpa only [abs_neg,abs_one,one_mul,neg_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem param (hf : Approx k C f) : Approx k C (fun u t => u * f u t) := by
  simpa only [one_mul] using hf.mul (p := id) continuous_id zero_le_one
    (fun _ hu => (abs_of_nonneg hu.1).le.trans hu.2)

end Approx
end KS.Shell
