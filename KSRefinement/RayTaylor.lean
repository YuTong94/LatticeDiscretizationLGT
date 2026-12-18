import KSRefinement.RootVariation

/-!
# Extraction of the diagonal coefficient along rays

All remainders are local as the ray parameter tends to zero from the
right. A bound through degree k+1 determines the coefficients up to k.
The ray parameter here measures field size, independently of coupling.
-/

noncomputable section
namespace KS.Envelope
open Filter Topology Finset

def Remainder (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ C * t^(k+1)

def trunc (k : ℕ) (a : ℕ → ℝ) (t : ℝ) := ∑ j ∈ range (k+1), t^j * a j

def Expansion (k : ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  Remainder k (fun t => f t - trunc k a t)

variable {k : ℕ} {f g : ℝ → ℝ} {a b : ℕ → ℝ} {d : ℝ}

namespace Remainder

theorem sub (h : Remainder k f) (h' : Remainder k g) :
    Remainder k (fun t => f t - g t) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := h'
  refine ⟨A+B,?_⟩
  filter_upwards [ha,hb] with t ht ht'
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add ht ht')

theorem scale (h : Remainder k f) (s : ℝ) :
    Remainder k (fun t => s * f t) := by
  obtain ⟨A,ha⟩ := h
  refine ⟨|s| * A,?_⟩
  filter_upwards [ha] with t ht
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem sum {I : Type} [Fintype I] {F : I → ℝ → ℝ} (h : ∀ i, Remainder k (F i)) :
    Remainder k (fun t => ∑ i, F i t) := by
  unfold Remainder at *
  choose A ha using h
  refine ⟨∑ i, A i,?_⟩
  filter_upwards [eventually_all.mpr ha] with t ht
  rw [sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ht i)

theorem constant (h : Remainder k f) (hc : ContinuousAt f 0) : f 0 = 0 := by
  obtain ⟨A,ha⟩ := h
  have hh : ContinuousAt (fun t : ℝ => A * t^(k+1)) 0 := by fun_prop
  have he := le_of_tendsto_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds hc.abs)
    (tendsto_nhdsWithin_of_tendsto_nhds hh) ha
  simpa using he

theorem divide (h : Remainder (k+1) (fun t => t * f t)) : Remainder k f := by
  obtain ⟨A,ha⟩ := h
  refine ⟨A,?_⟩
  filter_upwards [ha,self_mem_nhdsWithin] with t ht ht'
  have hp : 0 < t := ht'
  rw [abs_mul,abs_of_pos hp,pow_succ t (k+1),← mul_assoc,mul_comm _ t] at ht
  exact le_of_mul_le_mul_left ht hp

end Remainder

theorem trunc_zero (k : ℕ) (a : ℕ → ℝ) : trunc k a 0 = a 0 := by
  rw [trunc,sum_range_succ']
  simp

theorem trunc_sub (k : ℕ) (a b : ℕ → ℝ) (t : ℝ) :
    trunc k (a-b) t = trunc k a t - trunc k b t := by
  simp only [trunc,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem trunc_unique (h : Remainder k (trunc k a)) : ∀ j ≤ k, a j = 0 := by
  induction k generalizing a with
  | zero =>
    have hh := h.constant (by unfold trunc; fun_prop)
    rw [trunc_zero] at hh
    exact fun j hj => by rwa [show j = 0 by omega]
  | succ k ih =>
    have hh := h.constant (by unfold trunc; fun_prop)
    rw [trunc_zero] at hh
    have he : trunc (k+1) a = fun t => t * trunc k (fun j => a (j+1)) t := by
      funext t
      rw [trunc,sum_range_succ',trunc,mul_sum,hh,mul_zero,add_zero]
      exact sum_congr rfl fun _ _ => by rw [pow_succ']; ring
    rw [he] at h
    intro j hj
    cases j with
    | zero => exact hh
    | succ j => exact ih h.divide j (by omega)

theorem coefficients (hf : Expansion k f a) (hg : Expansion k g b)
    (h : Remainder k (fun t => f t - g t - t^k*d)) :
    ∀ j ≤ k, a j = b j + if j = k then d else 0 := by
  let c (j : ℕ) := if j = k then d else 0
  have he (t : ℝ) : trunc k c t = t^k * d := by
    simp only [trunc,c,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true]
  have ht : Remainder k (trunc k (a-b-c)) := by
    have h' := h.sub (Remainder.sub hf hg)
    convert h' using 1
    funext t
    rw [trunc_sub,trunc_sub,he]
    ring
  intro j hj
  have hz := trunc_unique ht j hj
  change a j - b j - c j = 0 at hz
  change a j = b j + c j
  linarith

/-- Finite aggregation over the children and normalization by the step. -/
theorem aggregate {I : Type} [Fintype I] {F G : I → ℝ → ℝ} {D : I → ℝ} (s : ℝ)
    (h : ∀ i, Remainder k (fun t => F i t - G i t - t^k * D i)) :
    Remainder k (fun t => (s * ∑ i, F i t) - (s * ∑ i, G i t) - t^k * (s * ∑ i, D i)) := by
  convert (Remainder.sum h).scale s using 1
  funext t
  simp only [sum_sub_distrib,← mul_sum]
  ring

end KS.Envelope
