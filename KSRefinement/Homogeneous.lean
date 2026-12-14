import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Order of vanishing in the common chart

Order n refers to first differences of a scalar function on balls
of radius R t. A homogeneous term of degree n+1 has order n.
-/

noncomputable section
namespace KS.Envelope
open Finset

variable {E : Type} [NormedAddCommGroup E]
    {R J K : ℝ} {n k : ℕ} {f g : E → ℝ}

structure Order (R : ℝ) (n : ℕ) (J : ℝ) (f : E → ℝ) : Prop where
  pos : 0 ≤ J
  bound : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ {x y : E}, ‖x‖ ≤ R * t → ‖y‖ ≤ R * t →
    |f x - f y| ≤ J * t^n * ‖x-y‖

namespace Order

theorem weaken (h : Order R n J f) (hk : k ≤ n) : Order R k J f := by
  refine ⟨h.pos,fun {_} ht ht' {_ _} hx hy => (h.bound ht ht' hx hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht ht' hk) h.pos) (norm_nonneg _)

theorem add (h : Order R n J f) (hg : Order R n K g) : Order R n (J+K) (fun x => f x + g x) := by
  refine ⟨add_nonneg h.pos hg.pos,fun {_} ht ht' {_ _} hx hy => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (h.bound ht ht' hx hy)
    (hg.bound ht ht' hx hy)).trans_eq (by ring))

theorem sum {ι : Type} {s : Finset ι} {F : ι → E → ℝ} {A : ι → ℝ}
    (h : ∀ i ∈ s, Order R n (A i) (F i)) :
    Order R n (∑ i ∈ s, A i) (fun x => ∑ i ∈ s, F i x) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).pos,fun {t} ht ht' {x y} hx hy => ?_⟩
  rw [← sum_sub_distrib,sum_mul,sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (h i hi).bound ht ht' hx hy)

theorem value (h : Order R n J f) (hf : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {x : E} (hx : ‖x‖ ≤ R*t) : |f x| ≤ J * R * t^(n+1) := by
  have hp := h.pos
  have hh := h.bound ht ht' hx ((norm_zero).le.trans ((norm_nonneg _).trans hx))
  rw [hf,sub_zero,sub_zero] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans_eq
    (by rw [pow_succ]; ring)

end Order

abbrev Form (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => E) ℝ

namespace Form
variable [NormedSpace ℝ E]
variable (F : Form E k)

def diag (x : E) := F (fun _ => x)

theorem scale (x : E) (t : ℝ) : F.diag (t • x) = t^k * F.diag x := by
  simpa only [diag,prod_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    F.map_smul_univ (fun _ => t) (fun _ => x)

theorem diag_zero (hk : 0 < k) : F.diag 0 = 0 := by
  simpa only [zero_pow hk.ne',zero_mul,zero_smul] using F.scale 0 0

def bound (R : ℝ) := ‖F‖ * k * R^(k-1)

theorem order (hr : 0 ≤ R) : Order R (k-1) (F.bound R) F.diag := by
  refine ⟨by unfold bound; positivity, fun {t} ht _ {x y} hx hy => ?_⟩
  have hu := F.norm_image_sub_le (fun _ => x) (fun _ => y)
  rw [Real.norm_eq_abs,Fintype.card_fin] at hu
  have hd : ‖(fun _i : Fin k => x) - fun _ => y‖ ≤ ‖x-y‖ := pi_norm_const_le _
  refine hu.trans ?_
  rw [bound,mul_assoc (‖F‖ * k) (R^(k-1)),← mul_pow]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_trans (norm_nonneg _) (le_max_left _ _))
    (max_le ((pi_norm_const_le _).trans hx) ((pi_norm_const_le _).trans hy)) _) (by positivity))
      hd (norm_nonneg _) (by positivity)

theorem substitute (hr : 0 ≤ R) (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {x l : E} (hx : ‖x‖ ≤ R*t) (hl : ‖t • l‖ ≤ R*t) (hd : ‖x - t • l‖ ≤ J * t^2) :
    |F.diag x - t^k * F.diag l| ≤ F.bound R * J * t^(k+1) := by
  have hp := (F.order hr).pos
  rw [← F.scale]
  refine ((F.order hr).bound ht ht' hx hl).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_)
  rw [show k+1 = (k-1)+2 by omega,pow_add]
  ring

end Form
end KS.Envelope
