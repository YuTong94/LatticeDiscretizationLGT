import KSRefinement.Envelope
import KSRefinement.CriticalShift

/-!
# The first degree at which a change of minimum contributes

In (14) split the changed integrand into the new term evaluated at the
old minimum and the displacement of the new, cubic-or-higher density.
This avoids using any local stationarity. The result applies with all
higher degrees changed at the same time.
-/

noncomputable section
namespace KS.Envelope
open Set Real

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R J K g A B t u : ℝ} {k : ℕ} {δ p P : E → ℝ} {F : Form E k} {x y l : E}

/-- A homogeneous leading term, with arbitrary terms of higher degree. -/
structure Leading (R J : ℝ) (p : E → ℝ) (F : Form E k) : Prop where
  zero : p 0 = 0
  higher : Order R k J (fun x => p x - F.diag x)

namespace Leading

theorem order (hp : Leading R J p F) (hr : 0 ≤ R) :
    Order R (k-1) (F.bound R + J) p := by
  simpa only [add_sub_cancel] using
    (F.order hr).add (hp.higher.weaken (Nat.sub_le k 1))

/-- Substitution at a common classical minimum, as in the inherited
term of (13). The contribution at degree k uses just the linearization. -/
theorem substitute (hp : Leading R J p F) (hr : 0 ≤ R) (hk : 1 ≤ k)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hx : ‖x‖ ≤ R*t) (hl : ‖t • l‖ ≤ R*t)
    (hd : ‖x - t • l‖ ≤ B * t^2) :
    |p x - t^k * F.diag l| ≤ (J*R + F.bound R * B) * t^(k+1) := by
  have he := hp.higher.value (by simp [hp.zero,F.diag_zero hk]) ht ht' hx
  have hf := F.substitute hr hk ht ht' hx hl hd
  rw [add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add he hf)

theorem moved (hp : Leading R J p F) (hr : 0 ≤ R) (hk : 3 ≤ k)
    (hδ : Order R 2 K δ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : ‖x‖ ≤ R*t) (hy : ‖y‖ ≤ R*t) (hl : ‖t • l‖ ≤ R*t)
    (hd : ‖x - t • l‖ ≤ B*t^2) (hm : ‖y-x‖ ≤ A * t^(k-1)) :
    |(δ y + p y) - δ x - t^k * F.diag l| ≤
      ((K + (F.bound R + J))*A + (J*R + F.bound R*B)) * t^(k+1) := by
  have hu := hδ.add ((hp.order hr).weaken (by omega : 2 ≤ k-1))
  have hv := hu.pos
  have h₁ : |(δ y + p y) - (δ x + p x)| ≤ (K + (F.bound R + J))*A * t^(k+1) := by
    refine (hu.bound ht ht' hy hx).trans
      ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_)
    rw [show k+1 = 2 + (k-1) by omega,pow_add]
    ring
  have h₂ := hp.substitute hr (by omega) ht ht' hx hl hd
  rw [show δ y + p y - δ x - t^k * F.diag l =
    (δ y + p y - (δ x + p x)) + (p x - t^k * F.diag l) by ring,
    add_mul (_ * A)]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end Leading

theorem integral_error {f h : ℝ → ℝ} {b D : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hh : ContinuousOn h (Icc 0 1))
    (he : ∀ u ∈ Icc (0:ℝ) 1, |f u - h u - b| ≤ D) :
    |(∫ u in (0:ℝ)..1, f u) - (∫ u in (0:ℝ)..1, h u) - b| ≤ D := by
  have hf' : ContinuousOn f (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hh' : ContinuousOn h (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  have hb : ∀ u ∈ uIoc (0:ℝ) 1, ‖f u - h u - b‖ ≤ D := by
    rw [uIoc_of_le zero_le_one]
    intro u hu
    rw [Real.norm_eq_abs]
    exact he u (Ioc_subset_Icc_self hu)
  have hs := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u => f u - h u - b) hb
  rw [intervalIntegral.integral_sub (hf'.fun_sub hh').intervalIntegrable
      intervalIntegrable_const,
    intervalIntegral.integral_sub hf'.intervalIntegrable hh'.intervalIntegrable,
    intervalIntegral.integral_const,sub_zero,one_smul,abs_one,mul_one,Real.norm_eq_abs] at hs
  exact hs

/-- The total perturbation P need not agree with the contribution p
from this root. The quadratic term q is assigned at parameter zero. -/
theorem root_variation {X Y : ℝ → E} (q : E → ℝ) (hp : Leading R J p F)
    (hr : 0 ≤ R) (hk : 3 ≤ k) (hg : 0 < g) (hδ : Order R 2 K δ)
    (hP : Order R (k-1) A P) (ht : 0 ≤ t) (ht' : t ≤ 1) (hl : ‖t • l‖ ≤ R*t)
    (hx : ∀ u ∈ Icc (0:ℝ) 1, ‖X u‖ ≤ R*t) (hy : ∀ u ∈ Icc (0:ℝ) 1, ‖Y u‖ ≤ R*t)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, ‖X u - t • l‖ ≤ B*t^2)
    (hgap : ∀ u ∈ Icc (0:ℝ) 1, g * ‖Y u-X u‖^2 ≤ u * (P (X u) - P (Y u)))
    (h₁ : ContinuousOn (fun u => δ (Y u) + p (Y u)) (Icc 0 1))
    (h₀ : ContinuousOn (fun u => δ (X u)) (Icc 0 1)) :
    |(q (Y 0) + ∫ u in (0:ℝ)..1, δ (Y u) + p (Y u)) -
      (q (X 0) + ∫ u in (0:ℝ)..1, δ (X u)) - t^k * F.diag l| ≤
      ((K + (F.bound R + J))*(A/g) + (J*R + F.bound R*B)) * t^(k+1) := by
  have he : Y 0 = X 0 := by
    have hz := hgap 0 ⟨le_rfl,zero_le_one⟩
    rw [zero_mul] at hz
    by_contra h
    exact (not_lt.mpr hz) (mul_pos hg (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) 2))
  rw [he,add_sub_add_left_eq_sub]
  apply integral_error h₁ h₀
  intro u hu
  exact hp.moved hr hk hδ ht ht' (hx u hu) (hy u hu) hl (hd u hu)
    (displacement hP hg ht ht' hu.1 hu.2 (hx u hu) (hy u hu) (hgap u hu))

end KS.Envelope
