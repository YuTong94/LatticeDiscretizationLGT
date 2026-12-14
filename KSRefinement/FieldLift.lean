import KSRefinement.TaylorForm

/-!
# Linearized fields and tensor substitution

For a bounded perturbation z in the coarse links, the rooted fine
coordinates may grow polynomially. Record the lifted field after
dividing by its allowed growth. This makes the field an element of
the Banach space on which the Taylor form is evaluated.
-/

noncomputable section
namespace KS.Rooted
open Real Finset Envelope

variable {L : Type} {r : L → ℕ} {μ n C : ℝ} {p k : ℕ} {P : L → L → ℝ}

namespace LiftBound
variable (h : LiftBound r μ n C P)

include h in
theorem action_mass (z : Ambient L) (i : L) :
    Mass (fun j => ‖P i j * z j‖) (‖z‖ * (C * loss n (r i))) := by
  refine (((h.leg i).plain.scale (norm_nonneg z)).smaller (fun _ => norm_nonneg _) ?_)
  intro j
  rw [norm_mul,Real.norm_eq_abs (P i j),mul_comm]
  exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by simp) _ _) (abs_nonneg _)

def component (p : ℕ) (r : L → ℕ) (P : L → L → ℝ) (z : Ambient L) (i : L) :=
  (growth p r i)⁻¹ * ∑' j, P i j * z j

include h in
theorem component_bound (hp : 2 ≤ p) (z : Ambient L) (i : L) :
    ‖component p r P z i‖ ≤ ‖z‖ * C * n^(-2:ℝ) := by
  have hw := growth_pos p r i
  have hc := h.constant
  have hn := zero_lt_two.trans_le h.scale
  rw [component,norm_mul,Real.norm_of_nonneg (inv_pos.mpr hw).le,inv_mul_le_iff₀ hw]
  have ha := h.action_mass z i
  refine ((norm_tsum_le_tsum_norm ha.summable).trans ha.bound).trans ?_
  have hd : (1 + (r i:ℝ))^2 ≤ growth p r i :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd (by positivity))
  unfold loss
  exact le_of_eq (by ring)

def field (hp : 2 ≤ p) (z : Ambient L) : Ambient L :=
  ⟨component p r P z,memℓp_infty ⟨‖z‖ * C * n^(-2:ℝ),by
    rintro _ ⟨i,rfl⟩
    exact h.component_bound hp z i⟩⟩

theorem field_bound (hp : 2 ≤ p) (z : Ambient L) :
    ‖h.field hp z‖ ≤ ‖z‖ * C * n^(-2:ℝ) := by
  have hc := h.constant
  have hn := zero_lt_two.trans_le h.scale
  exact lp.norm_le_of_forall_le (by positivity) (h.component_bound hp z)

theorem field_sum (hp : 2 ≤ p) (z : Ambient L) (i : L) :
    HasSum (fun j => P i j * z j) (growth p r i * h.field hp z i) := by
  change HasSum _ (growth p r i * ((growth p r i)⁻¹ * ∑' j, P i j * z j))
  rw [mul_inv_cancel_left₀ (growth_pos p r i).ne']
  exact (h.action_mass z i).summable.of_norm.hasSum

theorem row_eval (hp : 2 ≤ p) (hk : 0 < k) (x : Fin k → L) (z : Fin k → Ambient L) :
    form h.decay 0 r k ((h.rows hk).row x) z =
      (weight μ (radius r) x)⁻¹ * ∏ i, growth p r (x i) * h.field hp (z i) (x i) := by
  have hs := tensor_sum (F := fun i j => P (x i) j * z i j)
    (a := fun i => growth p r (x i) * h.field hp (z i) (x i))
    fun i => h.field_sum hp (z i) (x i)
  refine (form_sum h.decay 0 r ((h.rows hk).row x) z).unique
    ((hs.mul_left (weight μ (radius r) x)⁻¹).congr_fun ?_)
  intro y
  change matrix μ r (fun _ => P) x y * _ = _
  simp only [matrix,tensor,growth,pow_zero,one_mul,prod_mul_distrib]
  have hw := (weight_pos μ (radius r) y).ne'
  have hx := (weight_pos μ (radius r) x).ne'
  field_simp
  ring

/-- The matrix on coefficients and evaluation at the lifted field agree
on arbitrary lists of arguments, including repeated arguments. -/
theorem substitute (hp : 2 ≤ p) (hk : 0 < k) (v : Coeff L k) (z : Fin k → Ambient L) :
    form h.decay 0 r k ((h.rows hk).op v) z =
      form h.decay p r k v (fun i => h.field hp (z i)) := by
  have hs := ContinuousMultilinearMap.hasSum_eval
    (((h.rows hk).sum v).mapL (form h.decay 0 r k)) z
  refine hs.unique ((form_sum h.decay p r v _).congr_fun ?_)
  intro x
  simp only [map_smul,ContinuousMultilinearMap.smul_apply,smul_eq_mul,h.row_eval hp]

end LiftBound
end KS.Rooted
