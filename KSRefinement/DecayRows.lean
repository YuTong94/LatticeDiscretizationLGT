import KSRefinement.TrialDecay

/-!
# Gradient, Hessian and higher derivative rows from two-slot estimates
-/
noncomputable section
namespace KS.Flat
open Decay Finset Real Block
open scoped Classical Matrix

variable {I Z : Type} [Fintype I] [DecidableEq I] [PseudoMetricSpace Z]
  {p : I → Z} {n : ℕ} {η C G D : ℝ} {f : (I → ℝ) → ℝ} {x : I → ℝ}

theorem unit_norm (i : I) : ‖unit i‖ = 1 := by rw [unit,Pi.norm_single,norm_one]

def gradVec (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) := fderiv ℝ f x (unit i)

theorem SlotDecay.grad (h : SlotDecay p η C 1 f x) (hc : 0 ≤ C) : ‖gradVec f x‖ ≤ C := by
  refine (pi_norm_le_iff_of_nonneg hc).mpr fun i => ?_
  simpa only [gradVec,iteratedFDeriv_one_apply,dist_self,mul_zero,exp_zero,
    unit_norm,prod_const_one,mul_one] using h (fun _ => unit i) 0 0 i i rfl rfl

omit [DecidableEq I] in
theorem rows_of_entries {M : Matrix I I ℝ} (hg : GrowthAt p η G) (hc : 0 ≤ C)
    (he : ∀ i j, |M i j| ≤ C * exp (-(2*η)*dist (p i) (p j))) :
    ExpRows p p η (C*G) M := by
  intro i
  refine (sum_le_sum (g := fun j => C * exp (-η * dist (p i) (p j))) ?_).trans ?_
  · intro j _
    refine (mul_le_mul_of_nonneg_left (he i j) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm,← exp_add]
    congr 2
    ring
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (hg _) hc

theorem SlotDecay.matrix (h : SlotDecay p (2*η) C n f x)
    (hc : 0 ≤ C) (hg : GrowthAt p η G)
    (a b : Fin n) (m : I → I → Fin n → (I → ℝ)) (ha : ∀ i j, m i j a = unit i)
    (hb : ∀ i j, m i j b = unit j) (hd : 0 ≤ D) (hm : ∀ i j, ∏ l, ‖m i j l‖ ≤ D) :
    ExpRows p p η (C*D*G) (Matrix.of (fun i j => iteratedFDeriv ℝ n f x (m i j))) := by
  refine rows_of_entries hg (mul_nonneg hc hd) fun i j => ?_
  rw [Matrix.of_apply,← Real.norm_eq_abs,mul_right_comm C]
  exact (h _ a b i j (ha i j) (hb i j)).trans
    (mul_le_mul_of_nonneg_left (hm i j) (by positivity))

theorem SlotDecay.hessian_rows (h : SlotDecay p (2*η) C 2 f x)
    (hc : 0 ≤ C) (hg : GrowthAt p η G) : ExpRows p p η (C*G) (hessian f x) := by
  refine rows_of_entries hg hc fun i j => ?_
  have he := h ![unit i,unit j] 0 1 i j rfl rfl
  simpa only [hessian,iteratedFDeriv_two_apply,Fin.prod_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,unit_norm,mul_one,Real.norm_eq_abs] using he

/-- Pin one of the n+1 entries. The budget does not depend on the
point of evaluation. -/
def entry (n : ℕ) (f : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) (j : Fin n → I) :=
  iteratedFDeriv ℝ (n+1) f x (Fin.cons (unit i) (fun l => unit (j l)))

theorem SlotDecay.product (h : SlotDecay p ((n:ℝ)*η) C (n+1) f x) (hη : 0 ≤ η)
    (hc : 0 ≤ C) (i : I) (j : Fin n → I) :
    |entry n f x i j| ≤ C * ∏ l, exp (-η*dist (p i) (p (j l))) := by
  let m : Fin (n+1) → (I → ℝ) := Fin.cons (unit i) fun l => unit (j l)
  have hu (a) : ‖m a‖ = 1 := by
    cases a using Fin.cases <;> simp [m,unit_norm]
  have he (a : Fin (n+1)) (b : I) (hb : m a = unit b) :
      |entry n f x i j| ≤ C * exp (-(n*η)*dist (p i) (p b)) := by
    simpa only [hu,prod_const_one,mul_one,Real.norm_eq_abs] using! h m 0 a i b rfl hb
  by_cases hn : n = 0
  · subst n
    simpa using he 0 i rfl
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun l => dist (p i) (p (j l))) univ_nonempty
  refine (he a.succ (j a) (by simp [m])).trans (mul_le_mul_of_nonneg_left ?_ hc)
  rw [← Real.exp_sum,exp_le_exp]
  refine le_trans ?_ (sum_le_sum (f := fun _ => -η*dist (p i) (p (j a)))
    (fun l hl => mul_le_mul_of_nonpos_left (ha _ hl) (neg_nonpos.mpr hη)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end KS.Flat
