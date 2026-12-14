import KSRefinement.DyadicSymbol

/-!
# Restriction versus one dyadic tent average
-/

noncomputable section
namespace KS.Dyadic
open Fiber Grouping Finset Real

variable {N : ℕ} {c : ℝ}

theorem product_error {a b x y : ℂ} {A D E : ℝ}
    (ha : ‖a‖ ≤ A)
    (hd : N * ‖a-y‖ ≤ D) (he : N * ‖b-x‖ ≤ E)
    {B : ℝ} (hx : ‖x‖ ≤ B) :
    N * ‖a*b - y*x‖ ≤ A * E + D * B := by
  rw [show a*b-y*x = a*(b-x)+(a-y)*x by ring]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg N)).trans ?_
  rw [norm_mul,norm_mul,mul_add,mul_left_comm,← mul_assoc _ _ ‖x‖]
  exact add_le_add (mul_le_mul ha he (by positivity) ((norm_nonneg _).trans ha))
    (mul_le_mul hd hx (norm_nonneg _) ((by positivity : 0 ≤ N * ‖a-y‖).trans hd))

theorem product_one {a b : ℂ} {D E : ℝ}
    (ha : ‖a‖ ≤ 1) (hd : N * ‖a-1‖ ≤ D) (he : N * ‖b-1‖ ≤ E) :
    N * ‖a*b-1‖ ≤ D+E := by
  simpa only [one_mul,mul_one,add_comm] using
    product_error ha hd he (norm_one (α := ℂ)).le

theorem sum_error {I : Type} [Fintype I] (f : I → ℂ) (g : I → ℝ)
    (h : ∀ i, N * ‖f i‖ ≤ g i) :
    N * ‖∑ i, f i‖ ≤ ∑ i, g i := by
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg N)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ => h i

theorem triple_error {f : Dir → ℂ} {B : ℝ} (h : ∀ i, N * ‖f i‖ ≤ B) :
    N * ‖∑ i, f i‖ ≤ 3 * B := by
  simpa [Dir] using sum_error f (fun _ => B) h

variable (θ : Momentum) (m : Alias N) (l : Alias 2)

theorem vertex_error (hN : 0 < N) :
    N * ‖(vertex θ m l:ℂ)-1‖ ≤ 6 * bump θ (join m l) := by
  let a := fun i => (‖box θ m l i‖:ℂ)
  have ha (i : Dir) : ‖a i‖ ≤ 1 := by
    simpa [a] using box_le θ m l i
  have hd (i : Dir) : N * ‖a i - 1‖ ≤ bump θ (join m l) := by
    refine le_trans ?_ (box_error θ m l hN i)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [show a i - 1 = ((‖box θ m l i‖ - 1:ℝ):ℂ) by simp [a],Complex.norm_real,
      Real.norm_eq_abs,← norm_one (α := ℂ)]
    exact abs_norm_sub_norm_le _ _
  have he (i : Dir) : N * ‖a i ^ 2 - 1‖ ≤ 2 * bump θ (join m l) := by
    rw [sq,two_mul]
    exact product_one (ha i) (hd i) (hd i)
  have hu (i : Dir) : ‖a i ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ha i)
  have hv : (vertex θ m l:ℂ) = a 0 ^ 2 * a 1 ^ 2 * a 2 ^ 2 := by
    simp only [vertex,Tent.vertex,Fin.prod_univ_three,Tent.tent,Complex.ofReal_mul,
      Complex.ofReal_pow]
    rfl
  rw [hv,mul_assoc]
  exact (product_one (hu 0) (he 0) (product_one (hu 1) (he 1) (he 2))).trans_eq (by ring)

theorem link_error (hN : 0 < N) (i : Dir) :
    N * ‖link θ m l i-1‖ ≤ 7 * bump θ (join m l) := by
  have hv : ‖(vertex θ m l:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_of_nonneg (vertex_nonneg _ _ _)]
    exact vertex_le _ _ _
  exact (product_one hv (vertex_error θ m l hN) (box_error θ m l hN i)).trans_eq (by ring)

def projected (θ : Momentum) (Y : Links (2*N)) : Links N :=
  eu fun e => field θ Y e.1 e.2

def restrict (Y : Links (2*N)) : Links N :=
  eu fun e => ∑ t : Alias 2, Y (join e.1 t,e.2)

theorem projected_apply (Y : Links (2*N)) (i : Dir) :
    projected θ Y (m,i) = ∑ t, link θ m t i * Y (join m t,i) := by
  simp only [projected,eu_apply,Grouping.field,L_apply,group_apply,link]

theorem restrict_apply (Y : Links (2*N)) (i : Dir) :
    restrict Y (m,i) = ∑ t : Alias 2, Y (join m t,i) := rfl

theorem L_projected (hN : 0 < N) (Y : Links (2*N)) :
    L N θ (projected θ Y) = L (2*N) θ Y := by
  apply PiLp.ext
  intro i
  rw [L_apply,L_apply,sum_join]
  apply sum_congr rfl
  intro k _
  simp only [projected_apply,link_join (by decide : 0 < 2) hN,mul_sum,link]
  exact sum_congr rfl fun _ _ => by ring

end KS.Dyadic
