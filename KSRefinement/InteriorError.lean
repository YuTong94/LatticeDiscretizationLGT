import KSRefinement.RectangularDecay

/-!
# Boundary errors with an interior exponential weight

The weight is one outside a chosen ball. Moving the weight through a
matrix product uses the ordinary exponential row norm on that lattice.
The second index of an error matrix can live on a different lattice.
-/
noncomputable section
namespace KS.Decay
open Real Finset Matrix
open scoped Matrix

variable {I J K Z : Type} [PseudoMetricSpace Z] {p : I → Z} {q : J → Z} {z : Z}
    {R r η θ C D : ℝ} {x x' : I → ℝ} {A A' : Matrix I J ℝ} {B : Matrix J K ℝ}

def clearance (z : Z) (R : ℝ) (x : Z) := max 0 (R - dist z x)

theorem clearance_nonneg (z : Z) (R : ℝ) (x : Z) : 0 ≤ clearance z R x := le_max_left ..

theorem clearance_outside {x : Z} (h : R ≤ dist z x) : clearance z R x = 0 :=
  max_eq_left (sub_nonpos.mpr h)

theorem clearance_le (z : Z) (R : ℝ) (x y : Z) :
    clearance z R x ≤ dist x y + clearance z R y := by
  apply max_le (add_nonneg dist_nonneg (clearance_nonneg ..))
  linarith [dist_triangle z x y,show R - dist z y ≤ clearance z R y from le_max_right ..]

def innerWeight (z : Z) (R η : ℝ) (x : Z) := exp (η * clearance z R x)

theorem innerWeight_pos (z : Z) (R η : ℝ) (x : Z) : 0 < innerWeight z R η x := exp_pos _

theorem innerWeight_one (z : Z) (R : ℝ) (hη : 0 ≤ η) (x : Z) : 1 ≤ innerWeight z R η x :=
  one_le_exp (mul_nonneg hη (clearance_nonneg ..))

theorem innerWeight_mono (z : Z) (hη : 0 ≤ η) (ht : η ≤ θ) (hr : r ≤ R) (x : Z) :
    innerWeight z r η x ≤ innerWeight z R θ x :=
  exp_le_exp.mpr (mul_le_mul ht (max_le_max le_rfl (sub_le_sub_right hr _))
    (clearance_nonneg ..) (hη.trans ht))

theorem innerWeight_move (z : Z) (R : ℝ) (hη : 0 ≤ η) (ht : η ≤ θ) (x y : Z) :
    innerWeight z R η x ≤ exp (θ * dist x y) * innerWeight z R η y := by
  rw [innerWeight,innerWeight,← exp_add,exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (clearance_le z R x y) hη).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right ht dist_nonneg) le_rfl

theorem innerWeight_bound {x : Z} {v : ℝ} (h : innerWeight z R η x * |v| ≤ C) :
    |v| ≤ C * exp (-η * clearance z R x) := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact h

def InteriorError (p : I → Z) (z : Z) (R η C : ℝ) (x : I → ℝ) :=
  ∀ i, innerWeight z R η (p i) * |x i| ≤ C

namespace InteriorError

theorem error (h : InteriorError p z R η C x) (i : I) :
    |x i| ≤ C * exp (-η * clearance z R (p i)) :=
  innerWeight_bound (h i)

theorem add (h : InteriorError p z R η C x) (g : InteriorError p z R η D x') :
    InteriorError p z R η (C+D) (x+x') := fun i =>
  (mul_le_mul_of_nonneg_left (abs_add_le _ _) (innerWeight_pos _ _ _ _).le).trans
    (by rw [mul_add]; exact add_le_add (h i) (g i))

theorem sub (h : InteriorError p z R η C x) (g : InteriorError p z R η D x') :
    InteriorError p z R η (C+D) (x-x') := fun i =>
  (mul_le_mul_of_nonneg_left (abs_sub _ _) (innerWeight_pos _ _ _ _).le).trans
    (by rw [mul_add]; exact add_le_add (h i) (g i))

theorem weaken (h : InteriorError p z R θ C x) (hη : 0 ≤ η) (ht : η ≤ θ) (hr : r ≤ R)
    (hc : C ≤ D) : InteriorError p z r η D x := fun i =>
  (mul_le_mul_of_nonneg_right (innerWeight_mono z hη ht hr (p i)) (abs_nonneg _)).trans
    ((h i).trans hc)

theorem mulVec [Fintype J] {w : J → ℝ} (h : InteriorError q z R η D w)
    (ha : ExpRows p q θ C A) (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) :
    InteriorError p z R η (C*D) (A *ᵥ w) := by
  intro i
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _)
    (innerWeight_pos _ _ _ _).le).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hd))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (innerWeight_move z R hη ht (p i) (q j))
    (by positivity : 0 ≤ |A i j| * |w j|)).trans ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_left (h j) (by positivity)

end InteriorError

variable [Fintype J]

def InteriorRows (p : I → Z) (z : Z) (R η C : ℝ) (A : Matrix I J ℝ) :=
  ∀ i, innerWeight z R η (p i) * ∑ j, |A i j| ≤ C

namespace InteriorRows

theorem row (h : InteriorRows p z R η C A) (i : I) :
    ∑ j, |A i j| ≤ C * exp (-η * clearance z R (p i)) := by
  rw [neg_mul,exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]
  exact h i

theorem entry (h : InteriorRows p z R η C A) (i : I) (j : J) :
    |A i j| ≤ C * exp (-η * clearance z R (p i)) :=
  (single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (h.row i)

theorem weaken (h : InteriorRows p z R θ C A) (hη : 0 ≤ η) (ht : η ≤ θ) (hr : r ≤ R)
    (hc : C ≤ D) : InteriorRows p z r η D A := fun i =>
  (mul_le_mul_of_nonneg_right (innerWeight_mono z hη ht hr (p i))
    (sum_nonneg fun _ _ => abs_nonneg _)).trans ((h i).trans hc)

theorem add (h : InteriorRows p z R η C A) (g : InteriorRows p z R η D A') :
    InteriorRows p z R η (C+D) (A+A') := by
  intro i
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => abs_add_le (A i j) (A' i j))
    (innerWeight_pos _ _ _ _).le).trans ?_
  rw [sum_add_distrib,mul_add]
  exact add_le_add (h i) (g i)

theorem neg (h : InteriorRows p z R η C A) : InteriorRows p z R η C (-A) := by
  intro i
  simpa only [Matrix.neg_apply,abs_neg] using! h i

theorem smul (h : InteriorRows p z R η C A) (s : ℝ) :
    InteriorRows p z R η (|s| * C) (s • A) := by
  intro i
  simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem apply (h : InteriorRows p z R η C A) {w : J → ℝ} (hw : ‖w‖ ≤ D) :
    InteriorError p z R η (C*D) (A *ᵥ w) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) ((norm_nonneg _).trans hw))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (innerWeight_pos ..).le
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,← Real.norm_eq_abs (w j)]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm w j).trans hw) (abs_nonneg _)

variable [Fintype K]

theorem left (h : InteriorRows q z R η D B) (ha : ExpRows p q θ C A)
    (hη : 0 ≤ η) (ht : η ≤ θ) (hd : 0 ≤ D) :
    InteriorRows p z R η (C*D) (A*B) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hd)
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j)
    (mul_nonneg (exp_pos _).le (abs_nonneg _)))
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (innerWeight_pos ..).le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (innerWeight_move z R hη ht (p i) (q j))
    (by positivity : 0 ≤ |A i j| * |B j k|)).trans ?_
  rw [mul_mul_mul_comm]

theorem right (h : InteriorRows p z R η C A) (hb : ∀ j, ∑ k, |B j k| ≤ D) (hd : 0 ≤ D) :
    InteriorRows p z R η (C*D) (A*B) := by
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) hd)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (innerWeight_pos ..).le
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _))
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [abs_mul,le_refl]

end InteriorRows
end KS.Decay
