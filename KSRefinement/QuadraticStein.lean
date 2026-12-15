import KSRefinement.EvenMoments

/-!
# Stein identity for a quadratic polynomial with zero diagonal

The coefficient array need not be symmetric. The derivative is the
sum of the row and column contractions. The diagonal condition
removes the undifferentiated power of the polynomial.
-/
noncomputable section
namespace KS.Shell.Chaos
open MeasureTheory Finset Real
open scoped Classical NNReal
variable {J : Type} [Fintype J] {p m : ℕ} {a b c D V : ℝ}

def col (A : J → Row J) (i : J) : Row J := fun j => A j i

def form (A : J → Row J) (x : Row J) := ∑ i, x i * pair (A i) x
def mass (A : J → Row J) := ∑ i, squares (A i)

theorem mass_nonneg (A : J → Row J) : 0 ≤ mass A :=
  sum_nonneg fun _ _ => squares_nonneg _

theorem col_mass (A : J → Row J) : mass (col A) = mass A := by
  unfold mass squares col
  exact sum_comm

theorem form_moments (A : J → Row J) : Moments (law J 1) (form A) :=
  Moments.sum (g := fun i x => x i * pair (A i) x) univ
    fun i => (moments_coord _ i).mul (moments_pair _ _)

theorem form_deriv (A : J → Row J) (x : Row J) :
    HasFDerivAt (form A) (∑ i, (x i • plane (A i) +
      pair (A i) x • (ContinuousLinearMap.proj i : Row J →L[ℝ] ℝ))) x := by
  exact HasFDerivAt.sum (u := univ) (A := fun i z => z i * pair (A i) z) fun i _ =>
    (ContinuousLinearMap.proj i : Row J →L[ℝ] ℝ).hasFDerivAt.mul (pair_deriv (A i) x)

theorem plane_coord (w : Row J) (i : J) : plane w (Pi.single i 1) = w i := by
  simp [plane_read,pair,Pi.single_apply]

theorem form_coord (A : J → Row J) (x : Row J) (i : J) :
    fderiv ℝ (form A) x (Pi.single i 1) = pair (col A i) x + pair (A i) x := by
  rw [(form_deriv A x).fderiv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,plane_coord,ContinuousLinearMap.proj_apply,
    sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_comm ..
  simp [Pi.single_apply]

def multiplier (A : J → Row J) (i : J) (p : ℕ) (x : Row J) :=
  pair (A i) x * form A x ^ (p+1)

def cross (A : J → Row J) (i : J) (x : Row J) :=
  pair (A i) x * (pair (col A i) x + pair (A i) x)

theorem cross_moments (A : J → Row J) (i : J) : Moments (law J 1) (cross A i) :=
  (moments_pair 1 (A i)).mul ((moments_pair 1 (col A i)).add (moments_pair 1 (A i)))

theorem multiplier_deriv (A : J → Row J) (i : J) (p : ℕ) (x : Row J) :
    HasFDerivAt (multiplier A i p) (pair (A i) x •
      ((((p:ℝ)+1) * form A x ^ p) • fderiv ℝ (form A) x) +
        form A x ^ (p+1) • plane (A i)) x :=
  (pair_deriv (A i) x).mul (power_deriv (form_deriv A x).differentiableAt.hasFDerivAt _)

theorem multiplier_coord (A : J → Row J) (i : J) (hi : A i i = 0) (p : ℕ) (x : Row J) :
    fderiv ℝ (multiplier A i p) x (Pi.single i 1) =
      ((p:ℝ)+1) * (cross A i x * form A x ^ p) := by
  rw [(multiplier_deriv A i p x).fderiv,ContinuousLinearMap.add_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,plane_coord,hi,form_coord,cross]
  ring

theorem multiplier_moments (A : J → Row J) (i : J) (p : ℕ) :
    Moments (law J 1) (multiplier A i p) :=
  (moments_pair _ _).mul (moments_pow (form_moments A) (p+1))

theorem multiplier_stein (A : J → Row J) (i : J) (hi : A i i = 0) (p : ℕ) :
    (∫ x, x i * multiplier A i p x ∂law J 1) =
      ((p:ℝ)+1) * ∫ x, cross A i x * form A x ^ p ∂law J 1 := by
  have hm := multiplier_moments A i p
  have hd : Integrable (fun x => fderiv ℝ (multiplier A i p) x (Pi.single i 1)) (law J 1) := by
    simp_rw [multiplier_coord A i hi]
    exact ((cross_moments A i).mul (moments_pow (form_moments A) p)).integrable.const_mul _
  rw [ibp_free (t := 1) one_ne_zero i _ (fun x => (multiplier_deriv A i p x).differentiableAt)
    hm.integrable ((moments_coord _ i).mul hm).integrable hd]
  simp_rw [multiplier_coord A i hi]
  rw [NNReal.coe_one,one_mul,integral_const_mul]

theorem form_stein (A : J → Row J) (ha : ∀ i, A i i = 0) (p : ℕ) :
    (∫ x, form A x ^ (p+2) ∂law J 1) =
      ((p:ℝ)+1) * ∑ i, ∫ x, cross A i x * form A x ^ p ∂law J 1 := by
  have he (x : Row J) : form A x ^ (p+2) = ∑ i, x i * multiplier A i p x := by
    rw [pow_succ' _ (p+1)]
    conv_lhs => lhs; unfold form
    simp only [sum_mul,multiplier,mul_assoc]
  simp_rw [he]
  rw [integral_finset_sum _ (fun i _ => ((moments_coord _ i).mul
    (multiplier_moments A i p)).integrable),mul_sum]
  exact sum_congr rfl fun i _ => multiplier_stein A i (ha i) p

end KS.Shell.Chaos
