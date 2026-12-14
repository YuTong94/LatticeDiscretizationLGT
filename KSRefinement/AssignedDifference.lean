import KSRefinement.AssignedBounds
import KSRefinement.TaylorForm

/-!
# A bilinear difference estimate for the Gaussian assignment

The constants depend on the slab aspect and polynomial degree.
Both inputs may grow polynomially on the covering lattice.
-/
noncomputable section
namespace KS.SlabTime
open Real
open Cover (Edge Field edgeRadius damped Tempered)

variable {A B : Field} {c M : ℝ} {m : ℕ}

def polynomialCost (hc : 0 < c) (p : ℕ) :=
  Rooted.allowance (half_pos (exponent_pos hc)) p *
    ∑' e : Edge, exp (-(exponent c/2) * edgeRadius e)

theorem polynomialCost_nonneg (hc : 0 < c) (p : ℕ) : 0 ≤ polynomialCost hc p :=
  mul_nonneg (Rooted.allowance_pos _ _).le (tsum_nonneg fun _ => (exp_pos _).le)

theorem polynomial_estimate (hc : 0 < c) (p : ℕ) (hm : 0 ≤ M)
    (h : ∀ e, |A e| ≤ M * (1+(edgeRadius e:ℝ))^p) :
    sizeAtRoot c A ≤ polynomialCost hc p * M := by
  have hr := half_pos (exponent_pos hc)
  let D := Rooted.allowance hr p
  let f := fun e : Edge => M * D * exp (-(exponent c/2) * edgeRadius e)
  have hf : Summable f := (Cover.summable_volume hr).mul_left _
  have he (e : Edge) : damped (exponent c) A e ≤ f e := by
    refine (mul_le_mul_of_nonneg_right ((h e).trans (mul_le_mul_of_nonneg_left
      (Rooted.allowance_bound hr p (edgeRadius e)) hm)) (exp_pos _).le).trans_eq ?_
    change M * (D * exp _) * exp _ = M * D * exp _
    rw [← mul_assoc,mul_assoc (M*D),← exp_add]
    congr 2
    ring
  have ha : Summable (damped (exponent c) A) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (exp_pos _).le) he hf
  refine (ha.tsum_le_tsum he hf).trans_eq ?_
  rw [polynomialCost]
  unfold f D
  rw [tsum_mul_left]
  ring

theorem size_product (hc : 0 < c) (ha : Tempered A) (hb : Tempered B) :
    HasSum (fun e : Edge × Edge => damped (exponent c) A e.1 * damped (exponent c) B e.2)
      (sizeAtRoot c A * sizeAtRoot c B) := by
  have hu := ha.summable (exponent_pos hc)
  have hv := hb.summable (exponent_pos hc)
  exact hu.hasSum.mul hv.hasSum (summable_mul_of_summable_norm hu.norm hv.norm)

theorem pair_difference (hc : Short c) (hm : 0 < m) (A B : Field) (a b : Edge) :
    |rooted m c 0 a b * (A a * A b) - rooted m c 0 a b * (B a * B b)| ≤
      densityCost c *
        (damped (exponent c) (A-B) a * damped (exponent c) A b +
          damped (exponent c) B a * damped (exponent c) (A-B) b) := by
  rw [← mul_sub,abs_mul,show A a * A b - B a * B b =
    (A a - B a) * A b + B a * (A b - B b) by ring]
  refine (mul_le_mul (rooted_bound hc hm 0 a b) (abs_add_le _ _) (abs_nonneg _)
    ((abs_nonneg _).trans (rooted_bound hc hm 0 a b))).trans_eq ?_
  simp only [damped,edgeRadius,Pi.sub_apply,sub_zero,mul_add,exp_add,abs_mul]
  ring

theorem assigned_difference (hc : Short c) (hm : 0 < m) (ha : Tempered A) (hb : Tempered B) :
    |assigned m c 0 A - assigned m c 0 B| ≤
      densityCost c * (sizeAtRoot c (A-B) * sizeAtRoot c A +
        sizeAtRoot c B * sizeAtRoot c (A-B)) := by
  have he := (assigned_sum hc hm ha).sub (assigned_sum hc hm hb)
  have hh := ((size_product hc.1 (ha.sub hb) ha).add
    (size_product hc.1 hb (ha.sub hb))).mul_left (densityCost c)
  refine abs_le.mpr ⟨hasSum_le (fun p => ?_) hh.neg he,hasSum_le (fun p => ?_) he hh⟩
  · exact (abs_le.mp (pair_difference hc hm A B p.1 p.2)).1
  exact (abs_le.mp (pair_difference hc hm A B p.1 p.2)).2

end KS.SlabTime
