import KSRefinement.CollarBump

/-!
# The product cutoff and its single-link derivatives

The product on all other links is unchanged along the differentiated
circle. This factor will cancel exactly when comparing densities.
-/
noncomputable section
namespace KS.Microscopic
open Wilson Energy Real MeasureTheory Function Filter Topology Finset Cube Set Metric
open Hamiltonian Hamiltonian.Poly
open scoped Classical ENNReal NNReal
set_option synthInstance.maxSize 2048
variable {N : ℕ} [NeZero N] {G a c t r d R C : ℝ}

variable {f g : Config N → ℝ} {e : Link N} {j : Fin 3}

namespace Collar
variable {b : ℝ}

def relative (V W : Config N) (e : Link N) := W e.1 e.2 * (V e.1 e.2)⁻¹

omit [NeZero N] in
theorem cost_relative (V W : Config N) (e : Link N) :
    Axial.cost (relative V W e) = Micro.localCost V W e.1 e.2 := by
  unfold Micro.localCost
  rw [← Micro.q_right _ _ (V e.1 e.2)⁻¹,mul_inv_cancel]
  simp [Micro.q,relative]

omit [NeZero N] in
theorem relative_cont (V : Config N) (e : Link N) : Continuous (fun W => relative V W e) :=
  ((continuous_apply e.2).comp (continuous_apply e.1)).fun_mul continuous_const

def product (b : ℝ) (V W : Config N) : ℝ := ∏ e : Link N, bump b (relative V W e)

def rest (b : ℝ) (V : Config N) (e : Link N) (W : Config N) : ℝ :=
  ∏ l ∈ Finset.univ.erase e, bump b (relative V W l)

theorem factor (b : ℝ) (V W : Config N) (e : Link N) :
    product b V W = rest b V e W * bump b (relative V W e) :=
  (prod_erase_mul _ _ (mem_univ e)).symm

theorem nonneg (b : ℝ) (V W : Config N) : 0 ≤ product b V W :=
  prod_nonneg fun _ _ => smoothTransition.nonneg _

theorem rest_nonneg (b : ℝ) (V W : Config N) (e : Link N) : 0 ≤ rest b V e W :=
  prod_nonneg fun _ _ => smoothTransition.nonneg _

theorem one (hb : 0 < b) (V W : Config N) (h : ∀ e, Axial.cost (relative V W e) ≤ b) :
    product b V W = 1 := prod_eq_one fun e _ => inner hb (h e)

theorem prod_cont (b : ℝ) (V : Config N) : Continuous (product b V) :=
  continuous_finsetProd _ fun e _ =>
    (smooth b 0).continuous.comp (continuous_subtypeVal.comp (relative_cont V e))

theorem rest_cont (b : ℝ) (V : Config N) (e : Link N) : Continuous (rest b V e) :=
  continuous_finsetProd _ fun l _ =>
    (smooth b 0).continuous.comp (continuous_subtypeVal.comp (relative_cont V l))

theorem rest_turn (b : ℝ) (V W : Config N) (e : Link N) (j : Fin 3) (z : ℝ) :
    rest b V e (turn e j z W) = rest b V e W := by
  refine prod_congr rfl fun l hl => ?_
  simp only [relative,turn,ite_eq_right (mem_erase.mp hl).1]

theorem rest_take (b : ℝ) (V W Z : Config N) (e : Link N) :
    rest b V e (Bond.take e W Z) = rest b V e W := by
  refine prod_congr rfl fun l hl => ?_
  simp only [relative,Bond.take,ite_eq_right (mem_erase.mp hl).1]

theorem take_eq (hb : 0 < b) (V W Z : Config N) (e : Link N)
    (h : Axial.cost (relative V Z e) ≤ b) :
    product b V (Bond.take e W Z) = rest b V e W := by
  rw [factor _ _ _ e,rest_take,show relative V (Bond.take e W Z) e = relative V Z e by
    simp [relative,Bond.take],inner hb h,mul_one]

omit [NeZero N] in
theorem turn_relative (V W : Config N) (e : Link N) (j : Fin 3) (z : ℝ) :
    (relative V (turn e j z W) e : Q) = circle j z * (relative V W e : Q) := by
  simp only [relative,turn,ite_true,mul_assoc,Submonoid.coe_mul]

theorem turn_deriv (b : ℝ) (V W : Config N) (e : Link N) (j : Fin 3) {F : Q → ℝ}
    (h : ContDiff ℝ 1 F) :
    HasDerivAt (fun z => rest b V e (turn e j z W) * F (relative V (turn e j z W) e))
      (rest b V e W * jet j F (relative V W e)) 0 := by
  simp only [rest_turn,turn_relative]
  exact (turn_jet j h (relative V W e)).const_mul _

theorem first (b : ℝ) (V : Config N) (e : Link N) (j : Fin 3) :
    diff e j (product b V) =
      fun W => rest b V e W * jet j (bump b) (relative V W e) := by
  funext W
  simp only [diff,factor _ _ _ e]
  exact (turn_deriv b V W e j (smooth b 1)).deriv

theorem second (b : ℝ) (V : Config N) (e : Link N) (j : Fin 3) :
    diff e j (diff e j (product b V)) =
      fun W => rest b V e W * jet j (jet j (bump b)) (relative V W e) := by
  rw [first]
  funext W
  exact (turn_deriv b V W e j (smooth_jet j (smooth b) 1)).deriv

theorem regular (b : ℝ) (V : Config N) : Regular (product b V) := by
  refine ⟨prod_cont _ _,fun e j => ?_,fun e j => ?_,fun e j W => ?_,fun e j W => ?_⟩
  · rw [first]
    exact (rest_cont b V e).mul ((smooth_jet j (smooth b) 0).continuous.comp
      (continuous_subtypeVal.comp (relative_cont V e)))
  · rw [second]
    exact (rest_cont b V e).mul ((smooth_jet j (smooth_jet j (smooth b)) 0).continuous.comp
      (continuous_subtypeVal.comp (relative_cont V e)))
  · simp only [factor _ _ _ e]
    exact (turn_deriv b V W e j (smooth b 1)).differentiableAt
  · rw [first]
    exact (turn_deriv b V W e j (smooth_jet j (smooth b) 1)).differentiableAt

end Collar
end KS.Microscopic
