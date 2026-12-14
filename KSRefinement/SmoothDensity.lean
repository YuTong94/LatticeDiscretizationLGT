import KSRefinement.SmoothPathBounds
import KSRefinement.TreeSeries

/-!
# Differentiating a rooted density in an arbitrary real chart

The moment loss for derivatives of the path lengths is paid once at
order n by the original exponential weight. The bound involves the ℓ¹
norm of the coefficient array, independent of the periods.
-/
noncomputable section
namespace KS.Smooth
open Axial Cover Finset Rooted
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n k : ℕ} {A a μ : ℝ}

theorem Bound.prod {I : Type} (s : Finset I) (f : I → E → ℝ)
    (h : ∀ i ∈ s, Bound n (f i) A a) :
    Bound n (fun y => ∏ i ∈ s, f i y) (A^s.card) (s.card*a) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty,card_empty,pow_zero,Nat.cast_zero,zero_mul,norm_one] using
      Bound.const (E := E) n (1:ℝ)
  | @insert i s hi ih =>
    simp only [prod_insert hi,card_insert_of_not_mem hi,pow_succ',Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((s.card:ℝ)*a)]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem monomial_bound (n k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : E → Links} {a : ℝ}, Controlled n U a → ∀ z (x : Tuple k),
        Bound n (fun y => Axial.monomial z x (U y)) B (k*6*a*(1+(rangeOf x:ℝ))) := by
  obtain ⟨B,hb,h⟩ := color_bound n
  refine ⟨B^k, one_le_pow₀ hb, ?_⟩
  intro D _ _ U c hu z x
  have hc := hu.rate
  have he (i : Fin k) (_ : i ∈ univ) : Bound n (fun y => color z (x i) (U y)) B
      (6*(1+(rangeOf x:ℝ))*c) := by
    refine (h hu z (x i)).mono le_rfl ?_
    have hi : (Cover.radius (x i):ℝ) ≤ rangeOf x := Nat.cast_le.mpr (le_radius _ _ _)
    gcongr
  have hg := Bound.prod univ (fun i y => color z (x i) (U y)) he
  rw [card_univ,Fintype.card_fin] at hg
  exact hg.mono le_rfl (by apply le_of_eq; ring)

theorem weighted_series {I : Type} (hm : 0 < μ) (r : I → ℕ) (v : Array₁ I)
    (f : I → E → ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a)
    (hf : ∀ i, Bound n (f i) A (a * (1+(r i:ℝ)))) :
    Bound n (fun y => ∑' i, v i * (weight μ r i)⁻¹ * f i y)
      (‖v‖ * (A * allowance hm n)) a := by
  let g (i : I) (y : E) := v i * (weight μ r i)⁻¹ * f i y
  let b (j : ℕ) (i : I) := |v i| * (A * allowance hm n * a^j)
  have hd (i : I) : Bound n (g i) (‖v i * (weight μ r i)⁻¹‖ * A) (a * (1+(r i:ℝ))) := by
    simpa only [zero_add] using (Bound.const (E := E) n (v i * (weight μ r i)⁻¹)).mul (hf i)
  have hc (i : I) : ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (g i) := (hd i).smooth
  have hs (j : ℕ) (_ : (j:ℕ∞) ≤ n) : Summable (b j) := (summable_array v).mul_right _
  have he (j : ℕ) (i : I) (y : E) (hj : (j:ℕ∞) ≤ n) :
      ‖iteratedFDeriv ℝ j (g i) y‖ ≤ b j i := by
    have hj' : j ≤ n := by exact_mod_cast hj
    refine ((hd i).estimate j hj' y).trans ?_
    have hw := weight_pos μ r i
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hw), mul_pow]
    calc
      _ = |v i| * (A * ((weight μ r i)⁻¹ * (1+(r i:ℝ))^j) * a^j) := by ring
      _ ≤ b j i := by
        unfold b
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ?_ hA) (pow_nonneg ha _)) (abs_nonneg _)
        rw [inv_mul_le_iff₀ hw, mul_comm]
        exact (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) hj').trans
          (allowance_bound hm n _)
  have hp := allowance_pos hm n
  refine ⟨by positivity,ha,contDiff_tsum hc hs he,?_⟩
  intro j hj y
  have hj' : (j:ℕ∞) ≤ n := by exact_mod_cast hj
  change ‖iteratedFDeriv ℝ j (fun y => ∑' i, g i y) y‖ ≤ _
  rw [iteratedFDeriv_tsum hc hs he hj']
  have hn : Summable (fun i => ‖iteratedFDeriv ℝ j (g i) y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => he j i y hj') (hs j hj')
  refine (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum (fun i => he j i y hj') (hs j hj')).trans_eq ?_)
  rw [show b j = fun i => |v i| * (A * allowance hm n * a^j) from rfl,
    tsum_mul_right, ← norm_array, ← mul_assoc ‖v‖]

theorem density_bound (hm : 0 < μ) (n k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {U : E → Links} {a : ℝ}, Controlled n U a → ∀ (v : Coeff Component k) (z : Site),
        Bound n (fun y => density μ v z (U y)) (‖v‖ * C) (k*6*a) := by
  obtain ⟨A,ha,h⟩ := monomial_bound n k
  refine ⟨A * allowance hm n, mul_pos (zero_lt_one.trans_le ha) (allowance_pos _ _),?_⟩
  intro D _ _ U c hu v z
  have hc := hu.rate
  exact weighted_series hm rangeOf v (fun i y => Axial.monomial z i (U y))
    (zero_le_one.trans ha) (by positivity) (h hu z)

end KS.Smooth
