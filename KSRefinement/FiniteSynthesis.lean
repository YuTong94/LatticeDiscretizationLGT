import KSRefinement.DistinctAliases

/-!
# Parseval for a real field presented by complex coefficients

The second field can be synthesized with an arbitrary real multiplier.
No reality condition on that synthesis is required. The first field is
real, so only the real part of the second synthesis contributes.
-/
noncomputable section
namespace KS.Modes
open Finset
open scoped ComplexConjugate Classical

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]

def synth (e : I → Characters G) (a : I → ℂ) (z : G) := ∑ i, e i z * a i

theorem extract {e : I → Characters G} (he : Function.Injective e) (a : I → ℂ) (j : I) :
    ∑ z, conj (e j z) * synth e a z = (Fintype.card G : ℂ) * a j := by
  simp only [synth,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,orthogonal,he.eq_iff,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem synth_injective {e : I → Characters G} (he : Function.Injective e) :
    Function.Injective (synth e) := by
  intro a b hab
  funext j
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne' : (Fintype.card G:ℂ) ≠ 0)
  rw [← extract he,← extract he,hab]

theorem parseval {e : I → Characters G} (he : Function.Injective e) (a b : I → ℂ) :
    ∑ z, conj (synth e a z) * synth e b z =
      (Fintype.card G : ℂ) * ∑ i, conj (a i) * b i := by
  have hh (z : G) : conj (synth e a z) * synth e b z =
      ∑ i, conj (a i) * (conj (e i z) * synth e b z) := by
    unfold synth
    rw [map_sum,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [map_mul,mul_comm (conj _),mul_assoc]
  simp_rw [hh]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,extract he,mul_left_comm]

theorem parseval_weight {e : I → Characters G} (he : Function.Injective e)
    {a : I → ℂ} {f : G → ℝ} (ha : ∀ z, synth e a z = (f z:ℂ)) (p : I → ℝ) :
    (∑ z, (∑ i, p i * (a i * e i z).re) * f z) =
      (Fintype.card G : ℝ) * ∑ i, p i * ‖a i‖^2 := by
  have hh := congrArg Complex.re (parseval he a (fun i => (p i:ℂ) * a i))
  have hw (i : I) : conj (a i) * ((p i:ℂ) * a i) = ↑(p i * ‖a i‖^2) := by
    rw [mul_left_comm,mul_comm (conj _),Complex.mul_conj,← Complex.sq_norm,
      Complex.ofReal_mul]
  have hl (z : G) : (conj (synth e a z) * synth e (fun i => (p i:ℂ) * a i) z).re =
      (∑ i, p i * (a i * e i z).re) * f z := by
    rw [ha,Complex.conj_ofReal,mul_comm,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero,synth,Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm,mul_comm (e i z),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
  simpa only [Complex.re_sum,hl,hw,← Complex.ofReal_sum,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,Complex.ofReal_re] using hh

theorem parseval_square {e : I → Characters G} (he : Function.Injective e)
    {a : I → ℂ} {f : G → ℝ} (ha : ∀ z, synth e a z = (f z:ℂ)) :
    ∑ z, (f z)^2 = (Fintype.card G : ℝ) * ∑ i, ‖a i‖^2 := by
  have he' (z : G) : ∑ i, (a i * e i z).re = f z := by
    simpa only [synth,Complex.re_sum,mul_comm (a _),Complex.ofReal_re] using
      congrArg Complex.re (ha z)
  simpa only [one_mul,he',sq] using parseval_weight he ha (fun _ => 1)

end KS.Modes
