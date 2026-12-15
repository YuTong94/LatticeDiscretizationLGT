import KSRefinement.CollarWidth

/-!
# Cutoff derivatives compared to the repaired density

A loss of three times the margin in the logarithm absorbs a first
derivative of size inverse heat time. The remaining two margins
are those used by the semigroup comparison.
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
variable {b δ K : ℝ}

def Bounded (b K : ℝ) := ∀ (j : Fin 3) (q : SU2),
    |jet j (bump b) q| ≤ K ∧ |jet j (jet j (bump b)) q| ≤ K

theorem active (hb : 0 < b) {V W : Config N}
    (h : cutoffTerm G (product b V) f e W ≠ 0) :
    Near b V W ∧ b ≤ Axial.cost (relative V W e) := by
  have hh : ¬(Axial.cost (relative V W e) < b ∨ 2*b < Axial.cost (relative V W e)) := by
    intro hc
    apply h
    unfold cutoffTerm
    rw [sum_eq_zero,mul_zero]
    intro j _
    have ht := outside hb hc j
    rw [second,first]
    simp only [ht.1,ht.2]
    ring
  simp only [not_or,not_lt] at hh
  refine ⟨fun l => ?_,hh.1⟩
  by_cases he : l = e
  · rw [he]; exact hh.2
  apply le_of_not_gt
  intro ht
  have hz : rest b V e W = 0 := prod_eq_zero (mem_erase.mpr ⟨he,mem_univ _⟩) (outer hb ht.le)
  apply h
  unfold cutoffTerm
  rw [sum_eq_zero,mul_zero]
  intro j _
  rw [second,first]
  simp only [hz]
  ring

theorem estimate {D : ℝ} (hg : 0 < G) (hK : 0 ≤ K) (hk : Bounded b K)
    (V W : Config N) (h : ∀ j, |diff e j f W| ≤ D) :
    |cutoffTerm G (product b V) f e W| ≤
      G/2 * (3 * (K + 2 * (K * D))) * (rest b V e W * exp (f W)) := by
  unfold cutoffTerm
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos (exp_pos _),abs_of_nonneg (by positivity : 0 ≤ G/2)]
  have hr := rest_nonneg b V W e
  refine le_trans (b := G/2 * exp (f W) * (3 * (rest b V e W * (K + 2 * (K * D)))))
    (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by ring_nf; exact le_rfl)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ =>
    rest b V e W * (K + 2 * (K * D))) ?_).trans_eq (by simp))
  intro j _
  have ht := hk j (relative V W e)
  rw [second,first]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hr,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ht.2 hr)
    (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left ht.1 hr)
      (h j) (abs_nonneg _) (mul_nonneg hr hK)) (by norm_num))) ?_
  exact le_of_eq (by ring)

def price (G K D δ : ℝ) := G/2 * (3 * (K + 2*(K * (D/δ))))

theorem price_nonneg {D : ℝ} (hg : 0 < G) (hk : 0 ≤ K) (hd : 0 ≤ D) (hδ : 0 < δ) :
    0 ≤ price G K D δ := by unfold price; positivity

theorem pay {D z x y : ℝ} (hg : 0 < G) (hk : 0 ≤ K) (hd : 0 ≤ D) (hδ : 0 < δ)
    (hz : 0 < z) (h : x - y ≤ -(3*δ)/z) :
    G/2 * (3 * (K + 2*(K * (D/z)))) * exp x ≤
      price G K D δ * exp (-(2*δ)/z) * exp y := by
  have he : 1 ≤ exp (δ/z) := Real.one_le_exp (by positivity)
  have hf : D/z ≤ D/δ * exp (δ/z) := by
    calc D/z = D/δ * (δ/z) := by field_simp
         _ ≤ D/δ * exp (δ/z) := mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) (by positivity)
  have hc : K + 2*(K * (D/z)) ≤ (K + 2*(K * (D/δ))) * exp (δ/z) := by
    rw [add_mul,mul_assoc 2,mul_assoc K]
    exact add_le_add (le_mul_of_one_le_right hk he)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hk) (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity : 0 ≤ G/2)) (exp_pos x).le) ?_
  rw [← mul_assoc 3,← mul_assoc (G/2),mul_assoc,← exp_add,
    mul_assoc (price ..),← exp_add]
  apply mul_le_mul_of_nonneg_left _ (price_nonneg hg hk hd hδ)
  rw [Real.exp_le_exp]
  linarith only [h,show -(3*δ)/z + δ/z = -(2*δ)/z by ring]

theorem compare {D z : ℝ} (hg : 0 < G) (w : Width d b r δ)
    (hk : 0 ≤ K) (hK : Bounded b K) (hd : 0 ≤ D) (hz : 0 < z)
    (V W Z : Config N) (e : Link N) (hs : Axial.cost (relative V Z e) ≤ 4*r)
    (h : Near b V W → b ≤ Axial.cost (relative V W e) →
      (∀ j, |diff e j f W| ≤ D/z) ∧ f W - f (Bond.take e W Z) ≤ -(3*δ)/z) :
    |cutoffTerm G (product b V) f e W| ≤ (price G K D δ * exp (-(2*δ)/z)) *
      (product b V (Bond.take e W Z) * exp (f (Bond.take e W Z))) := by
  rw [take_eq w.pos V W Z e (hs.trans w.small)]
  have hr := rest_nonneg b V W e
  by_cases hp : cutoffTerm G (product b V) f e W = 0
  · rw [hp,abs_zero]
    have := price_nonneg hg hk hd w.loss
    positivity
  obtain ⟨hne,ha⟩ := active w.pos hp
  obtain ⟨hf,hdiff⟩ := h hne ha
  refine (estimate hg hk hK V W hf).trans ?_
  rw [mul_left_comm _ (rest ..),mul_left_comm (price .. * _) (rest ..)]
  exact mul_le_mul_of_nonneg_left (pay hg hk hd w.loss hz hdiff) hr

end Collar
end KS.Microscopic
