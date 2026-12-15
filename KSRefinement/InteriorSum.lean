import KSRefinement.BoxMatrix
import KSRefinement.SumBox

/-!
# Summing errors across a partially matched set of sites

Each lattice supplies its own summable envelope. No comparisons of
distances between two different points of the box are required.
-/
noncomputable section
namespace KS.Decay.BoxMap
open Real Shell Finset
open scoped Classical

variable {I J Z W : Type} [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {q : J → W} {z x : Z} {y w : W} {R η θ C D G : ℝ}

def equiv (e : BoxMap p q z y R) : LocalIndex p z R ≃ LocalIndex q y R where
  toFun i := ⟨e.send i.val,e.inside i.val i.property⟩
  invFun i := ⟨e.back i.val,e.symm.inside _ i.property⟩
  left_inv i := Subtype.ext (e.left _ i.property)
  right_inv i := Subtype.ext (e.right _ i.property)

theorem radial_weight (e : BoxMap p q z y R) {i : I} (hi : dist z (p i) ≤ R) (η : ℝ) :
    innerWeight y R η (q (e.send i)) = innerWeight z R η (p i) := by
  simp only [innerWeight,clearance,e.radial i hi]

theorem weight_tail (z x u : Z) (R : ℝ) (hη : 0 ≤ η) (ht : η+η ≤ θ)
    (hl : η ≤ C) (hu : dist z u ≤ R) :
    innerWeight z R η x * (exp (-C*(R-dist z u)) * exp (-θ*dist x u)) ≤
      exp (-η*dist x u) := by
  rw [innerWeight,← exp_add,← exp_add,exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left (clearance_le z R x u) hη
  rw [show clearance z R u = R-dist z u from max_eq_right (sub_nonneg.mpr hu)] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right ht (dist_nonneg (x := x) (y := u)),
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hu)]

theorem weight_exterior (z x u : Z) (R : ℝ) (hη : 0 ≤ η) (ht : η+η ≤ θ)
    (hu : R ≤ dist z u) :
    innerWeight z R η x * exp (-θ*dist x u) ≤ exp (-η*dist x u) := by
  rw [innerWeight,← exp_add,exp_le_exp]
  have hm := mul_le_mul_of_nonneg_left (clearance_le z R x u) hη
  rw [clearance_outside hu] at hm
  linarith only [hm,mul_le_mul_of_nonneg_right ht (dist_nonneg (x := x) (y := u))]

variable [Fintype I] [Fintype J] {a f : I → ℝ} {b g : J → ℝ}

theorem interior_le (e : BoxMap p q z y R)
    (hf : ∀ i, R < dist z (p i) → f i ≤ 0)
    (hg : ∀ j, R < dist y (q j) → 0 ≤ g j)
    (he : ∀ i, dist z (p i) ≤ R → f i ≤ g (e.send i)) :
    ∑ i, f i ≤ ∑ j, g j := by
  calc
    _ ≤ interiorSum p z R f := by
      rw [interior_eq]
      refine sum_le_sum fun i _ => ?_
      split
      · exact le_rfl
      next hi => exact hf i (lt_of_not_ge hi)
    _ ≤ interiorSum q y R g := by
      unfold interiorSum
      rw [← e.equiv.sum_comp (fun j => g j.val)]
      exact sum_le_sum fun i _ => he i.val i.property
    _ ≤ _ := by
      rw [interior_eq]
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      next hj => exact hg j (lt_of_not_ge hj)

theorem summed (e : BoxMap p q z y R)
    (hf : ∀ i, R < dist z (p i) → |f i| ≤ a i)
    (hg : ∀ j, R < dist y (q j) → |g j| ≤ b j)
    (he : ∀ i, dist z (p i) ≤ R → |f i-g (e.send i)| ≤ a i+b (e.send i)) :
    |∑ i, f i - ∑ j, g j| ≤ ∑ i, a i + ∑ j, b j := by
  have hi := e.interior_le (f := fun i => f i - a i) (g := fun j => g j + b j)
    (fun i h => sub_nonpos.mpr (le_trans (le_abs_self _) (hf i h)))
    (fun j h => by dsimp only; linarith [(abs_le.mp (hg j h)).1])
    (fun i h => by dsimp only; linarith [(abs_le.mp (he i h)).2])
  have hj := e.interior_le (f := fun i => -f i - a i) (g := fun j => -g j + b j)
    (fun i h => by dsimp only; linarith [(abs_le.mp (hf i h)).1])
    (fun j h => by dsimp only; linarith [(abs_le.mp (hg j h)).2])
    (fun i h => by dsimp only; linarith [(abs_le.mp (he i h)).1])
  simp only [sum_sub_distrib,sum_add_distrib,sum_neg_distrib] at hi hj
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem summed_weight (e : BoxMap p q z y R) {c : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ D) (hp : GrowthAt p η G) (hq : GrowthAt q η G)
    (hf : ∀ i, R < dist z (p i) → c * |f i| ≤ D * exp (-η*dist x (p i)))
    (hg : ∀ j, R < dist y (q j) → c * |g j| ≤ D * exp (-η*dist w (q j)))
    (he : ∀ i, dist z (p i) ≤ R → c * |f i-g (e.send i)| ≤
      D * (exp (-η*dist x (p i)) + exp (-η*dist w (q (e.send i))))) :
    c * |∑ i, f i - ∑ j, g j| ≤ D*G+D*G := by
  rw [← abs_of_nonneg hc,← abs_mul,mul_sub,Finset.mul_sum,Finset.mul_sum]
  refine (e.summed (a := fun i => D * exp (-η*dist x (p i)))
    (b := fun j => D * exp (-η*dist w (q j))) ?_ ?_ ?_).trans ?_
  · intro i hi
    rw [abs_mul,abs_of_nonneg hc]
    exact hf i hi
  · intro j hj
    rw [abs_mul,abs_of_nonneg hc]
    exact hg j hj
  · intro i hi
    rw [← mul_sub,abs_mul,abs_of_nonneg hc,← mul_add]
    exact he i hi
  rw [← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (hp _) hd) (mul_le_mul_of_nonneg_left (hq _) hd)

end KS.Decay.BoxMap
