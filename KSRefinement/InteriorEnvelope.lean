import KSRefinement.InteriorSum

/-!
# Relative errors with a decaying density at either center

A nonzero error can come from the truncation at an interior site or
from an unmatched exterior site. Splitting the rate allows payment
of the weight at the test coordinate in both cases.
-/
noncomputable section
namespace KS.Decay.BoxMap
open Real Finset
open scoped Classical

variable {I J Z W : Type} [PseudoMetricSpace Z] [PseudoMetricSpace W]
  {p : I → Z} {q : J → W} {z x : Z} {y w : W} {R η θ C D G : ℝ}

theorem weighted_exterior (z x u : Z) (R : ℝ) {f : ℝ}
    (hη : 0 ≤ η) (ht : η+η ≤ θ) (hu : R < dist z u) (hd : 0 ≤ D)
    (hf : |f| ≤ D * exp (-θ*dist x u)) :
    innerWeight z R η x * |f| ≤ D * exp (-η*dist x u) := by
  refine (mul_le_mul_of_nonneg_left hf (innerWeight_pos ..).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (weight_exterior _ _ _ _ hη ht hu.le) hd

theorem weighted_pair (e : BoxMap p q z y R) (hη : 0 ≤ η) (ht : η+η ≤ θ)
    (hl : η ≤ C) (hd : 0 ≤ D)
    (hw : innerWeight y R η w = innerWeight z R η x)
    {i : I} (hi : dist z (p i) ≤ R) {f : ℝ}
    (hf : |f| ≤ D * exp (-C*(R-dist z (p i))) *
      (exp (-θ*dist x (p i))+exp (-θ*dist w (q (e.send i))))) :
    innerWeight z R η x * |f| ≤
      D * (exp (-η*dist x (p i))+exp (-η*dist w (q (e.send i)))) := by
  refine (mul_le_mul_of_nonneg_left hf (innerWeight_pos ..).le).trans ?_
  rw [mul_assoc D,mul_left_comm _ D,mul_add,mul_add (innerWeight ..)]
  apply mul_le_mul_of_nonneg_left _ hd
  apply add_le_add (weight_tail z x _ _ hη ht hl hi)
  have hg := weight_tail y w _ _ hη ht hl (e.inside _ hi)
  rwa [hw,e.radial _ hi] at hg

variable [Fintype I] [Fintype J] {f : I → ℝ} {g : J → ℝ}

theorem decay_sum (e : BoxMap p q z y R) (hη : 0 ≤ η) (ht : η+η ≤ θ) (hl : η ≤ C)
    (hd : 0 ≤ D) (hp : GrowthAt p η G) (hq : GrowthAt q η G)
    (hw : innerWeight y R η w = innerWeight z R η x)
    (hf : ∀ i, |f i| ≤ D * exp (-θ*dist x (p i)))
    (hg : ∀ j, |g j| ≤ D * exp (-θ*dist w (q j)))
    (he : ∀ i, dist z (p i) ≤ R → |f i-g (e.send i)| ≤
      D * exp (-C*(R-dist z (p i))) *
        (exp (-θ*dist x (p i))+exp (-θ*dist w (q (e.send i))))) :
    innerWeight z R η x * |∑ i, f i - ∑ j, g j| ≤ D*G + D*G := by
  refine e.summed_weight (x := x) (w := w) (innerWeight_pos ..).le hd hp hq
    (fun i hi => weighted_exterior z _ _ _ hη ht hi hd (hf i)) ?_
    (fun i hi => e.weighted_pair hη ht hl hd hw hi (he i hi))
  intro j hj
  rw [← hw]
  exact weighted_exterior y _ _ _ hη ht hj hd (hg j)

theorem plain_sum (hη : η ≤ θ) (hd : 0 ≤ D) (hp : GrowthAt p η G)
    (hf : ∀ i, |f i| ≤ D * exp (-θ*dist x (p i))) : |∑ i, f i| ≤ D * G := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hp x) hd))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => (hf i).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hη) dist_nonneg)) hd)

end KS.Decay.BoxMap
