import KSRefinement.AngularLift

/-!
# Physical normalization of the averaged Gaussian lift

The same estimate applies to a field and to its first difference
multiplied by the fine-to-coarse mesh ratio. Exponential weights
can follow any distance function with unit Lipschitz constant.
-/
noncomputable section
namespace KS.Block
open Cover (Edge Site Field cell size centered_mass volume)
open Real
open Slab (decayRate decayRate_pos boundedField)

variable {M s : ℕ} {c μ L : ℝ} {A : Field}

def prolong (M s : ℕ) (c : ℝ) (A : Field) : Field :=
  (s:ℝ) • angular M s c A

theorem prolong_sum (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (a : Edge) :
    HasSum (fun b => induced M s c a b * A b) (prolong M s c A a) := by
  refine ((angular_sum hc hM hs ha a).mul_left (s:ℝ)).congr_fun ?_
  intro b
  rw [angles,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem firstDifference_sum (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (a : Edge) (j : Fin 3) :
    HasSum (fun b => derivative M s c a j b * A b)
      (Slab.derivative s (prolong M s c A) a j) := by
  refine (((prolong_sum hc hM hs ha (Cover.step a.1 j,a.2)).sub
    (prolong_sum hc hM hs ha a)).mul_left (s:ℝ)).congr_fun ?_
  intro b
  rw [derivative,mul_assoc,sub_mul]

theorem test_growth {K D y : ℝ} {w : Field} {z : Site}
    (hg : μ < decayRate c) (hl : 0 ≤ L) (hk : 0 ≤ K)
    (hw : ∀ b, |w b| ≤ K * exp (-decayRate c * size (b.1-z)))
    (ha : ∀ b, |A b| ≤ L * exp (μ * (D + size (b.1-z))))
    (hy : HasSum (fun b => w b * A b) y) :
    |y| ≤ K * volume (decayRate c - μ) * (L * exp (μ*D)) := by
  have ht := (centered_mass (sub_pos.mpr hg) z).scale
    (by positivity : 0 ≤ K * (L * exp (μ*D)))
  rw [← hy.tsum_eq,← Real.norm_eq_abs,mul_right_comm K]
  apply (norm_tsum_le_tsum_norm hy.summable.norm).trans
  refine (ht.smaller (fun _ => norm_nonneg _) ?_).bound
  intro b
  rw [Real.norm_eq_abs,abs_mul]
  apply (mul_le_mul (hw b) (ha b) (abs_nonneg _) (by positivity)).trans_eq
  rw [mul_mul_mul_comm K,← exp_add]
  rw [← mul_assoc K L,mul_assoc (K*L),← exp_add]
  congr 2
  ring

def growthCost (μ c : ℝ) :=
  max (kernelCost c) (gradientCost c) * volume (decayRate c - μ)

theorem growthCost_nonneg (hc : 0 < c) (μ : ℝ) : 0 ≤ growthCost μ c :=
  mul_nonneg ((kernelCost_pos hc).le.trans (le_max_left ..)) (Cover.volume_nonneg _)

theorem prolong_growth (hc : 0 < c) (hM : 0 < M) (hs : 0 < s)
    (ha : boundedField A) (hg : μ < decayRate c)
    (hl : 0 ≤ L) {D : ℝ} {a : Edge}
    (hb : ∀ b, |A b| ≤ L * exp (μ * (D + size (b.1-cell s a.1)))) :
    |prolong M s c A a| ≤ growthCost μ c * (L * exp (μ*D)) ∧
    ∀ j, |Slab.derivative s (prolong M s c A) a j| ≤
      growthCost μ c * (L * exp (μ*D)) := by
  have hk : 0 ≤ max (kernelCost c) (gradientCost c) :=
    (kernelCost_pos hc).le.trans (le_max_left ..)
  constructor
  · exact test_growth hg hl hk (fun b => (field_bound hc hM hs a b).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (exp_pos _).le)) hb
      (prolong_sum hc hM hs ha a)
  intro j
  exact test_growth hg hl hk (fun b => (derivative_bound hc hM hs a j b).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (exp_pos _).le)) hb
    (firstDifference_sum hc hM hs ha a j)

end KS.Block
