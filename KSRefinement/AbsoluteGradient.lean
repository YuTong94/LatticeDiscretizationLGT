import KSRefinement.AbsoluteField

/-!
# Uniform first-order expansion of the force in a frame near the identity
-/
noncomputable section
namespace KS.Flat
open Axial Block Cube Grid Wilson Cover Decay
open scoped Classical Matrix
set_option synthInstance.maxSize 1024

variable {S : Schedule} {ε : ℝ}

theorem small_product {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∃ r : ℝ, 0 < r ∧ M*r ≤ ε := by
  refine ⟨ε/(1+|M|),by positivity,?_⟩
  exact (mul_le_mul_of_nonneg_right ((le_abs_self M).trans (le_add_of_nonneg_left zero_le_one))
    (by positivity : 0 ≤ ε/(1+|M|))).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem absolute_gradient (A : Interaction S) (hA : A.Regular) (k : ℕ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ N T, ∀ [NeZero N] [NeZero T], ∀ m, ∀ B : Links,
      Repeats N T B → ∀ {d : ℝ}, d ≤ r → (∀ e, gap (B e) ≤ d) →
      ∀ x : Source N T k → ℝ, ‖x‖ ≤ d →
        ‖gradVec (freeEnergy A m 0 B) x -
          gaussianMatrix N T k (2^m) S.c *ᵥ absoluteField B x‖ ≤ ε*d := by
  obtain ⟨L,hl,hL⟩ := free_gradient A hA k
  obtain ⟨C,hc,hC⟩ := flat_grad_error A hA k
  let D := 4*coordCost
  have hd : 0 ≤ D := mul_nonneg (by norm_num) coordCost_nonneg
  obtain ⟨a,ha,ha'⟩ := small_product (half_pos he) (3*L*D)
  obtain ⟨u,hu,hu'⟩ := small_product (half_pos he) (C*D^2)
  obtain ⟨s,hs,hs'⟩ := small_product (by norm_num : (0:ℝ) < 1/4) D
  obtain ⟨r,hr,hr'⟩ := move_near ha
  have hw := Chart.width_pos
  refine ⟨min (min r u) (min s (Chart.width/20)),by positivity,?_⟩
  intro N T _ _ m B hb d h hB x hx
  have hd' := (norm_nonneg _).trans hx
  obtain ⟨⟨h1,h2⟩,h3,h4⟩ := (le_min_iff.mp h).imp le_min_iff.mp le_min_iff.mp
  have hy : ‖absoluteField B x‖ ≤ D*d := absolute_size hB hx
  have hz : ‖absoluteField B x‖ < 1/3 :=
    hy.trans_lt (((mul_le_mul_of_nonneg_left h3 hd).trans hs').trans_lt (by norm_num))
  have hg := hL N T 1 m (by norm_num : |(0:ℝ)| ≤ 1) le_rfl (by norm_num) identity_flat _ hz
  rw [zero_add] at hg
  have hi := (freeEnergy_smooth A hA m 1 (by norm_num : |(0:ℝ)| ≤ 1) 1 hz).differentiableAt (by simp)
  have hp (i : Fine N T k) := hr' (sampledRef N T k B i) (extract i x)
    ((reference_size hd' hB k _).trans h1) (((extract_bound x i).trans hx).trans h1)
  have hq := absolute_energy A m hb hB (by linarith only [hx,h4,hw] : 3*‖x‖+d < Chart.width/4)
  have hT : ‖gradVec (freeEnergy A m 0 B) x - gradVec (freeEnergy A m 0 1) (absoluteField B x)‖ ≤
      ε/2*d := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Real.norm_eq_abs,Pi.sub_apply]
    exact (recenter_force ha.le hp hi hq i).trans
      ((mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hy hl))
        (by positivity : 0 ≤ 3*a)).trans ((le_of_eq (by ring)).trans
          (mul_le_mul_of_nonneg_right ha' hd')))
  have hU := hC N T m _ hz
  have hV : C*‖absoluteField B x‖^2 ≤ ε/2*d := by
    have hv := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C*D^2)).trans hu'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hc).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hv hd'))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hT (hU.trans hV)).trans_eq (by ring))

end KS.Flat
