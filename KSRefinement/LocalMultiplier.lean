import KSRefinement.LocalGradient

/-!
# Local comparison of the hard constraint force

The finite band bounds the number of coarse coordinates that can
contribute to a fixed column. The tolerance precedes both periods.
-/
noncomputable section
namespace KS.Flat
open Axial Cover Trial Block Grid Real Finset Decay
open scoped Classical Matrix

variable {ε : ℝ}

theorem local_base_force (k : ℕ) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B V : Links, Axial.Regular u B → Axial.Regular u V →
      ∀ i, NearAt (finePos N T k i) R u B V → ∀ p : Target N T → ℝ,
        |((baseMatrix N T k B)ᵀ *ᵥ p) i - ((baseMatrix N T k V)ᵀ *ᵥ p) i| ≤ ε*‖p‖ := by
  obtain ⟨C,hc,hg⟩ := coarse_growth zero_lt_one
  obtain ⟨R,u,hR,hu,hl⟩ := base_locality k (by positivity : 0 < ε/C*exp (-4))
  obtain ⟨r,hr,hd⟩ := box_diff k
  refine ⟨R+4,min u r,by positivity,lt_min hu hr,?_⟩
  intro N T _ _ B V hb hv i hi p
  have hB : Band (coarsePos N T) (finePos N T k) 4 (baseMatrix N T k B) :=
    hard_band (hd N T B (hb.weaken (min_le_right ..)) 0 (by simpa using hr.le))
  have hV : Band (coarsePos N T) (finePos N T k) 4 (baseMatrix N T k V) :=
    hard_band (hd N T V (hv.weaken (min_le_right ..)) 0 (by simpa using hr.le))
  let E := baseMatrix N T k B - baseMatrix N T k V
  have ha : ∑ a, |E a i| ≤ ε := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hg N T (finePos N T k i))
      (show 0 ≤ ε/C by positivity)).trans_eq (div_mul_cancel₀ _ hc.ne'))
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    by_cases h : E a i = 0
    · rw [h,abs_zero]
      positivity
    have ht := (hB.sub hV) a i h
    have hh := hl N T B V (hb.weaken (min_le_left ..)) (hv.weaken (min_le_left ..))
      a (hi.recenter (add_le_add_right ht R) (min_le_left ..)) i
    rw [dist_comm (finePos N T k i)]
    exact hh.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [ht]))
      (by positivity))
  rw [← Pi.sub_apply,← Matrix.sub_mulVec,← Matrix.transpose_sub]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right ha (norm_nonneg p)))
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [abs_mul,← Real.norm_eq_abs (p a)]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (abs_nonneg _)

theorem local_multiplier (k : ℕ) (he : 0 < ε) :
    ∃ R u : ℝ, 0 < R ∧ 0 < u ∧ ∀ N T, ∀ [NeZero N] [NeZero T],
      ∀ B : Links, Axial.Regular u B → ∀ x : Source N T k → ℝ, ‖x‖ ≤ u →
      ∀ i, NearAt (finePos N T k i) R u B 1 → ∀ p : Target N T → ℝ,
        |((hardMatrix N T k B x)ᵀ *ᵥ p) i - ((constraintMatrix N T k)ᵀ *ᵥ p) i| ≤ ε*‖p‖ := by
  obtain ⟨R,u,hR,hu,hl⟩ := local_base_force k (half_pos he)
  obtain ⟨r,hr,h⟩ := difference_rows k (half_pos he)
  refine ⟨R,min u r,hR,lt_min hu hr,?_⟩
  intro N T _ _ B hb x hx i hi p
  have hf := hl N T B 1 (hb.weaken (min_le_left ..)) (identity_flat.weaken hu.le)
    i (hi.recenter (by rw [dist_self,add_zero]) (min_le_left ..)) p
  rw [show baseMatrix N T k 1 = constraintMatrix N T k from constraint_jacobian ..] at hf
  have hq := (h N T B (hb.weaken (min_le_right ..)) x (hx.trans (min_le_right ..))).2.apply
    zero_le_one p i
  rw [Matrix.transpose_sub,Matrix.sub_mulVec,Pi.sub_apply] at hq
  exact (abs_sub_le _ _ _).trans ((add_le_add hq hf).trans_eq (by ring))

end KS.Flat
