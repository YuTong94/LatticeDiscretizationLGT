import KSRefinement.MixedBounds

/-!
# Period-uniform Fréchet derivatives of the nonlinear hard map
-/
noncomputable section
namespace KS.Flat
open Axial Cover Cube Smooth Grid Finset Metric
open scoped Classical

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

def linearFamily (m : Fin n → E) : (Fin n → ℝ) →L[ℝ] E :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (m i)

theorem linearFamily_apply (m : Fin n → E) (t : Fin n → ℝ) :
    linearFamily m t = ∑ i, t i • m i := by
  simp [linearFamily,ContinuousLinearMap.sum_apply]

theorem linearFamily_unit (m : Fin n → E) (i : Fin n) : linearFamily m (unit i) = m i := by
  simp [linearFamily_apply,unit,Pi.single_apply,ite_smul]

theorem multilinear_unit_bound {C : ℝ} (hC : 0 ≤ C)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) F)
    (ha : ∀ m, (∀ i, ‖m i‖ ≤ 1) → ‖A m‖ ≤ C) : ‖A‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun m => ?_
  let u (i : Fin n) := ‖m i‖⁻¹ • m i
  have hu (i) : ‖u i‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall _)
  have he (i) : ‖m i‖ • u i = m i := by
    by_cases h : m i = 0
    · simp [h,u]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) (m i)
  have hh := A.map_smul_univ (fun i => ‖m i‖) u
  simp only [he] at hh
  rw [hh,norm_smul_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (ha u hu) (by positivity)

variable {N T k : ℕ} [NeZero N] [NeZero T] {B : Links} {x : Source N T k → ℝ}

theorem array_displace (x : Source N T k → ℝ) (m : Fin n → Source N T k → ℝ) (t : Fin n → ℝ) :
    array (x + linearFamily m t) = displace (array x) (fun i => array (m i)) t := by
  funext e
  change localColor N T k e (x + linearFamily m t) = _
  simp only [map_add,linearFamily_apply,map_sum,map_smul,displace,Pi.add_apply,sum_apply,Pi.smul_apply]
  rfl

theorem hard_mixed (h : ContDiffAt ℝ n (hard N T k B) x)
    (m : Fin n → Source N T k → ℝ) (e : Target N T) :
    iteratedFDeriv ℝ n (hard N T k B) x m e =
      mixed k (B,array x,fun i => array (m i)) (site e.1.1,e.1.2) e.2 := by
  let L : (Target N T → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj e
  have he := iterated_affine_at (linearFamily m) (L.contDiff.contDiffAt.comp x h) unit
  rw [L.iteratedFDeriv_comp_left h le_rfl] at he
  simp only [linearFamily_unit] at he
  rw [← show _ = iteratedFDeriv ℝ n (hard N T k B) x m e from he]
  simp only [L,Function.comp_apply,ContinuousLinearMap.proj_apply,hard,array_displace,mixed]

theorem hard_derivatives (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ N T, ∀ [NeZero N] [NeZero T], ∀ B, Axial.Regular r B →
      ∀ x : Source N T k → ℝ, ‖x‖ ≤ r → ContDiffAt ℝ n (hard N T k B) x ∧
        ‖iteratedFDeriv ℝ n (hard N T k B) x‖ ≤ M := by
  obtain ⟨r,hr,hs⟩ := mixed_radius k
  refine ⟨r,hr,fun n => ?_⟩
  obtain ⟨M,hm,h⟩ := mixed_bound k n hr hs
  refine ⟨M,hm,?_⟩
  intro N T _ _ B hb x hx
  have hd := hard_smooth n (background_regular hb hr.le hx) (by positivity) hs
  refine ⟨hd,multilinear_unit_bound hm.le _ fun m hu =>
    (pi_norm_le_iff_of_nonneg hm.le).mpr fun e => ?_⟩
  rw [hard_mixed hd]
  exact h _ _ _ hb ((in_array x).mono hx) (fun i => (in_array (m i)).mono (hu i)) _ _

end KS.Flat
