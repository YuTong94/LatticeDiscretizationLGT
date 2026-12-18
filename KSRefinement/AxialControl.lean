import KSRefinement.AxialCurvature
import KSRefinement.TreeSeries

/-!
# Uniform bounds for the extended logarithms and the trial densities

The chord distance is sufficient in these estimates. The regular bound
is linear in the unwrapped radius. All colors and all roots use a single
constant. The density is a continuous linear functional of (3).
-/

noncomputable section
namespace KS.Axial
open Wilson Cover Rooted

theorem component_lipschitz (i : Fin 3) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p q : SU2, |component i p - component i q| ≤ B * ‖(p:Q)-q‖ := by
  have h := component_smooth i 1
  have hc : Continuous (fderiv ℝ (component i)) := h.continuous_fderiv (by simp)
  obtain ⟨B,hb⟩ := (isCompact_closedBall (0:Q) 1).exists_bound_of_continuousOn (f := fderiv ℝ (component i)) hc.continuousOn
  have hm (p : SU2) : (p:Q) ∈ Metric.closedBall (0:Q) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,unit_norm]
  refine ⟨B,(norm_nonneg _).trans (hb _ (hm 1)),fun p q => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall (0:Q) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => h.differentiable (by simp) x) hb (hm q) (hm p)

def coordCost := ∑ i, (component_lipschitz i).choose

theorem coordCost_nonneg : 0 ≤ coordCost :=
  Finset.sum_nonneg fun i _ => (component_lipschitz i).choose_spec.1

theorem component_le (i : Fin 3) (p : SU2) : |component i p| ≤ coordCost * gap p := by
  have h := (component_lipschitz i).choose_spec.2 p 1
  rw [show ((1:SU2):Q) = 1 from rfl,component_one,sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (component_lipschitz j).choose_spec.1)
      (Finset.mem_univ i)) (norm_nonneg _))

theorem Regular.color_le {δ : ℝ} {U : Links} (h : Regular δ U) (hn : 0 ≤ δ)
    (z : Site) (e : Component) :
    |color z e U| ≤ 2 * coordCost * δ * (radius e:ℝ) := by
  exact (component_le e.2 (loop z U e.1)).trans
    ((mul_le_mul_of_nonneg_left (h.tree hn z e.1) coordCost_nonneg).trans_eq
      (by rw [Cover.radius]; ring))

def amplitude := (color_uniform 0).choose

theorem amplitude_pos : 0 < amplitude :=
  zero_lt_one.trans_le (color_uniform 0).choose_spec.1

theorem color_le (U : Links) (z : Site) (e : Component) : ‖color z e U‖ ≤ amplitude :=
  ((color_uniform 0).choose_spec.2 z e).bound U

def field (z : Site) (U : Links) : Ambient Component :=
  ⟨fun e => color z e U,memℓp_infty ⟨amplitude,by
    rintro _ ⟨e,rfl⟩
    exact color_le U z e⟩⟩

theorem field_bound (z : Site) (U : Links) : ‖field z U‖ ≤ amplitude :=
  lp.norm_le_of_forall_le amplitude_pos.le (color_le U z)

variable {μ : ℝ} {k : ℕ}

theorem value (hm : 0 < μ) (v : Coeff Component k) (z : Site) (U : Links) :
    density μ v z U = form hm 0 radius k v (fun _ => field z U) := by
  apply HasSum.tsum_eq
  refine (form_sum hm 0 radius v (fun _ => field z U)).congr_fun fun x => ?_
  simp only [growth,pow_zero,one_mul,summand,iter,Axial.monomial,mul_assoc]
  rfl

theorem density_bound (hm : 0 < μ) (v : Coeff Component k) (z : Site) (U : Links) :
    |density μ v z U| ≤ (allowance hm 0 * amplitude^k) * ‖v‖ := by
  have hv := (form hm 0 radius k v).le_opNorm (fun _ => field z U)
  rw [value hm,← Real.norm_eq_abs]
  have h' := form_bound hm 0 radius v
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hv
  rw [zero_mul] at h'
  rw [mul_right_comm]
  exact hv.trans (mul_le_mul h' (pow_le_pow_left₀ (norm_nonneg _) (field_bound _ _) _)
    (by positivity) (mul_nonneg (allowance_pos _ _).le (norm_nonneg _)))

end KS.Axial
