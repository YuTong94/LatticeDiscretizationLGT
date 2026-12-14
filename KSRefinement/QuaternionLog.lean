import KSRefinement.QuaternionChart

/-!
# Smooth equivariant cutoff of the genuine SU(2) logarithm

On a ball about the identity the inverse is exact. The transition is
radial in the ambient Euclidean chord length and becomes zero entirely
inside the chart. Components are measured against the half-angle basis.
-/

noncomputable section
namespace KS.Axial
open Wilson Hamiltonian Filter Topology NormedSpace
open scoped ContDiff RealInnerProductSpace

namespace Chart

def cutoff (q : Q) := Real.smoothTransition (2 - 8 * ‖q-1‖^2 / width^2)

theorem smooth_cutoff (n : ℕ) : ContDiff ℝ n cutoff := by
  have h : ContDiff ℝ n (fun q : Q => ‖q-1‖^2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul h).div_const _))

theorem inside {q : Q} (h : ‖q-1‖ < width/4) : cutoff q = 1 := by
  apply Real.smoothTransition.one_of_one_le
  suffices 8 * ‖q-1‖^2 / width^2 ≤ 1 by linarith only [this]
  rw [div_le_iff₀ (sq_pos_of_pos width_pos)]
  nlinarith only [h,width_pos,norm_nonneg (q-1)]

theorem outside {q : Q} (h : width/2 ≤ ‖q-1‖) : cutoff q = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos width_pos)]
  nlinarith only [h,width_pos]

end Chart

open Chart

def logQ (q : Q) : Q := cutoff q • raw q

theorem logQ_inside {q : Q} (h : ‖q-1‖ < width/4) : logQ q = raw q := by
  rw [logQ,inside h,one_smul]

theorem logQ_outside {q : Q} (h : width/2 ≤ ‖q-1‖) : logQ q = 0 := by
  rw [logQ,outside h,zero_smul]

theorem logQ_near : logQ =ᶠ[𝓝 (1:Q)] raw := by
  have h : ‖(1:Q)-1‖ < width/4 := by simpa using (div_pos width_pos (by norm_num : (0:ℝ)<4))
  filter_upwards [((continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds h))]
    with q hq
  exact logQ_inside hq

@[simp] theorem logQ_one : logQ 1 = 0 := logQ_near.eq_of_nhds.trans raw_one

theorem logQ_deriv : HasFDerivAt logQ (1 : Q →L[ℝ] Q) 1 :=
  raw_deriv.hasFDerivAt.congr_of_eventuallyEq logQ_near

theorem logQ_smooth (n : ℕ) : ContDiff ℝ n logQ := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases h : ‖q-1‖ < width
  · exact (smooth_cutoff n).contDiffAt.smul ((valid h).1.of_le le_top)
  have he : width/2 < ‖q-1‖ := (half_lt_self width_pos).trans_le (le_of_not_gt h)
  refine (contDiffAt_const (c := (0:Q))).congr_of_eventuallyEq ?_
  filter_upwards [((continuousAt_id.sub continuousAt_const).norm.eventually (lt_mem_nhds he))]
    with x hx
  exact logQ_outside (le_of_lt hx)

theorem exp_logQ {q : Q} (h : ‖q-1‖ < width/4) : exp ℝ (logQ q) = q := by
  rw [logQ_inside h]
  exact (valid (h.trans (by linarith only [width_pos]))).2.1

theorem logQ_exp : ∀ᶠ x : Q in 𝓝 0, logQ (exp ℝ x) = x := by
  have ht : Tendsto (exp ℝ : Q → Q) (𝓝 0) (𝓝 1) := by
    simpa only [exp_zero] using (diff.continuousAt.tendsto)
  filter_upwards [ht.eventually logQ_near,left] with x h h'
  exact h.trans h'

theorem logQ_equivariant (g : SU2) (q : Q) : logQ (adj g q) = adj g (logQ q) := by
  by_cases h : ‖q-1‖ < width
  · rw [logQ,logQ,equivariant _ h,cutoff,cutoff,adj_dist,adj,adj,
      mul_smul_comm,smul_mul_assoc]
  have he : width/2 ≤ ‖q-1‖ := (half_le_self width_pos.le).trans (le_of_not_gt h)
  rw [logQ_outside he,logQ_outside (by rwa [adj_dist]),adj,mul_zero,zero_mul]

theorem logQ_skew (q : SU2) : star (logQ q) = -logQ q := by
  by_cases h : ‖(q:Q)-1‖ < width
  · change inverse (cutoff q • raw q) = -(cutoff q • raw q)
    rw [map_smul]
    change cutoff q • star (raw q) = _
    rw [skew q h,smul_neg]
  rw [logQ_outside ((half_le_self width_pos.le).trans (le_of_not_gt h)),star_zero,neg_zero]

def component (i : Fin 3) (q : Q) := 2 * ⟪axisQ i,logQ q⟫

theorem component_smooth (i : Fin 3) (n : ℕ) : ContDiff ℝ n (component i) :=
  contDiff_const.mul (contDiff_const.inner ℝ (logQ_smooth n))

@[simp] theorem component_one (i : Fin 3) : component i 1 = 0 := by simp [component]

end KS.Axial
