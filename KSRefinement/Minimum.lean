import KSRefinement.InverseDecay
import KSRefinement.Chart
import Mathlib.Topology.MetricSpace.Contracting

/-!
# A stationary point inside the chart

A single inverse at the chart origin suffices for a Newton iteration with
frozen derivative. Weighted row estimates control its sup norm independently
of dimension. A forward bound on variation of the Hessian makes the iteration
contractive on the closed ball. The bound on the initial residual is strict
to guarantee that the resulting zero lies in the interior.
-/

noncomputable section
namespace KS.Decay
open Finset Real Matrix Metric
open scoped NNReal

variable {X : Type} [Fintype X] [PseudoMetricSpace X]
  {η V g D r μ : ℝ} {H : Matrix X X ℝ}

theorem Rows.sup_bound (h : Rows μ D H) (hμ : 0 ≤ μ) (hD : 0 ≤ D) (v : X → ℝ) :
    ‖H *ᵥ v‖ ≤ D * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖∑ j, H i j * v j‖ ≤ D * ‖v‖
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hμ dist_nonneg)))
    (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)

variable [DecidableEq X]

/-- One frozen Newton update in the sup norm on all chart coordinates. -/
def correction (H : Matrix X X ℝ) (F : (X → ℝ) → X → ℝ) (x : X → ℝ) :=
  x - H⁻¹ *ᵥ (F x)

theorem Controlled.critical (h : Controlled η V g H)
    (hη : 0 ≤ η) (hV : 0 < V) (hg : 0 < g) (hr : 0 < r)
    (F : (X → ℝ) → X → ℝ)
    (small : V/(g/2) * D ≤ 1/2)
    (initial : V/(g/2) * ‖F 0‖ < r/2)
    (remainder : ∀ x ∈ closedBall (0 : X → ℝ) r, ∀ y ∈ closedBall (0 : X → ℝ) r,
      ‖F x - F y - H *ᵥ (x-y)‖ ≤ D * ‖x-y‖) :
    ∃ x : X → ℝ, ‖x‖ < r ∧ F x = 0 ∧
      (∀ y : X → ℝ, ‖y‖ ≤ r → F y = 0 → y = x) ∧
      ‖x‖ ≤ 2 * (V/(g/2)) * ‖F 0‖ ∧
      Filter.Tendsto (fun n : ℕ => (correction H F)^[n] 0) Filter.atTop (nhds x) := by
  let T := correction H F
  let s := closedBall (0 : X → ℝ) r
  have hz : (0 : X → ℝ) ∈ s := mem_closedBall_self hr.le
  have hrow := h.at_zero.2.2.sup_bound hη (by positivity)
  have h0 : ‖T 0‖ ≤ V/(g/2) * ‖F 0‖ := by
    simpa [T, correction] using hrow (F 0)
  have lip (x : X → ℝ) (hx : x ∈ s) (y : X → ℝ) (hy : y ∈ s) :
      ‖T x - T y‖ ≤ 1/2 * ‖x - y‖ := by
    have id : T x - T y = -(H⁻¹ *ᵥ (F x - F y - H *ᵥ (x-y))) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h.at_zero.2.1, Matrix.one_mulVec,
        Matrix.mulVec_sub, neg_sub]
      exact sub_sub_sub_comm _ _ _ _
    rw [id, norm_neg]
    refine (hrow _).trans ?_
    exact (mul_le_mul_of_nonneg_left (remainder x hx y hy) (by positivity)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have step (x : X → ℝ) (hx : x ∈ s) :
      ‖T x‖ ≤ 1/2 * ‖x‖ + V/(g/2)*‖F 0‖ := by
    have hx0 := lip x hx 0 hz
    rw [sub_zero] at hx0
    calc
      _ = ‖T x - T 0 + T 0‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hx0 h0)
  have maps : Set.MapsTo T s s := by
    intro x hx
    have hh := step x hx
    simp only [s, mem_closedBall, dist_zero_right] at hx ⊢
    linarith
  have hc : ContractingWith (⟨1/2, by norm_num⟩ : ℝ≥0) (maps.restrict T s s) := by
    refine ⟨show (1:ℝ)/2 < 1 by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (T x.val) (T y.val) ≤ 1/2 * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm]
    exact lip _ x.property _ y.property
  obtain ⟨x,hx,hfx,ht,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps hc hz (edist_ne_top _ _)
  change T x = x at hfx
  have hn := step x hx
  rw [hfx] at hn
  refine ⟨x, by linarith, ?_, ?_, by linarith, ht⟩
  · have he : H⁻¹ *ᵥ F x = 0 := sub_eq_self.mp hfx
    have he' := congrArg (fun v => H *ᵥ v) he
    simpa only [Matrix.mulVec_mulVec, h.at_zero.1, Matrix.one_mulVec, Matrix.mulVec_zero] using he'
  · intro y hy hfy
    have hy' : y ∈ s := by simpa [s, mem_closedBall] using hy
    have he : T y = y := by simp [T, correction, hfy]
    have hi := lip y hy' x hx
    rw [he, hfx] at hi
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

/-- A derivative bound in weighted rows gives the required two-point
remainder bound, including points on the boundary of the ball. -/
theorem remainder_of_rows (F : (X → ℝ) → X → ℝ) (A : (X → ℝ) → Matrix X X ℝ)
    (hμ : 0 ≤ μ) (hD : 0 ≤ D)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) r,
      HasFDerivAt F (Matrix.toLin' (A z)).toContinuousLinearMap z)
    (rows : ∀ z ∈ closedBall (0 : X → ℝ) r, Rows μ D (A z - H)) :
    ∀ x ∈ closedBall (0 : X → ℝ) r, ∀ y ∈ closedBall (0 : X → ℝ) r,
      ‖F x - F y - H *ᵥ (x-y)‖ ≤ D * ‖x-y‖ := by
  intro x hx y hy
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := (Matrix.toLin' H).toContinuousLinearMap)
    (f' := fun z => (Matrix.toLin' (A z)).toContinuousLinearMap)
    (fun z hz => (deriv z hz).hasFDerivWithinAt) (fun z hz => ?_)
    (convex_closedBall _ _) hy hx
  refine ContinuousLinearMap.opNorm_le_bound _ hD (fun v => ?_)
  change ‖A z *ᵥ v - H *ᵥ v‖ ≤ D * ‖v‖
  rw [← Matrix.sub_mulVec]
  exact (rows z hz).sup_bound hμ hD v


private theorem quadratic_growth {f u a : ℝ → ℝ} {c : ℝ}
    (h₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (u t) t)
    (h₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (a t) t)
    (hu : u 0 = 0) (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ a t) :
    f 0 + c / 2 ≤ f 1 := by
  have h₀ : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hle (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : c * t ≤ u t := by
    have h := (convex_Icc (0:ℝ) 1).mul_sub_le_image_sub_of_le_deriv
      (f := u) (C := c) (fun s hs => (h₂ s hs).continuousAt.continuousWithinAt)
      (fun s hs => (h₂ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs => (ha s (interior_subset hs)).trans_eq (h₂ s (interior_subset hs)).deriv.symm)
      0 h₀ t ht ht.1
    rwa [hu, sub_zero, sub_zero] at h
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun z => f z - c/2 * z^2) (u t - c*t) t := by
    convert (h₁ t ht).sub (((hasDerivAt_id' t).pow 2).const_mul (c/2)) using 1
    norm_num
    ring
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0:ℝ) 1)
    (f := fun z => f z - c/2 * z^2) (f' := fun t => u t - c*t)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (hle t (interior_subset ht)))
  have h := hm h₀ (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  norm_num at h
  linarith

omit [PseudoMetricSpace X] in
/-- A uniform Hessian gap makes the resulting stationary point a strict
minimum. The norm in the lower bound is Euclidean, unlike the chart radius. -/
theorem critical_growth (Φ : (X → ℝ) → ℝ) (F : (X → ℝ) → X → ℝ)
    (A : (X → ℝ) → Matrix X X ℝ)
    (grad : ∀ z ∈ closedBall (0 : X → ℝ) r, ∃ L : (X → ℝ) →L[ℝ] ℝ,
      HasFDerivAt Φ L z ∧ ∀ v, L v = ∑ i, v i * F z i)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) r,
      HasFDerivAt F (Matrix.toLin' (A z)).toContinuousLinearMap z)
    (gap : ∀ z ∈ closedBall (0 : X → ℝ) r, Gap g (A z))
    {x y : X → ℝ} (hx : x ∈ closedBall (0 : X → ℝ) r)
    (hy : y ∈ closedBall (0 : X → ℝ) r) (hfx : F x = 0) :
    Φ x + g * mass (y-x)/2 ≤ Φ y := by
  let z := fun t : ℝ => x + t • (y-x)
  have hz (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      z t ∈ closedBall (0 : X → ℝ) r := (convex_closedBall _ _).add_smul_sub_mem hx hy ht
  have dz (t : ℝ) : HasDerivAt z (y-x) t := by
    simpa [z] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x
  have h₁ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (Φ ∘ z) (∑ i, (y-x) i * F (z t) i) t := by
    obtain ⟨L, hd, he⟩ := grad _ (hz t ht)
    rw [← he]
    exact hd.comp_hasDerivAt t (dz t)
  have h₂ (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivAt (fun s => ∑ i, (y-x) i * F (z s) i) (quad (A (z t)) (y-x)) t := by
    have hd : HasDerivAt (F ∘ z) (A (z t) *ᵥ (y-x)) t :=
      (deriv _ (hz t ht)).comp_hasDerivAt t (dz t)
    have he : quad (A (z t)) (y-x) = ∑ i, (y-x) i * (A (z t) *ᵥ (y-x)) i := by
      simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [he]
    exact HasDerivAt.fun_sum (A := fun i s => (y-x) i * F (z s) i)
      (fun i _ => (hasDerivAt_pi.mp hd i).const_mul _)
  have h := quadratic_growth h₁ h₂ (by simp [z, hfx]) (fun t ht => gap _ (hz t ht) (y-x))
  simpa [z, add_comm x] using h


/-- The radial segments simultaneously bound Hessian drift and propagate
the gap throughout the chart. Only the Hessian at zero requires an inverse
estimate. All chart conditions here involve scalar constants. -/
theorem Controlled.minimum {C : ℝ}
    {A : (X → ℝ) → Matrix X X ℝ} (h : Controlled η V g (A 0))
    (hη : 0 ≤ η) (hV : 0 < V) (hg : 0 < g) (hr : 0 < r) (hμ : 0 ≤ μ)
    (Φ : (X → ℝ) → ℝ) (F : (X → ℝ) → X → ℝ)
    (grad : ∀ z ∈ closedBall (0 : X → ℝ) r, ∃ L : (X → ℝ) →L[ℝ] ℝ,
      HasFDerivAt Φ L z ∧ ∀ v, L v = ∑ i, v i * F z i)
    (deriv : ∀ z ∈ closedBall (0 : X → ℝ) r,
      HasFDerivAt F (Matrix.toLin' (A z)).toContinuousLinearMap z)
    (radial : ∀ z ∈ closedBall (0 : X → ℝ) r,
      Segment (fun t => A (t • z)) μ D r)
    (rows : Rows μ C (A 0)) (gap : Gap g (A 0))
    (move : D*r < g) (small : V/(g/2) * (D*r) ≤ 1/2)
    (initial : V/(g/2) * ‖F 0‖ < r/2) :
    ∃ x : X → ℝ, ‖x‖ < r ∧ F x = 0 ∧
      ‖x‖ ≤ 2 * (V/(g/2)) * ‖F 0‖ ∧
      (∀ y : X → ℝ, ‖y‖ ≤ r → F y = 0 → y = x) ∧
      (∀ y : X → ℝ, ‖y‖ ≤ r → Φ x + (g-D*r) * mass (y-x)/2 ≤ Φ y) ∧
      (∀ y : X → ℝ, ‖y‖ ≤ r → y ≠ x → Φ x < Φ y) ∧
      Filter.Tendsto (fun n : ℕ => (correction (A 0) F)^[n] 0) Filter.atTop (nhds x) := by
  have hd : 0 ≤ D*r := mul_nonneg (radial 0 (mem_closedBall_self hr.le)).nonneg hr.le
  have drift (z : X → ℝ) (hz : z ∈ closedBall (0 : X → ℝ) r) :
      Rows μ (D*r) (A z - A 0) := by
    simpa only [one_smul, zero_smul] using
      (radial z hz).diff_rows hr.le (Set.right_mem_Icc.mpr zero_le_one)
  have hg' (z : X → ℝ) (hz : z ∈ closedBall (0 : X → ℝ) r) :
      Gap (g-D*r) (A z) := by
    have ep := (radial z hz).endpoint hμ hr.le (by simpa using rows : Rows μ C (A ((0:ℝ) • z)))
      (by simpa using gap : Gap g (A ((0:ℝ) • z)))
    simpa only [one_smul] using ep.2
  obtain ⟨x,hx,hfx,hun,hb,ht⟩ := h.critical hη hV hg hr F small initial
    (remainder_of_rows F A hμ hd deriv drift)
  have growth (y : X → ℝ) (hy : ‖y‖ ≤ r) : Φ x + (g-D*r) * mass (y-x)/2 ≤ Φ y :=
    critical_growth Φ F A grad deriv hg' (by simpa [mem_closedBall] using hx.le)
      (by simpa [mem_closedBall] using hy) hfx
  refine ⟨x,hx,hfx,hb,hun,growth,?_,ht⟩
  intro y hy hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hi' : 0 < ((y-x) i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  have hp : 0 < mass (y-x) := hi'.trans_le (Finset.single_le_sum
    (f := fun j => ((y-x) j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have hpos : 0 < (g-D*r) * mass (y-x)/2 := half_pos (mul_pos (sub_pos.mpr move) hp)
  exact (lt_add_of_pos_right _ hpos).trans_le (growth y hy)


/-- Shrinking any prescribed chart works at every refinement depth with
the same gap, inverse numerator and third derivative bound. The residual
threshold ε is a bound on the sup norm of the gradient at the origin. -/
theorem choose_minimum_radius {R : ℝ} (hR : 0 < R) (hg : 0 < g)
    (hV : 0 < V) (hD : 0 ≤ D) :
    ∃ r ε : ℝ, 0 < r ∧ r ≤ R ∧ 0 < ε ∧ D*r < g ∧ V/(g/2) * (D*r) ≤ 1/2 ∧
      ∀ u : ℝ, u ≤ ε → V/(g/2) * u < r/2 := by
  let b := V/(g/2)
  have hb : 0 < b := by unfold b; positivity
  let t := min (g/2) ((1/2)/b)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  let r := min R (t/(1+D))
  have hr : 0 < r := lt_min hR (by positivity)
  have h₁ : r * (1+D) ≤ t := (le_div_iff₀ (by positivity : 0 < 1+D)).mp (min_le_right _ _)
  have h₂ : D*r ≤ t := by linarith
  refine ⟨r, (r/4)/b, hr, min_le_left _ _, by positivity, ?_, ?_, ?_⟩
  · exact (h₂.trans (min_le_left _ _)).trans_lt (half_lt_self hg)
  · rw [mul_comm (V/(g/2))]
    exact (le_div_iff₀ hb).mp (h₂.trans (min_le_right _ _))
  · intro u hu
    rw [mul_comm (V/(g/2))]
    exact ((le_div_iff₀ hb).mp hu).trans_lt (by linarith)

end KS.Decay
