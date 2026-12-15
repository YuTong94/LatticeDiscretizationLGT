import KSRefinement.WilsonSlopeSource

/-!
# Two ordinary differences of the gauge-fixed physical solution

We restart at half the current time, commute one difference through
the equation and put just one difference on the heat kernel.
-/
noncomputable section
namespace KS.SpatialFlow.Local
open Wilson WilsonHeat SpatialHeat Cube
open scoped Classical
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]
open Set Real
variable {K t u τ A : ℝ} {f g : Data N} {a : Vertex N}
variable {Y : ℝ → Data N}
open MeasureTheory
variable {b : Vertex N}

private theorem damp (k : Scale K) (ht : 0 < t) (hs : Short K t) :
    weightSecond t * (3*(t/2)^(-(1/2):ℝ)*(K^2*(t/2)^(-153/200:ℝ)) +
      6*(K^9*(t/2)^(-153/100:ℝ))*(t/2)^(1/2:ℝ)) < K^5 := by
  have hk := k.pos
  have hp : 0 < t/2 := by positivity
  rw [weightSecond,mul_mul_mul_comm 3,← Real.rpow_add hp,← mul_assoc 6,
    mul_assoc (6*K^9),← Real.rpow_add hp,show -(1/2:ℝ) + -153/200 = -253/200 by norm_num,
    show (-153/100:ℝ)+1/2 = -103/100 by norm_num]
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (half_power ht (by norm_num : (-2:ℝ) ≤ -253/200))
      (by positivity : 0 ≤ 3*K^2))
    (mul_le_mul_of_nonneg_left (half_power ht (by norm_num : (-2:ℝ) ≤ -103/100))
      (by positivity : 0 ≤ 6*K^9))) (Real.rpow_nonneg ht.le (253/200))
  refine hh.trans_lt ?_
  rw [mul_add, mul_left_comm (t^(253/200:ℝ)) (3*K^2),mul_left_comm _ (4:ℝ),
    ← Real.rpow_add ht,show (253/200:ℝ) + -253/200=0 by norm_num,Real.rpow_zero,
    mul_left_comm (t^(253/200:ℝ)) (6*K^9),mul_left_comm (t^(253/200:ℝ)) (4:ℝ),
    ← Real.rpow_add ht]
  have hv := hs.small k (n := 9) (by norm_num) (p := 253/200 + -103/100) (by norm_num)
  have h₁ : 1 ≤ K^2 := one_le_pow₀ k.one
  have h₂ : K^3 ≤ K^5 := pow_le_pow_right₀ k.one (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_right k.large (sq_nonneg K)
  linarith only [h₁,h₂,h₃,hv]

theorem Early.improve_second (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ)
    (he : ∀ u ∈ Ioc 0 t, Second (Y u) (K^5*u^(-253/200:ℝ))) (ha : step a) (hb : step b) :
    weightSecond t * ‖D b (D a (Y t))‖ < K^5 := by
  have hk := h.scale.pos
  have hp := half_pos ht.1
  have hl := (half_lt_self ht.1).le
  have ht' := ht.2.trans h.time.unit
  have hd := (h.equation.mono (Icc_subset_Icc hp.le ht.2)).difference a
  have hu : t-t/2=t/2 := by ring
  have hr := hd.duhamel hl
  have hc := hd.restart.forcing
  rw [hu] at hr hc
  have hv := (h.gradient ⟨hp,hl.trans ht.2⟩) _ ha
  have hs (u : ℝ) (hs : u ∈ Ioo 0 (t/2)) :
      ‖D a (nonlinear (Y (u+t/2)))‖ ≤ K^9*(t/2)^(-153/100:ℝ) := by
    have hi : u+t/2 ∈ Ioc 0 t := ⟨by linarith only [hs.1,hp],by linarith only [hs.2]⟩
    exact (h.source_gradient_of ⟨hi.1,hi.2.trans ht.2⟩ (he _ hi) _ ha).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp
        (le_add_of_nonneg_left hs.1.le) (by norm_num)) (by positivity))
  rw [hr,map_add]
  refine lt_of_le_of_lt ?_ (damp h.scale ht.1 (h.time.mono ht.1.le ht.2))
  exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add
    ((heatDerivative hb hp (hl.trans ht') _).trans (mul_le_mul_of_nonneg_left hv (by positivity)))
    (picard_grad hp (hl.trans ht') hc hs hb))) (Real.rpow_nonneg ht.1.le _)

theorem Early.second (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) :
    Second (Y t) (K^5*t^(-253/200:ℝ)) := by
  let F := fun t (j : Directions N × Directions N) =>
    weightSecond t * ‖D j.2.1 (D j.1.1 (Y t))‖
  have hc (j : Directions N × Directions N) : ContinuousOn (fun t => F t j) (Icc 0 τ) := by
    have hw : Continuous weightSecond := continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    exact hw.continuousOn.mul
      (((D j.2.1).continuous.comp_continuousOn
        ((D j.1.1).continuous.comp_continuousOn h.continuous)).norm)
  have hi (j : Directions N × Directions N) : F 0 j < K^5 := by
    simp only [F,weightSecond,Real.zero_rpow (by norm_num : (253/200:ℝ) ≠ 0),zero_mul]
    exact pow_pos h.scale.pos _
  have hm (u : ℝ) (hu : u ∈ Ioc 0 τ) (hh : ∀ v ∈ Icc 0 u, ∀ j, F v j ≤ K^5)
      (j : Directions N × Directions N) : F u j < K^5 := by
    refine h.improve_second hu ?_ j.1.2 j.2.2
    intro v hv
    exact unweight_second hv.1 (fun a b ha hb => hh v (Ioc_subset_Icc_self hv) (⟨a,ha⟩,⟨b,hb⟩))
  exact unweight_second ht.1 (fun a b ha hb => (finite_barrier hc hi hm _ (Ioc_subset_Icc_self ht)
    (⟨a,ha⟩,⟨b,hb⟩)).le)

theorem Early.source_gradient (h : Early f K τ Y) (ht : t ∈ Ioc 0 τ) :
    Slope (nonlinear (Y t)) (K^9*t^(-153/100:ℝ)) :=
  h.source_gradient_of ht (h.second ht)

end KS.SpatialFlow.Local
